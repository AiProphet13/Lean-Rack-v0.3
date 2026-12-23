"""lr3_frontend.py - Lean Rack v0.3, stage P: strict Python-subset -> IR. ASCII only. Standard library only. LAB CANDIDATE, NOT INSTALLED.

The source text is only PARSED (ast.parse), never compiled or executed. The supported language is the fragment F1 of CONTRACT.md section 2:
  one plain function; integer parameters (annotation absent or exactly `int`); a body made of `return expr` and if / elif / else chains whose branches all return;
  expressions: parameter names, integer literals (not bool), unary minus, + and -, * with a literal operand, min(a,b), max(a,b), abs(a), `a if c else b`;
  conditions (if tests, conditional-expression tests, the contract precondition): one comparison < <= > >= == != between expressions, combined with and / or / not.
Everything else raises Unsupported with a reason; the caller turns that into status UNRESOLVED. Nothing is guessed.
No Python identifier ever reaches the Lean text: parameters become indices, the function name only appears in the receipt.

IR (JSON-able): expression = {"op": "var","i": n} | {"op":"lit","v": int} | {"op":"neg","a":E} | {"op":"add"|"sub"|"mul"|"min"|"max","a":E,"b":E} | {"op":"abs","a":E}
                 | {"op":"ite","c":E,"t":E,"e":E} | {"op":"lt"|"le"|"eq"|"ne","a":E,"b":E} | {"op":"and"|"or","a":E,"b":E} | {"op":"not","a":E}
Comparisons are 0/1-valued inside the IR (gt/ge are spelled with lt/le and swapped operands); ite tests 'not equal to 0'. The Lean prelude defines exactly this."""
import ast
import codecs
import hashlib
import json
import keyword
import re
import threading

MAX_NODES = 2000
MAX_DEPTH = 100
MAX_INT_BITS = 4096
MAX_IR_BYTES = 300000
MAX_IR_NODES = 10000   # nodes of the tree expansion of the IR
MAX_IR_DEPTH = 160     # measured with the pinned Lean: a chain of 150 sequential ifs (IR depth 152) is decided, 200 (depth 202) hits Lean's maxRecDepth (results/ir-depth-probe)
MAX_PARAMS = 8
NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]{0,63}\Z")   # \Z, not $: `$` also matches before a trailing newline
BUILTIN_NAMES = ("min", "max", "abs", "int")
MAX_TEXT = 200000   # characters of a source or of one contract text


def _plain_name(s):
    """a name the fragment allows: ASCII identifier, not a Python keyword, not __debug__ (CPython refuses to compile a function or parameter of that name, and reads a load of it as the constant True)."""
    return isinstance(s, str) and NAME_RE.match(s) is not None and not keyword.iskeyword(s) and s != "__debug__"


class Unsupported(Exception):
    """the source or contract is outside the supported fragment; the message is the reason that goes into the receipt."""


def canon(obj):
    # ensure_ascii=False + surrogatepass at the byte level: with ensure_ascii=True a lone-surrogate pair and the emoji it spells serialised to the SAME text, so two different contracts shared a hash
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8", "surrogatepass")).hexdigest()  # a lone surrogate in a source must be hashable, not a crash


def _ast_depth(root):
    """maximum nesting depth of an AST, measured WITHOUT recursion (so the answer cannot depend on how deep the caller's stack is)."""
    best = 0
    stack = [(root, 1)]
    while stack:
        node, d = stack.pop()
        if d > best:
            best = d
        for child in ast.iter_child_nodes(node):
            stack.append((child, d + 1))
    return best


def _run_fresh(fn):
    """run fn() on a NEW thread: a new thread starts with an empty Python call stack, so a recursion that fits does not fail only because the caller happens to be deep."""
    box = {}

    def target():
        try:
            box["v"] = fn()
        except BaseException as ex:  # noqa: BLE001 - re-raised below on the calling thread
            box["e"] = ex
    old = None
    try:
        old = threading.stack_size(8 * 1024 * 1024)
    except (ValueError, RuntimeError):
        old = None
    t = threading.Thread(target=target)
    t.start()
    t.join()
    if old is not None:
        try:
            threading.stack_size(old)
        except (ValueError, RuntimeError):
            pass
    if "e" in box:
        raise box["e"]
    return box["v"]


COOKIE_RE = re.compile(r"^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)", re.ASCII)   # the PEP 263 coding line, as CPython reads it (a comment on one of the first two lines)


def _non_utf8_coding_line(source):
    """None, or the codec name of a PEP 263 coding line in the first two lines that is not UTF-8. A text with such a line can mean one program as a string, another as a file that is imported or exec'd, and no program at all
    as a script (`python file.py` decodes first and translates newlines afterwards, the string tokenizer does it the other way round): found by the review of the new guard (finding c1-file-route). Both lines are looked at
    whether or not the first is a comment: a rule that errs towards refusing is only a false alarm."""
    for line in re.split(r"\r\n|\r|\n", source, 2)[:2]:
        m = COOKIE_RE.match(line)
        if m:
            try:
                utf8 = codecs.lookup(m.group(1)).name == "utf-8"
            except (LookupError, ValueError):
                utf8 = False
            if not utf8:
                return m.group(1)[:40]
    return None


def _ir_metrics(root, max_nodes):
    """(number of nodes of the TREE expansion, depth) of an IR that may share subtrees, computed iteratively over the DAG (each distinct node once). Raises Unsupported as soon as the
    expansion exceeds max_nodes."""
    memo = {}
    stack = [(root, False)]
    while stack:
        node, done = stack.pop()
        nid = id(node)
        if nid in memo:
            continue
        kids = [node[k] for k in ("a", "b", "c", "t", "e") if k in node]
        if not done:
            stack.append((node, True))
            for ch in kids:
                if id(ch) not in memo:
                    stack.append((ch, False))
        else:
            n = 1 + sum(memo[id(ch)][0] for ch in kids)
            if n > max_nodes:
                raise Unsupported("the program expands to more than %d IR nodes (fall-through repeats the code after an if in every branch)" % max_nodes)
            memo[nid] = (n, 1 + max((memo[id(ch)][1] for ch in kids), default=0))
    return memo[id(root)]


class _Ctx:
    def __init__(self, params):
        self.params = list(params)
        self.nodes = 0

    def tick(self):
        self.nodes += 1
        if self.nodes > MAX_NODES:
            raise Unsupported("program too large (more than %d nodes)" % MAX_NODES)


def _lit_value(node):
    """integer literal value of a node (folding a unary minus), or None."""
    if type(node) is ast.Constant and type(node.value) is int:
        return node.value
    if type(node) is ast.UnaryOp and type(node.op) is ast.USub:
        v = _lit_value(node.operand)
        return None if v is None else -v
    return None


def _expr(node, cx):
    cx.tick()
    t = type(node)
    if t is ast.Name:
        if node.id in cx.params:
            return {"op": "var", "i": cx.params.index(node.id)}
        raise Unsupported("name %r is not a parameter (only parameters are values)" % node.id[:40])
    if t is ast.Constant:
        if type(node.value) is int:
            if node.value.bit_length() > MAX_INT_BITS:
                raise Unsupported("integer literal larger than %d bits" % MAX_INT_BITS)
            return {"op": "lit", "v": node.value}
        raise Unsupported("constant of type %s is not an integer" % type(node.value).__name__)
    if t is ast.UnaryOp and type(node.op) is ast.USub:
        v = _lit_value(node)
        if v is not None:
            if v.bit_length() > MAX_INT_BITS:
                raise Unsupported("integer literal larger than %d bits" % MAX_INT_BITS)
            return {"op": "lit", "v": v}
        return {"op": "neg", "a": _expr(node.operand, cx)}
    if t is ast.BinOp:
        if type(node.op) is ast.Add:
            return {"op": "add", "a": _expr(node.left, cx), "b": _expr(node.right, cx)}
        if type(node.op) is ast.Sub:
            return {"op": "sub", "a": _expr(node.left, cx), "b": _expr(node.right, cx)}
        if type(node.op) is ast.Mult:
            if _lit_value(node.left) is None and _lit_value(node.right) is None:
                raise Unsupported("multiplication of two non-constants is not linear")
            return {"op": "mul", "a": _expr(node.left, cx), "b": _expr(node.right, cx)}
        raise Unsupported("operator %s is not supported" % type(node.op).__name__)
    if t is ast.Call:
        if type(node.func) is not ast.Name or node.keywords or any(type(a) is ast.Starred for a in node.args):
            raise Unsupported("only plain calls of min, max and abs are supported")
        name = node.func.id
        if name in cx.params:
            raise Unsupported("a parameter named %r hides the builtin of the same name" % name)
        if name in ("min", "max") and len(node.args) == 2:
            return {"op": name, "a": _expr(node.args[0], cx), "b": _expr(node.args[1], cx)}
        if name == "abs" and len(node.args) == 1:
            return {"op": "abs", "a": _expr(node.args[0], cx)}
        raise Unsupported("call of %r with %d argument(s) is not supported" % (name[:30], len(node.args)))
    if t is ast.IfExp:
        return {"op": "ite", "c": _cond(node.test, cx), "t": _expr(node.body, cx), "e": _expr(node.orelse, cx)}
    raise Unsupported("expression node %s is not supported" % t.__name__)


def _cond(node, cx):
    cx.tick()
    t = type(node)
    if t is ast.Compare:
        if len(node.ops) != 1 or len(node.comparators) != 1:
            raise Unsupported("chained comparisons are not supported")
        a, b = _expr(node.left, cx), _expr(node.comparators[0], cx)
        op = type(node.ops[0])
        if op is ast.Lt:
            return {"op": "lt", "a": a, "b": b}
        if op is ast.LtE:
            return {"op": "le", "a": a, "b": b}
        if op is ast.Gt:
            return {"op": "lt", "a": b, "b": a}
        if op is ast.GtE:
            return {"op": "le", "a": b, "b": a}
        if op is ast.Eq:
            return {"op": "eq", "a": a, "b": b}
        if op is ast.NotEq:
            return {"op": "ne", "a": a, "b": b}
        raise Unsupported("comparison %s is not supported" % op.__name__)
    if t is ast.BoolOp:
        op = "and" if type(node.op) is ast.And else "or"
        acc = _cond(node.values[0], cx)
        for v in node.values[1:]:
            acc = {"op": op, "a": acc, "b": _cond(v, cx)}
        return acc
    if t is ast.UnaryOp and type(node.op) is ast.Not:
        return {"op": "not", "a": _cond(node.operand, cx)}
    raise Unsupported("condition node %s is not supported" % t.__name__)


class _Cont:
    """what a path that FALLS OFF the end of a block continues with: the IR of the statements after the enclosing if. `used` says whether any path fell through."""

    def __init__(self, ir):
        self.ir = ir
        self.used = False

    def take(self):
        self.used = True
        return self.ir


def _block(stmts, cx, cont):
    """a list of statements as one IR expression. EVERY path must return: a path that falls off the end continues with `cont` (the code after the enclosing if), or is an error
    when there is none. This is Python's real control flow: an `if` or `elif` chain without a final `else` falls through into the statements after it."""
    if not stmts:
        if cont is None:
            raise Unsupported("a path ends without return (the function would return None)")
        return cont.take()
    s = stmts[0]
    rest = stmts[1:]
    cx.tick()
    if type(s) is ast.Return:
        if rest:
            raise Unsupported("unreachable statements after a return")
        if s.value is None:
            raise Unsupported("bare return")
        return _expr(s.value, cx)
    if type(s) is ast.If:
        c = _cond(s.test, cx)
        after = _Cont(_block(rest, cx, cont)) if rest else cont
        t = _block(s.body, cx, after)
        e = _block(s.orelse, cx, after)  # an empty orelse falls straight through to `after`
        if rest and not after.used:
            raise Unsupported("unreachable statements after an if/else in which every branch returns")
        return {"op": "ite", "c": c, "t": t, "e": e}
    raise Unsupported("statement %s is not supported" % type(s).__name__)


def parse_function(source):
    """source text -> {"name", "params", "body": IR}. Raises Unsupported (or SyntaxError turned into Unsupported)."""
    if not isinstance(source, str) or len(source) > MAX_TEXT:
        raise Unsupported("source is not a string of at most %d characters" % MAX_TEXT)
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError, RecursionError, MemoryError) as ex:
        raise Unsupported("does not parse: %s" % type(ex).__name__)
    if len(tree.body) != 1 or type(tree.body[0]) is not ast.FunctionDef:
        raise Unsupported("exactly one plain function definition is required")
    fn = tree.body[0]
    a = fn.args
    if fn.decorator_list or a.vararg or a.kwarg or a.kwonlyargs or a.kw_defaults or a.defaults or a.posonlyargs or getattr(fn, "type_params", ()):
        raise Unsupported("decorators, defaults, *args, **kwargs, keyword-only and positional-only parameters, and type parameters are not supported")
    if not _plain_name(fn.name):
        raise Unsupported("function name is not a plain identifier (ASCII, not a keyword, not __debug__)")
    params = [x.arg for x in a.args]
    if len(params) > MAX_PARAMS or len(set(params)) != len(params):
        raise Unsupported("at most %d distinct parameters" % MAX_PARAMS)
    for p in params:
        if not _plain_name(p):
            raise Unsupported("parameter name is not a plain identifier (ASCII, not a keyword, not __debug__)")
    if fn.name in BUILTIN_NAMES:
        raise Unsupported("the function may not be named like a builtin it uses")
    for ann in [fn.returns] + [x.annotation for x in a.args]:
        if ann is not None and not (type(ann) is ast.Name and ann.id == "int"):
            raise Unsupported("only absent or plain int annotations are supported")
    body = list(fn.body)
    if body and type(body[0]) is ast.Expr and type(body[0].value) is ast.Constant and type(body[0].value.value) is str:
        body = body[1:]  # a leading docstring is only text
    if _ast_depth(fn) > MAX_DEPTH:
        raise Unsupported("nesting deeper than %d levels" % MAX_DEPTH)
    # A text can mean one program as a str and another as the FILE it is saved as: for bytes CPython honours a PEP 263 coding line (a comment, for example '# coding: unicode_escape'), for a str it ignores it.
    # The receipt is about the text as submitted, so a source whose syntax tree differs between the two readings is refused (blind review of v0.4, findings DS-1 and DS-2).
    # ast.dump recurses, so the comparison runs on a fresh thread like the rest of this module: the verdict must not depend on how deep the CALLER's stack is (found by the tests of this amendment)
    try:
        same_as_file = _run_fresh(lambda: ast.dump(ast.parse(source.encode("utf-8"))) == ast.dump(tree))
    except (SyntaxError, ValueError, RecursionError, MemoryError, OverflowError) as ex:
        raise Unsupported("the text read as a file (its UTF-8 bytes) does not parse: %s" % type(ex).__name__)
    if not same_as_file:
        raise Unsupported("the text means one program as a string and another as a file (a PEP 263 coding line such as '# coding: unicode_escape' changes how a file is decoded)")
    cookie = _non_utf8_coding_line(source)
    if cookie is not None:
        raise Unsupported("a PEP 263 coding line names a codec other than UTF-8 (%s): the same text can mean different things as a string, as a file and as a script, so it is refused" % cookie)
    try:
        compile(tree, "<source>", "exec", dont_inherit=True)   # nothing is executed: this only asks CPython whether it would accept the text (ast.parse alone does not run its name checks)
    except (SyntaxError, ValueError, RecursionError, MemoryError, OverflowError) as ex:
        raise Unsupported("CPython refuses to compile this source (%s)" % type(ex).__name__)
    cx = _Ctx(params)
    try:
        ir = _run_fresh(lambda: _block(body, cx, None))
        # fall-through SHARES the code after an if between several branches, so the IR is a DAG whose tree expansion can be exponentially large: measure the expansion WITHOUT expanding it
        # (len(canon(ir)) here once took minutes and gigabytes for 25 sequential ifs). The Lean text and every hash are written from the expansion, so that is what is limited.
        nodes, depth = _ir_metrics(ir, MAX_IR_NODES)
        size = len(canon(ir))
    except (RecursionError, MemoryError):
        raise Unsupported("expression nesting too deep")
    if depth > MAX_IR_DEPTH:
        raise Unsupported("the program's IR is nested %d levels deep (limit %d)" % (depth, MAX_IR_DEPTH))
    if size > MAX_IR_BYTES:
        raise Unsupported("the program expands to an IR of %d bytes (limit %d)" % (size, MAX_IR_BYTES))
    return {"name": fn.name, "params": params, "body": ir}


def parse_contract(contract):
    """contract = {"function": str, "params": [str], "precondition": str, "spec": str} -> {"function","params","pre": IR,"spec": IR}.
    Both texts are Python EXPRESSIONS in the same fragment (precondition is a condition)."""
    if not isinstance(contract, dict):
        raise Unsupported("a contract is required: the Rack never infers intent")
    for k in ("function", "params", "precondition", "spec"):
        if k not in contract:
            raise Unsupported("contract lacks %r" % k)
    params = contract["params"]
    if not isinstance(params, list) or not all(_plain_name(p) for p in params) or len(set(params)) != len(params) or len(params) > MAX_PARAMS:
        raise Unsupported("contract params must be distinct plain identifiers (ASCII, not keywords, not __debug__)")
    if not _plain_name(contract["function"]):
        raise Unsupported("contract function is not a plain identifier")
    for k in ("precondition", "spec"):
        if not isinstance(contract[k], str) or len(contract[k]) > MAX_TEXT:
            raise Unsupported("contract %s must be a string of at most %d characters" % (k, MAX_TEXT))
    cx = _Ctx(params)
    try:
        pre_tree = ast.parse(contract["precondition"], mode="eval")
        spec_tree = ast.parse(contract["spec"], mode="eval")
        pre_ast, spec_ast = pre_tree.body, spec_tree.body
    except (SyntaxError, ValueError, RecursionError, TypeError, MemoryError) as ex:
        raise Unsupported("contract text does not parse: %s" % type(ex).__name__)
    if _ast_depth(pre_ast) > MAX_DEPTH or _ast_depth(spec_ast) > MAX_DEPTH:
        raise Unsupported("contract nesting deeper than %d levels" % MAX_DEPTH)
    try:
        compile(pre_tree, "<precondition>", "eval", dont_inherit=True)
        compile(spec_tree, "<spec>", "eval", dont_inherit=True)
    except (SyntaxError, ValueError, RecursionError, MemoryError, OverflowError) as ex:
        raise Unsupported("CPython refuses to compile the contract text (%s)" % type(ex).__name__)
    try:
        pre = _run_fresh(lambda: _cond(pre_ast, cx))
        spec = _run_fresh(lambda: _expr(spec_ast, cx))
        for what, ir in (("precondition", pre), ("spec", spec)):
            nodes, depth = _ir_metrics(ir, MAX_IR_NODES)
            if depth > MAX_IR_DEPTH:
                raise Unsupported("the %s IR is nested %d levels deep (limit %d)" % (what, depth, MAX_IR_DEPTH))
    except (RecursionError, MemoryError):
        raise Unsupported("contract expression nesting too deep")
    return {"function": contract["function"], "params": list(params), "pre": pre, "spec": spec}


def ir_hash(obj):
    return sha256_text(canon(obj))


def ev(e, env):
    """reference evaluator of the IR over Python integers (used by the tests and by witness search). env: list of ints."""
    op = e["op"]
    if op == "var":
        return env[e["i"]]
    if op == "lit":
        return e["v"]
    if op == "neg":
        return -ev(e["a"], env)
    if op == "abs":
        a = ev(e["a"], env)
        return -a if a < 0 else a
    if op == "ite":
        return ev(e["t"], env) if ev(e["c"], env) != 0 else ev(e["e"], env)
    if op == "not":
        return 1 if ev(e["a"], env) == 0 else 0
    a, b = ev(e["a"], env), ev(e["b"], env)
    if op == "add":
        return a + b
    if op == "sub":
        return a - b
    if op == "mul":
        return a * b
    if op == "min":
        return a if a <= b else b
    if op == "max":
        return b if a <= b else a
    if op == "lt":
        return 1 if a < b else 0
    if op == "le":
        return 1 if a <= b else 0
    if op == "eq":
        return 1 if a == b else 0
    if op == "ne":
        return 0 if a == b else 1
    if op == "and":
        return 1 if (a != 0 and b != 0) else 0
    if op == "or":
        return 1 if (a != 0 or b != 0) else 0
    raise ValueError("unknown op %r" % op)
