"""gen_pairs.py - LR-1-001: seeded generator of (program, contract) PAIRS inside fragment F1, as Python text, for the randomised kernel cross-check. ASCII only.
Three families:
  equiv  : spec = the program rewritten by EQUIVALENCE-PRESERVING transformations (CPython's ast; nothing from lr3). Expected truth: equal everywhere.
  mutant : spec = the same rewrite followed by ONE random mutation (constant +1, min<->max, comparison changed, name swapped, + <-> -, branches swapped, and <-> or). Truth unknown a priori.
  random : spec = an unrelated random expression. Expected truth: almost always different.
The generator never runs any program text; run_random_decide.py executes it under CPython (our own generated text only)."""
import ast
import copy
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen_programs as gp  # noqa: E402


def is_lit(n):
    if isinstance(n, ast.Constant) and type(n.value) is int:
        return True
    return isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub) and isinstance(n.operand, ast.Constant) and type(n.operand.value) is int


def conv(stmts, cont=None):
    """an if/elif/else/fall-through chain of returns -> ONE conditional expression (the same function as an expression).
    cont = the expression that runs when the block falls off its end (the statements after the enclosing if)."""
    s = stmts[0]
    if isinstance(s, ast.Return):
        return s.value
    assert isinstance(s, ast.If)
    after = conv(stmts[1:], cont) if len(stmts) > 1 else cont
    body = conv(s.body, copy.deepcopy(after) if after is not None else None)
    orelse = conv(s.orelse, copy.deepcopy(after) if after is not None else None) if s.orelse else copy.deepcopy(after)
    return ast.IfExp(test=s.test, body=body, orelse=orelse)


def _call(name, *args):
    return ast.Call(func=ast.Name(id=name, ctx=ast.Load()), args=list(args), keywords=[])


def _neg(e):
    return ast.UnaryOp(op=ast.USub(), operand=e)


def rw_expr(n, rnd, p):
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mult):
        if is_lit(n.left):
            n.right = rw_expr(n.right, rnd, p)
        elif is_lit(n.right):
            n.left = rw_expr(n.left, rnd, p)
        return n  # a product is never wrapped: its literal operand must stay a literal operand
    if isinstance(n, ast.BinOp):
        n.left, n.right = rw_expr(n.left, rnd, p), rw_expr(n.right, rnd, p)
    elif isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        if not is_lit(n):
            n.operand = rw_expr(n.operand, rnd, p)
    elif isinstance(n, ast.Call):
        n.args = [rw_expr(a, rnd, p) for a in n.args]
    elif isinstance(n, ast.IfExp):
        n.test, n.body, n.orelse = rw_cond(n.test, rnd, p), rw_expr(n.body, rnd, p), rw_expr(n.orelse, rnd, p)
    if rnd.random() >= p:
        return n
    k = rnd.random()
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add) and k < 0.5:
        return ast.BinOp(left=n.right, op=ast.Add(), right=n.left)
    if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Sub) and k < 0.5:
        return _neg(ast.BinOp(left=n.right, op=ast.Sub(), right=n.left))
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("min", "max") and len(n.args) == 2:
        a, b = n.args
        if k < 0.4:
            return _call(n.func.id, b, a)
        if k < 0.8:
            other = "max" if n.func.id == "min" else "min"
            return _neg(_call(other, _neg(a), _neg(b)))
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "abs" and k < 0.6:
        a = n.args[0]
        return _call("max", a, _neg(copy.deepcopy(a)))
    if isinstance(n, ast.IfExp) and k < 0.6:
        return ast.IfExp(test=ast.UnaryOp(op=ast.Not(), operand=n.test), body=n.orelse, orelse=n.body)
    if isinstance(n, ast.Constant) and type(n.value) is int and k < 0.5:
        return ast.BinOp(left=ast.BinOp(left=n, op=ast.Add(), right=ast.Constant(value=1)), op=ast.Sub(), right=ast.Constant(value=1))
    if k < 0.75:
        return ast.BinOp(left=n, op=ast.Add(), right=ast.Constant(value=0))
    return _neg(_neg(n))


def rw_cond(c, rnd, p):
    if isinstance(c, ast.Compare) and len(c.ops) == 1:
        c.left, c.comparators = rw_expr(c.left, rnd, p), [rw_expr(c.comparators[0], rnd, p)]
        if rnd.random() < p:
            op, a, b = c.ops[0], c.left, c.comparators[0]
            swap = {ast.Lt: ast.Gt, ast.LtE: ast.GtE, ast.Gt: ast.Lt, ast.GtE: ast.LtE, ast.Eq: ast.Eq, ast.NotEq: ast.NotEq}
            if type(op) in swap and rnd.random() < 0.6:
                return ast.Compare(left=b, ops=[swap[type(op)]()], comparators=[a])
            if isinstance(op, ast.LtE):
                return ast.UnaryOp(op=ast.Not(), operand=ast.Compare(left=a, ops=[ast.Gt()], comparators=[b]))
            if isinstance(op, ast.Eq):
                return ast.UnaryOp(op=ast.Not(), operand=ast.Compare(left=a, ops=[ast.NotEq()], comparators=[b]))
        return c
    if isinstance(c, ast.BoolOp):
        c.values = [rw_cond(v, rnd, p) for v in c.values]
        if rnd.random() < p:  # De Morgan
            other = ast.Or() if isinstance(c.op, ast.And) else ast.And()
            return ast.UnaryOp(op=ast.Not(), operand=ast.BoolOp(op=other, values=[ast.UnaryOp(op=ast.Not(), operand=v) for v in c.values]))
        return c
    if isinstance(c, ast.UnaryOp) and isinstance(c.op, ast.Not):
        c.operand = rw_cond(c.operand, rnd, p)
        return c
    return c


def mutate_once(tree, rnd, params):
    """change exactly one node of an expression tree in place. Returns a description, or None when nothing was eligible."""
    cands = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant) and type(n.value) is int:
            cands.append(("const+1", n))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("min", "max"):
            cands.append(("minmax", n))
        elif isinstance(n, ast.Compare) and len(n.ops) == 1:
            cands.append(("cmp", n))
        elif isinstance(n, ast.Name) and n.id in params and len(params) > 1:
            cands.append(("name", n))
        elif isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub)):
            cands.append(("addsub", n))
        elif isinstance(n, ast.IfExp):
            cands.append(("swap-branches", n))
        elif isinstance(n, ast.BoolOp):
            cands.append(("andor", n))
    if not cands:
        return None
    kind, n = rnd.choice(cands)
    if kind == "const+1":
        n.value = n.value + rnd.choice([1, -1])
    elif kind == "minmax":
        n.func.id = "max" if n.func.id == "min" else "min"
    elif kind == "cmp":
        n.ops = [rnd.choice([c for c in (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq) if c is not type(n.ops[0])])()]
    elif kind == "name":
        n.id = rnd.choice([q for q in params if q != n.id])
    elif kind == "addsub":
        n.op = ast.Sub() if isinstance(n.op, ast.Add) else ast.Add()
    elif kind == "swap-branches":
        n.body, n.orelse = n.orelse, n.body
    elif kind == "andor":
        n.op = ast.Or() if isinstance(n.op, ast.And) else ast.And()
    return kind


def gen_pre(rnd, params):
    n = len(params)
    k = rnd.random()
    if k < 0.25:
        return "%s == %s" % (params[0], params[0])
    if k < 0.45 and n >= 2:
        return "%s <= %s" % (params[0], params[1])
    if k < 0.55 and n >= 3:
        return "%s < %s and %s <= %s" % (params[0], params[1], params[1], params[2])
    if k < 0.70:
        return "%s >= 0" % params[0]
    return gp.gen_cond(rnd, params, 1)


def make_item(rnd, family, arity):
    for _ in range(200):
        src, params = gp.gen_program(rnd, arity)
        fn = ast.parse(src).body[0]
        if family == "random":
            spec_tree = ast.parse(gp.gen_expr(rnd, params, 2), mode="eval").body
            mutation = None
        else:
            spec_tree = rw_expr(conv(copy.deepcopy(fn.body)), rnd, 0.3 if family == "equiv" else 0.2)
            mutation = None
            if family == "mutant":
                mutation = mutate_once(spec_tree, rnd, params)
                if mutation is None:
                    continue
        spec = ast.unparse(ast.fix_missing_locations(ast.Expression(body=spec_tree)).body)
        if len(spec) > 1200 or len(src) > 1200:
            continue
        pre = gen_pre(rnd, params)
        return {"family": family, "arity": len(params), "params": params, "src": src, "spec": spec, "pre": pre, "mutation": mutation}
    raise RuntimeError("could not generate an item of family %s" % family)


def make_all(seed, n_equiv, n_mutant, n_random):
    rnd = random.Random(seed)
    items = []
    for family, count in (("equiv", n_equiv), ("mutant", n_mutant), ("random", n_random)):
        for i in range(count):
            items.append(make_item(rnd, family, rnd.choice([1, 1, 2, 2, 2, 3, 3, 4])))
    return items


if __name__ == "__main__":
    for it in make_all(1, 2, 2, 1):
        print(it["family"], it["mutation"], "|", it["src"].replace("\n", " / "), "| spec:", it["spec"], "| pre:", it["pre"])
