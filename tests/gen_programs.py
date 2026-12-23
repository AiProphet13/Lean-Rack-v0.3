"""gen_programs.py - seeded random generator of programs INSIDE fragment F1, as Python source text (written by this chamber; the owner's code is never executed). ASCII only.
Used by the frontend differential test (IR evaluator vs CPython) and, later, by the Lean differential test (#eval)."""
import random

LITS = [0, 1, 2, 3, 5, 7, 10, 100, 12345, 10 ** 12, 10 ** 30]


def gen_expr(rnd, params, depth):
    if depth <= 0 or rnd.random() < 0.18:
        if rnd.random() < 0.7 and params:
            return rnd.choice(params)
        v = rnd.choice(LITS)
        return str(v) if rnd.random() < 0.6 else "(-%d)" % v
    k = rnd.random()
    if k < 0.16:
        return "(%s + %s)" % (gen_expr(rnd, params, depth - 1), gen_expr(rnd, params, depth - 1))
    if k < 0.30:
        return "(%s - %s)" % (gen_expr(rnd, params, depth - 1), gen_expr(rnd, params, depth - 1))
    if k < 0.40:
        return "(%d * %s)" % (rnd.choice([0, 1, 2, 3, 7, -4]), gen_expr(rnd, params, depth - 1)) if rnd.random() < 0.5 else "(%s * %d)" % (gen_expr(rnd, params, depth - 1), rnd.choice([0, 1, 2, 3, 7, -4]))
    if k < 0.46:
        return "(-%s)" % gen_expr(rnd, params, depth - 1)
    if k < 0.62:
        return "min(%s, %s)" % (gen_expr(rnd, params, depth - 1), gen_expr(rnd, params, depth - 1))
    if k < 0.78:
        return "max(%s, %s)" % (gen_expr(rnd, params, depth - 1), gen_expr(rnd, params, depth - 1))
    if k < 0.84:
        return "abs(%s)" % gen_expr(rnd, params, depth - 1)
    return "(%s if %s else %s)" % (gen_expr(rnd, params, depth - 1), gen_cond(rnd, params, depth - 1), gen_expr(rnd, params, depth - 1))


def gen_cond(rnd, params, depth):
    k = rnd.random()
    if depth <= 0 or k < 0.55:
        op = rnd.choice(["<", "<=", ">", ">=", "==", "!="])
        return "(%s %s %s)" % (gen_expr(rnd, params, max(depth - 1, 0)), op, gen_expr(rnd, params, max(depth - 1, 0)))
    if k < 0.75:
        return "(%s and %s)" % (gen_cond(rnd, params, depth - 1), gen_cond(rnd, params, depth - 1))
    if k < 0.92:
        return "(%s or %s)" % (gen_cond(rnd, params, depth - 1), gen_cond(rnd, params, depth - 1))
    return "(not %s)" % gen_cond(rnd, params, depth - 1)


def gen_body(rnd, params, depth, indent="    "):
    """statements: return, or an if / elif / else chain whose branches all return."""
    if depth <= 0 or rnd.random() < 0.5:
        return "%sreturn %s\n" % (indent, gen_expr(rnd, params, 3))
    out = "%sif %s:\n%s" % (indent, gen_cond(rnd, params, 2), gen_body(rnd, params, depth - 1, indent + "    "))
    for _ in range(rnd.randint(0, 2)):
        out += "%selif %s:\n%s" % (indent, gen_cond(rnd, params, 2), gen_body(rnd, params, depth - 1, indent + "    "))
    if rnd.random() < 0.5:
        out += "%selse:\n%s" % (indent, gen_body(rnd, params, depth - 1, indent + "    "))
    else:  # no else: the rest of the function is the else branch
        out += gen_body(rnd, params, depth - 1, indent)
    return out


def gen_program(rnd, arity=None):
    n = arity if arity is not None else rnd.randint(1, 4)
    params = ["p%d" % i for i in range(n)]
    ann = rnd.random() < 0.5
    sig = ", ".join("%s: int" % p if ann else p for p in params)
    return "def f(%s)%s:\n%s" % (sig, " -> int" if ann else "", gen_body(rnd, params, 2)), params


def gen_inputs(rnd, n, count):
    pool = [0, 1, -1, 2, -2, 3, 5, -7, 100, -100, 10 ** 12, -10 ** 12, 10 ** 30, -10 ** 30]
    out = []
    for _ in range(count):
        out.append([rnd.choice(pool) if rnd.random() < 0.8 else rnd.randint(-10 ** 30, 10 ** 30) for _ in range(n)])
    return out
