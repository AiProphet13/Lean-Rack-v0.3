-- Lean Rack v0.3 prelude (fixed text; its sha256 is part of every receipt). Core Lean 4 only: no Mathlib, no imports, no axioms, no macros.
-- E is the IR of lr3_frontend.py as data. Comparisons are 0/1-valued; ite tests "not equal to 0".
inductive E where
  | var (i : Nat) | lit (n : Int) | neg (a : E) | add (a b : E) | sub (a b : E) | mul (a b : E)
  | min (a b : E) | max (a b : E) | abs (a : E) | ite (c t e : E)
  | lt (a b : E) | le (a b : E) | eq (a b : E) | ne (a b : E) | and (a b : E) | or (a b : E) | not (a : E)

def E.eval (env : Nat → Int) : E → Int
  | .var i => env i
  | .lit n => n
  | .neg a => - (a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .min a b => if a.eval env ≤ b.eval env then a.eval env else b.eval env
  | .max a b => if a.eval env ≤ b.eval env then b.eval env else a.eval env
  | .abs a => if a.eval env < 0 then - (a.eval env) else a.eval env
  | .ite c t e => if c.eval env ≠ 0 then t.eval env else e.eval env
  | .lt a b => if a.eval env < b.eval env then 1 else 0
  | .le a b => if a.eval env ≤ b.eval env then 1 else 0
  | .eq a b => if a.eval env = b.eval env then 1 else 0
  | .ne a b => if a.eval env = b.eval env then 0 else 1
  | .and a b => if a.eval env ≠ 0 ∧ b.eval env ≠ 0 then 1 else 0
  | .or a b => if a.eval env ≠ 0 ∨ b.eval env ≠ 0 then 1 else 0
  | .not a => if a.eval env = 0 then 1 else 0
