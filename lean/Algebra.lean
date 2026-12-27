import Lean

/-!
A small checker for the integer polynomial identities used in the proofs.
A monomial is a sorted list of variable indices. Inserting a term collects
its coefficient. Only soundness is needed, even for an unsorted input list.
-/
namespace Kemeny.Check
abbrev Mon := List Nat
abbrev Poly := List (Mon × Int)
abbrev Env := List Int

def value (v : Env) : Mon → Int
  | [] => 1
  | x::xs => v[x]?.getD 0 * value v xs

def eval (v : Env) : Poly → Int
  | [] => 0
  | (m,c)::p => value v m * c + eval v p

def put (x : Nat) : Mon → Mon
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::put x ys

def prod : Mon → Mon → Mon
  | [], m => m
  | x::xs, m => put x (prod xs m)

def insertTerm (m : Mon) (c : Int) : Poly → Poly
  | [] => [(m,c)]
  | (n,d)::p => if m == n then (n,c+d)::p else (n,d)::insertTerm m c p

def plus : Poly → Poly → Poly
  | [], q => q
  | (m,c)::p, q => insertTerm m c (plus p q)

def timesTerm (m : Mon) (c : Int) : Poly → Poly
  | [] => []
  | (n,d)::p => (prod m n,c*d)::timesTerm m c p

def times : Poly → Poly → Poly
  | [], _ => []
  | (m,c)::p, q => plus (timesTerm m c q) (times p q)

variable (v : Env)
theorem put_ok (x : Nat) (l : Mon) :
    value v (put x l) = v[x]?.getD 0 * value v l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [put]; split
    · rfl
    · rw [value, ih, value, Int.mul_left_comm]

theorem prod_ok (m n : Mon) : value v (prod m n) = value v m * value v n := by
  induction m with
  | nil => simp [prod, value]
  | cons x xs ih => rw [prod, put_ok, ih, value, Int.mul_assoc]

theorem insert_ok (m : Mon) (c : Int) (p : Poly) :
    eval v (insertTerm m c p) = value v m * c + eval v p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨n,d⟩ := t
    rw [insertTerm]; split
    · next he => rw [eq_of_beq he, eval, eval, Int.mul_add, Int.add_assoc]
    · rw [eval, ih, eval, Int.add_left_comm]

theorem plus_ok (p q : Poly) : eval v (plus p q) = eval v p + eval v q := by
  induction p with
  | nil => simp [plus, eval]
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    rw [plus, insert_ok, ih, eval, Int.add_assoc]

theorem term_ok (m : Mon) (c : Int) (p : Poly) :
    eval v (timesTerm m c p) = value v m * c * eval v p := by
  induction p with
  | nil => simp [eval,timesTerm]
  | cons t p ih =>
    obtain ⟨n,d⟩ := t
    rw [timesTerm, eval, prod_ok, ih, eval, Int.mul_add]
    ac_rfl

theorem times_ok (p q : Poly) : eval v (times p q) = eval v p * eval v q := by
  induction p with
  | nil => simp [eval, times]
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    rw [times, plus_ok, term_ok, ih, eval, Int.add_mul]

inductive E where
  | num (n : Int)
  | var (i : Nat)
  | add (x y : E)
  | sub (x y : E)
  | mul (x y : E)

def valE (v : Env) : E → Int
  | .num n => n
  | .var i => v[i]?.getD 0
  | .add x y => valE v x + valE v y
  | .sub x y => valE v x - valE v y
  | .mul x y => valE v x * valE v y

def norm : E → Poly
  | .num n => [([],n)]
  | .var i => [([i],1)]
  | .add x y => plus (norm x) (norm y)
  | .sub x y => plus (norm x) (times [([], -1)] (norm y))
  | .mul x y => times (norm x) (norm y)

theorem norm_ok (e : E) : eval v (norm e) = valE v e := by
  induction e <;> simp [norm, valE, plus_ok, times_ok, eval, value, *, Int.sub_eq_add_neg]

def zero (p : Poly) := p.all fun t => t.2 == 0

theorem zero_ok (p : Poly) (h : zero p = true) : eval v p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    simp only [zero,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    simp [eval,h.1,ih h.2]

theorem sound (x y : E) (h : zero (norm (.sub x y)) = true) :
    valE v x = valE v y := by
  have eq := zero_ok v _ h
  rw [norm_ok,valE] at eq
  omega

open Lean Meta Elab Tactic in
private partial def quoteInt (t : Expr) : StateM (Array Expr) Expr := do
  let e := t.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return mkApp (mkConst ``E.num) e
  for (op, name) in [(``HAdd.hAdd, ``E.add), (``HSub.hSub, ``E.sub), (``HMul.hMul, ``E.mul)] do
    if e.isAppOfArity op 6 then
      return mkApp2 (mkConst name) (← quoteInt e.appFn!.appArg!) (← quoteInt e.appArg!)
  let vs ← get
  let i := vs.idxOf e
  if i == vs.size then set (vs.push e)
  return mkApp (mkConst ``E.var) (mkNatLit i)

open Lean Meta Elab Tactic in
elab "polynomial" : tactic => withMainContext do
  let some (_,a,b) := (← instantiateMVars (← getMainTarget)).eq? |
    throwError "expected an equality"
  let (x, vs) := (quoteInt a).run #[]
  let (y, vs) := (quoteInt b).run vs
  let v ← mkListLit (mkConst ``Int) vs.toList
  let p := mkApp4 (mkConst ``sound) v x y (← mkEqRefl (mkConst ``Bool.true))
  unless ← isDefEq (mkApp (mkConst ``zero) (mkApp (mkConst ``norm)
             (mkApp2 (mkConst ``E.sub) x y))) (mkConst ``Bool.true) do
    throwError "polynomial identity failed"
  closeMainGoalUsing `polynomial fun _ _ => pure p

end Kemeny.Check

namespace Kemeny
variable {a b c d : Int}
theorem L (h : 0 ≤ c) (p : a ≤ b) : c*a ≤ c*b := Int.mul_le_mul_of_nonneg_left p h
theorem R (p : a ≤ b) (h : 0 ≤ c) : a*c ≤ b*c := Int.mul_le_mul_of_nonneg_right p h
theorem nn (h : 0 ≤ a) (g : 0 ≤ b) : 0 ≤ a*b := Int.mul_nonneg h g
theorem sq (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact nn h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
theorem diff (g : a ≤ b) : 0 ≤ b-a := Int.sub_nonneg_of_le g
theorem add (p : a ≤ b) (q : c ≤ d) : a+c ≤ b+d := Int.add_le_add p q
theorem cancel (h : 0 < c) (p : c*a ≤ c*b) : a ≤ b := by
  by_cases k : b < a
  · have := Int.mul_lt_mul_of_pos_left k h; omega
  · omega
theorem combine (p : a ≤ b) (e : d-c = b-a) : c ≤ d := by omega

-- Each input supplies a nonnegative difference. Compare their sum with
-- the target difference by a checked polynomial identity.
macro "balance " p:term : tactic => `(tactic| (apply combine $p; polynomial))

end Kemeny
