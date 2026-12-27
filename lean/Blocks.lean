import Std

/-!
Appendix A.2. Unreduced nonnegative fractions, compared by cross
multiplication. Every denominator in a reported comparison must be positive.
There is no input table of computed energies or exceptional flows.
-/
namespace Kemeny.Blocks
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
structure Q where
  n : Nat
  d : Nat

def plus (x y : Q) : Q := ⟨x.n*y.d+y.n*x.d, x.d*y.d⟩
def times (x y : Q) : Q := ⟨x.n*y.n,x.d*y.d⟩
def over (x y : Q) : Q := ⟨x.n*y.d,x.d*y.n⟩
def mul (k : Nat) (x : Q) : Q := ⟨k*x.n,x.d⟩
def le (x y : Q) : Bool := 0 < x.d && 0 < y.d && x.n*y.d ≤ y.n*x.d
def eq (x y : Q) : Bool := le x y && le y x

-- r(d) = 1/2 - 1/d. An invalid degree fails the comparison.
def r (d : Nat) : Q := ⟨d-2,if d < 2 then 0 else 2*d⟩
def F (j s : Nat) :=
  let a := s/j
  let l := s%j
  plus (mul (j-l) (r a)) (mul l (r (a+1)))

structure Case where
  i : Nat
  k : Nat
  h : Nat
  z : Nat
  deriving DecidableEq, BEq, Repr

namespace Case
def b (x : Case) := x.k+x.h+2
def chords (x : Case) := if x.i = 1 then 0 else 3*x.k/2-2
def contacts (x : Case) := min (x.k*x.h) (x.i*(3*x.h-x.z))
def U (x : Case) := times ⟨1,2⟩ (plus (mul 3 (F 2 (6+x.z)))
  (F x.k (2*x.k+2*x.chords+x.contacts)))
-- 2/11 - 1/2000 = 3989/22000.
def budget (x : Case) : Q := ⟨3989*x.b,22000⟩
def failed (x : Case) := !le x.U x.budget

def p (x : Case) := x.k+x.z-x.h
def H (x : Case) : Q := ⟨2+x.z,6+x.z⟩
def L (x : Case) := plus x.H (mul 2 (r (x.b-1)))
def direct (x : Case) := if x.i = 1 then 1 else 0
def P (x : Case) := over ⟨1,1⟩
  (plus (over ⟨x.p,1⟩ x.L) (over ⟨x.direct,1⟩ x.H))
def via (x : Case) := over x.P x.L
def edge (x : Case) := mul x.direct (over x.P x.H)
def cost (x : Case) := plus x.H x.P

def tight (x : Case) := x == ⟨1,1,1,2⟩

-- Conservation, the current cap, port sum of squares and energy.
-- In the tight case also test the three equal currents for the diamond.
def replacement (x : Case) : Bool :=
  0 < x.p && x.h < x.z &&
  eq (plus (mul x.p x.via) x.edge) ⟨1,1⟩ &&
  le x.via ⟨1,2⟩ && le x.edge ⟨1,2⟩ &&
  le (plus (mul x.p (times x.via x.via)) (times x.edge x.edge)) ⟨1,2⟩ &&
  eq (plus (mul x.p (times x.L (times x.via x.via)))
           (times x.H (times x.edge x.edge))) x.P &&
  if x.tight then
    eq x.H ⟨1,2⟩ && eq x.P ⟨5,22⟩ && eq x.cost ⟨2*x.b,11⟩ &&
    eq (mul 3 ⟨1,3⟩) ⟨1,1⟩ && le (mul 3 ⟨1,9⟩) ⟨1,2⟩ &&
    eq (plus x.H (mul 3 (times x.H ⟨1,9⟩))) ⟨2,3⟩ && le ⟨2,3⟩ x.budget
  else le x.cost x.budget

def good (x : Case) :=
  if x.failed then x.replacement else le x.U x.budget
end Case

def limit (i k h : Nat) := if k = i then 2*h else h
def casesFor (i : Nat) : List Case :=
  ((List.range 14).filter (i ≤ ·)).flatMap fun k =>
    (List.range (14-k)).flatMap fun h =>
      (List.range (limit i k h + 1)).map fun z => ⟨i,k,h,z⟩

def casesAll := casesFor 1 ++ casesFor 2

def exceptional : List Case :=
  [⟨1,1,1,2⟩,⟨1,1,2,3⟩,⟨1,1,2,4⟩,⟨1,1,3,5⟩,⟨1,1,3,6⟩,
   ⟨2,2,1,2⟩,⟨2,2,2,3⟩,⟨2,2,2,4⟩,⟨2,2,3,5⟩,⟨2,2,3,6⟩]

theorem coverage (i k h z : Nat) :
    Case.mk i k h z ∈ casesAll ↔
      (i = 1 ∨ i = 2) ∧ i ≤ k ∧ k+h ≤ 13 ∧ z ≤ limit i k h := by
  have mem (j : Nat) : Case.mk i k h z ∈ casesFor j ↔
      i = j ∧ j ≤ k ∧ k+h ≤ 13 ∧ z ≤ limit j k h := by
    simp only [casesFor, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map, Case.mk.injEq]
    constructor
    · rintro ⟨k',⟨_,hk⟩,h',hh,z',hz,rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,hk,by omega,by omega⟩
    · rintro ⟨rfl,hk,hh,hz⟩
      exact ⟨k,⟨by omega,hk⟩,h,by omega,z,by omega,rfl,rfl,rfl,rfl⟩
  rw [casesAll,List.mem_append,mem,mem]
  by_cases a : i = 1
  · simp [a]
  by_cases b : i = 2
  · simp [b]
  simp [a,b]

theorem census : casesAll.length = 963 ∧ casesAll.filter Case.failed = exceptional ∧
    exceptional.length = 10 ∧ exceptional.filter Case.tight = [⟨1,1,1,2⟩] := by decide +kernel
theorem flows : exceptional.all Case.replacement = true := by decide +kernel

theorem certificate (i k h z : Nat) (kind : i = 1 ∨ i = 2) (low : i ≤ k)
    (small : k+h ≤ 13) (contact : z ≤ limit i k h) :
    let x := Case.mk i k h z
    (x.failed = true ↔ x ∈ exceptional) ∧ x.good = true := by
  have hm := (coverage i k h z).mpr ⟨kind,low,small,contact⟩
  have he : (Case.mk i k h z).failed = true ↔ Case.mk i k h z ∈ exceptional := by
    rw [← census.2.1, List.mem_filter]; simp [hm]
  refine ⟨he,?_⟩
  unfold Case.good
  split
  · next hf => exact List.all_eq_true.mp flows _ (he.mp hf)
  · next hf => simp [Case.failed] at hf; exact hf

-- The large range after the tangent bound, with denominators cleared.
theorem large (k h : Nat) (size : 14 ≤ k+h) :
    22000*(66+15*k+16*h) ≤ 100*3989*(k+h+2) := by omega

#print axioms census
#print axioms flows
#print axioms certificate
#print axioms large
end Kemeny.Blocks
