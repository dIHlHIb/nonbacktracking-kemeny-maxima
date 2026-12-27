import Upper

namespace Kemeny.Unit
/-! A four-clique with ports 0 and 1. Currents have a common
denominator. Write p for 01, x,y for 02,03, u,v for 21,31 and
w for 23. All currents are signed. t is the flow through each stub. -/

def conserves (t p x y u v w : Int) :=
  p+x+y = t ∧ p+u+v = t ∧ x = u+w ∧ y+w = v

-- Half-resistances in twelfths are 3,3,2,2. Internal edge
-- resistances in twelfths are therefore 6,5,5,5,5,4.
def energy12 (p x y u v w : Int) :=
  6*p*p+5*(x*x+y*y+u*u+v*v)+4*w*w

def charge12 (t p x y u v w : Int) := energy12 p x y u v w+6*t*t

-- 12 · 5/22 = 30/11 and 12 · 8/11 = 96/11.
theorem minimum (t p x y u v w : Int) (h : conserves t p x y u v w) :
    30*t*t ≤ 11*energy12 p x y u v w ∧
    96*t*t ≤ 11*charge12 t p x y u v w := by
  obtain ⟨a,_,b,c⟩ := h
  subst t x v
  have base : 30*(p+(u+w)+y)*(p+(u+w)+y) ≤ 11*energy12 p (u+w) y u (y+w) w := by
    unfold energy12
    apply cancel (by decide : (0:Int)<11)
    let i := p+(u+w)+y
    have hp := coef 6 (sq (11*p-5*i))
    have hx := add (sq (11*(u+w)-3*i)) (sq (11*y-3*i))
    have hu := add (sq (11*u-3*i)) (sq (11*(y+w)-3*i))
    have s := add (add hp (coef 5 (add hx hu))) (coef 4 (sq (11*w)))
    dsimp only [i] at s
    balance s
  refine ⟨base,?_⟩
  unfold charge12
  balance base

-- A unit on the grid with denominator 11, or any multiple.
theorem attain (k : Int) :
    conserves (11*k) (5*k) (3*k) (3*k) (3*k) (3*k) 0 ∧
    11*energy12 (5*k) (3*k) (3*k) (3*k) (3*k) 0 = 30*(11*k)*(11*k) ∧
    11*charge12 (11*k) (5*k) (3*k) (3*k) (3*k) (3*k) 0 = 96*(11*k)*(11*k) := by
  unfold conserves charge12 energy12
  repeat' first | constructor | polynomial

-- Sum the separate port halves even when adjacent units share a bridge.
structure Flow (t : Int) where
  p : Int
  x : Int
  y : Int
  u : Int
  v : Int
  w : Int
  feasible : conserves t p x y u v w

def cost {t : Int} (f : Flow t) := charge12 t f.p f.x f.y f.u f.v f.w

theorem series {t : Int} (fs : List (Flow t)) :
    96*t*t*(fs.length : Int) ≤ 11*(fs.map cost).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,List.map_cons,List.sum_cons]
    have one : 96*t*t ≤ 11*cost f := (minimum _ _ _ _ _ _ _ f.feasible).2
    rw [Int.mul_add 11]
    change 96*t*t*((fs.length:Int)+1) ≤ _
    rw [Int.mul_add, Int.mul_one, Int.add_comm]
    exact add one ih

#print axioms minimum
#print axioms attain
#print axioms series
end Kemeny.Unit
