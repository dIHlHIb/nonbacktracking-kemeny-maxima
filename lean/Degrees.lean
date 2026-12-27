import Upper

/-! Appendix A.2. The half-resistance v on a grid of denominator s
satisfies 2 d v = s (d - 2). All sums below are on that same grid. -/
namespace Kemeny.Degrees

structure Vertex (s : Int) where
  d : Int
  v : Int
  degree : 2 ≤ d
  value : 2*d*v = s*(d-2)

variable {s : Int}

-- The discrete supporting line agrees with r at a and a+1.
theorem secant (hs : 0 ≤ s) (a : Int) (x : Vertex s) :
    2*a*(a+1)*x.v ≤ s*((a+1)*(a-2)+2*(x.d-a)) := by
  have hp : 0 < x.d := by have := x.degree; omega
  have step : 0 ≤ (x.d-a)*(x.d-a-1) := by
    by_cases h : a < x.d
    · exact nn (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  apply cancel hp
  rw [show x.d*(2*a*(a+1)*x.v) = a*(a+1)*(2*x.d*x.v) by polynomial, x.value]
  balance coef 2 (nn hs step)

def count (l : List (Vertex s)) : Int := l.length
def degrees (l : List (Vertex s)) := (l.map Vertex.d).sum
def charge (l : List (Vertex s)) := (l.map Vertex.v).sum

-- At degree sum a j + r the right hand side equals
-- 2 a (a+1) s times F(j,a j+r). This includes r = 0.
theorem balanced (hs : 0 ≤ s) (a r : Int) (l : List (Vertex s))
    (given : degrees l = a*count l+r) :
    2*a*(a+1)*charge l ≤ s*((a+1)*(a-2)*count l+2*r) := by
  have aux : ∀ t : List (Vertex s), 2*a*(a+1)*charge t ≤
      s*((a+1)*(a-2)*count t+2*(degrees t-a*count t)) := by
    intro t
    induction t with
    | nil => simp [charge,count,degrees]
    | cons x t ih =>
      change 2*a*(a+1)*(x.v+charge t) ≤
        s*((a+1)*(a-2)*(count t+1)+2*(x.d+degrees t-a*(count t+1)))
      balance add ih (secant hs a x)
  have p := aux l
  rw [given] at p
  balance p

theorem tangent (hs : 0 ≤ s) (x : Vertex s) : 50*x.v ≤ s*(5+2*x.d) := by
  apply cancel (show 0 < x.d by have := x.degree; omega)
  rw [show x.d*(50*x.v) = 25*(2*x.d*x.v) by polynomial,x.value]
  balance coef 2 (nn hs (sq (x.d-5)))

private theorem tangent_sum (hs : 0 ≤ s) (t : List (Vertex s)) :
    50*charge t ≤ s*(5*count t+2*degrees t) := by
  induction t with
  | nil => simp [charge,count,degrees]
  | cons x t ih =>
    change 50*(x.v+charge t) ≤ s*(5*(count t+1)+2*(x.d+degrees t))
    balance add ih (tangent hs x)

-- k is the number of internal vertices and h the number outside.
-- The internal degree bound uses 2m ≤ 3k and T ≤ 6h-2z.
theorem long_cycle (hs : 0 ≤ s) (ports inside : List (Vertex s)) (k h z : Int)
    (two : count ports = 2) (len : count inside = k)
    (p : degrees ports = 6+z) (u : degrees inside ≤ 5*k+6*h-2*z)
    (hk : 0 ≤ k) (hz : z ≤ 2*h) (big : 14 ≤ k+h) :
    11000*(3*charge ports+charge inside) ≤ 3989*s*(k+h+2) := by
  have a := tangent_sum hs ports
  have b := tangent_sum hs inside
  rw [two,p] at a
  rw [len] at b
  have cost : 50*(3*charge ports+charge inside) ≤ s*(66+15*k+16*h) := by
    balance add (add (coef 3 a) b) (coef 2 (L hs (add u hz)))
  have ar : 220*(66+15*k+16*h) ≤ 3989*(k+h+2) := by omega
  balance add (coef 220 cost) (L hs ar)

-- Appendix A.3, the final conversion to (2). Scale n, q and M
-- by s here. R includes the additive allowance of one.
theorem route_count (n q M s R : Int) (hs : 0 ≤ s) (hm : 0 ≤ M)
    (cost : 22000*R ≤ 4000*n-11*M+22000*s) (count : n-4*q ≤ 8*M+10*s) :
    220000*R ≤ 40000*n-11*(n-4*q)+440000*s := by omega

#print axioms balanced
#print axioms long_cycle
#print axioms route_count
end Kemeny.Degrees
