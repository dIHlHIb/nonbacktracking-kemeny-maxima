import Ends

/-! Transfer from the pair realizing R* to the two selected groups.
The graph arguments needed for the transfer are specified by BridgeData.
The configuration predicate used later is arbitrary, so its membership
can require separation of every pair of end vertices. -/
namespace Kemeny
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

-- Statistics of a configuration, in the same length units as Estimate.
structure Config where
  a : Int
  b : Int
  q : Int
  m : Int

def leftover (n : Int) (x : Config) := n-x.a-x.b-4*x.q

-- 9 n² times the paper's F.
def score (n : Int) (x : Config) :=
  (3*x.a-n)*(3*x.a-n)+(3*x.b-n)*(3*x.b-n)+9*x.m+9*(n*leftover n x)

structure Valid (n : Int) (x : Config) : Prop where
  left : 0 < x.a
  right : 0 < x.b
  units : 0 ≤ x.q
  holes : 0 ≤ x.m
  fits : 0 ≤ leftover n x

theorem score_nn {n : Int} {x : Config} (v : Valid n x) (hn : 0 ≤ n) : 0 ≤ score n x := by
  have := sq (3*x.a-n); have := sq (3*x.b-n); have := v.holes; have := nn hn v.fits
  unfold score; omega

structure BridgeData (gs : Groups) (n D d low c gap : Int)
    (a b : Group) (x : Config) (r : Int) : Prop where
  valid : Valid n x
  first : x.a = a.s
  second : x.b = b.s
  edges : 2*x.m ≤ (a.s*a.s-a.h)+(b.s*b.s-b.h)+low
  pair : (d-r-c)*(a.h*b.h) ≤ D*gap
  unused : 0 ≤ n-S gs-4*x.q
  route : 220000*r + 11*(n-S gs-4*x.q) ≤ 40000*(n-S gs) + 220000*c

variable {gs : Groups} {n D J d low B W K c gap r : Int} {a b : Group} {x : Config}

private theorem transfer (h : Estimate gs n D J d low B W K c gap)
    (e : TwoEnds gs n K c a b) (t : BridgeData gs n D d low c gap a b x r) :
    (d-r-c)*J ≤ 1024*gap := by
  have ge := h.gap_nn
  by_cases p : 0 ≤ d-r-c
  · have prod : n*n*(n*n) ≤ 1024*(a.h*b.h) := by
      balance add (R e.heavyA (sq n)) (L (coef 32 a.weight) e.heavyB)
    have hj : J ≤ n*n := by
      have := (mass_bound h.mass).1
      have := Int.mul_self_le_mul_self (size_nn gs) h.fits
      have := h.mass.nonneg; omega
    apply cancel (Int.mul_pos h.order h.order)
    balance add (L p (add (L (sq n) hj) prod)) (coef 1024 (add t.pair (R h.degree ge)))
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt (by omega : ¬0 < d-r-c))
        h.mass.nonneg
    omega

private theorem low_loss (h : Estimate gs n D J d low B W K c gap) :
    n*low ≤ 4*(c*n*n) + loss n K c := by
  have eq : 200000000*(n*low) ≤ 800000000*(c*n*n) + n*n*B := by
    balance L (Int.le_of_lt h.order) h.omitted
  have := (upper h).2.1
  have := nn (sq n) h.outside
  omega

private theorem route_loss (h : Estimate gs n D J d low B W K c gap)
    (big : n*n ≤ 500*J) (e : TwoEnds gs n K c a b)
    (t : BridgeData gs n D d low c gap a b x r) :
    n*n*(n-S gs-4*x.q) ≤ 40000000*(loss n K c+c*n*n) := by
  have hj : J ≤ n*n := by
    have := (mass_bound h.mass).1
    have := Int.mul_self_le_mul_self (size_nn gs) h.fits
    have := h.mass.nonneg; omega
  have pc : c*J ≤ c*n*n := by balance L h.cost hj
  have z : K ≤ r*J+1024*gap+2*(n*low)+3*(c*n*n) := by
    balance add (add (add h.walk h.weighted) (coef 2 (L h.low_nn h.diameter)))
      (add (add (transfer h e t) pc) h.gap_nn)
  have main : 220000*(r*J-c*n*n)+11*(J*(n-S gs-4*x.q)) ≤ 40000*((n-S gs)*J) := by
    balance add (R t.route h.mass.nonneg) (coef 220000 pc)
  have cub : 54*((n-S gs)*J) ≤ n*n*n := by
    have cp := cubic_identity n (S gs) J
    have h₁ := nn (sq (3*S gs-2*n)) (Int.add_nonneg
      (coef 3 (size_nn gs)) (Int.le_of_lt h.order))
    have h₂ := nn (coef 27 (diff h.fits)) (diff (mass_bound h.mass).1)
    rw [show 54*(n-S gs)*J = 54*((n-S gs)*J) by polynomial] at cp
    omega
  have bound : n*n*(n-S gs-4*x.q) ≤ 500*(J*(n-S gs-4*x.q)) := by
    balance R big t.unused
  have eq : loss n K c = 4*(n*n*n-297*K+3267*(c*n*n)) := by unfold loss; polynomial
  have := low_loss h
  have := (upper h).2.2.2.2.2
  have := h.gap_nn
  have hc : 0 ≤ c*n*n := by balance nn h.cost (sq n)
  omega

theorem necessity (h : Estimate gs n D J d low B W K c gap)
    (near : 1000000000*loss n K c ≤ n*n*n)
    (e : TwoEnds gs n K c a b) (t : BridgeData gs n D d low c gap a b x r) :
    n*score n x ≤ 400000000*(loss n K c+c*n*n) := by
  have h₁ := route_loss h (near_size h near).1 e t
  have h₂ : n*n*leftover n x ≤ 40000500*loss n K c + 40000000*(c*n*n) := by
    unfold leftover; rw [t.first,t.second]
    balance add h₁ e.rest
  have h₃ : 2*(n*x.m) ≤ 250001*loss n K c+4*(c*n*n) := by
    balance add (L (Int.le_of_lt h.order) t.edges) (add e.missing (low_loss h))
  have eq : n*score n x = n*((3*a.s-n)*(3*a.s-n)+(3*b.s-n)*(3*b.s-n)) +
      9*(n*x.m) + 9*(n*n*leftover n x) := by
    unfold score; rw [t.first,t.second]; polynomial
  have := e.sizes
  have := (upper h).2.2.2.2.2
  have := h.gap_nn
  have hc : 0 ≤ c*n*n := by balance nn h.cost (sq n)
  omega

#print axioms necessity
end Kemeny
