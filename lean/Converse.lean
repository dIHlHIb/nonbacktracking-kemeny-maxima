import Necessity

/-! Section 6.1, with a polynomial lower bound in place of Taylor's formula.
u and v denote the two degree sums. The cross inequality is the price
8q/11 per pair. No assumption of equal end sizes is needed. -/
namespace Kemeny
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Volumes (n D c u v : Int) (x : Config) : Prop where
  left : x.a*x.a ≤ u + c*n + 2*x.m
  right : x.b*x.b ≤ v + c*n + 2*x.m
  range : 0 ≤ u ∧ u ≤ D ∧ 0 ≤ v ∧ v ≤ D
  disjoint : u+v ≤ D
  degree : D ≤ n*n
  total : D ≤ x.a*x.a+x.b*x.b+4*(c*n)+2*(n*leftover n x)

structure LowerData (n D W K c u v : Int) (x : Config) : Prop where
  volumes : Volumes n D c u v x
  cross : 8*x.q*u*v ≤ 11*D*W
  walk : W ≤ K+c*n*n

variable {n D c u v W K : Int} {x : Config}

theorem size_losses (h : Valid n x) (hn : 0 ≤ n) :
    (3*(x.a+x.b)-2*n)*(3*(x.a+x.b)-2*n) ≤ 2*score n x ∧
    9*((x.a-x.b)*(x.a-x.b)) ≤ 2*score n x ∧
    9*(n*leftover n x) ≤ score n x := by
  have eq : (3*(x.a+x.b)-2*n)*(3*(x.a+x.b)-2*n)+9*((x.a-x.b)*(x.a-x.b)) +
      18*x.m+18*(n*leftover n x) = 2*score n x := by unfold score; polynomial
  have := nn hn h.fits
  have := h.holes
  have := sq (3*(x.a+x.b)-2*n)
  have := sq (x.a-x.b)
  omega

theorem size_range (h : Valid n x) :
    0 ≤ x.a+x.b ∧ x.a+x.b ≤ n ∧ 4*x.q ≤ n := by
  have hl := h.fits
  unfold leftover at hl
  have := h.left; have := h.right; have := h.units; omega

private theorem ideal (hn : 0 ≤ n) (h : Valid n x) :
    4*(n*n*n) ≤ 27*(4*x.q)*((x.a+x.b)*(x.a+x.b)-3*((x.a-x.b)*(x.a-x.b))) +
      29*(n*score n x) := by
  obtain ⟨ha,hb,hc⟩ := size_losses h hn
  obtain ⟨pos,cap,q⟩ := size_range h
  have a := R (show 3*(x.a+x.b)+n ≤ 4*n by omega) (sq (3*(x.a+x.b)-2*n))
  have b := R q (sq (x.a-x.b))
  have e := L h.fits (Int.mul_self_le_mul_self pos cap)
  have k := add (add a (coef 4 (L hn ha))) (add (coef 81 b) (coef 9 (L hn hb)))
  have t := add (coef 27 e) (coef 3 (L hn hc))
  have p := add k t
  unfold leftover at p
  balance p

theorem ideal_cross (hn : 0 ≤ n) (h : Valid n x) :
    n*n*n*(x.a*x.a+x.b*x.b) ≤ 54*(4*x.q)*(x.a*x.a)*(x.b*x.b) +
        8*(n*n*n)*score n x := by
  obtain ⟨pos,cap,_⟩ := size_range h
  have aa := sq x.a
  have bb := sq x.b
  have ar : x.a*x.a+x.b*x.b ≤ n*n := by
    balance add (Int.mul_self_le_mul_self pos cap)
      (coef 2 (nn (Int.le_of_lt h.left) (Int.le_of_lt h.right)))
  have ab := R (ideal hn h) (Int.add_nonneg aa bb)
  have g := nn hn (score_nn h hn)
  have fourth := sq ((x.a-x.b)*(x.a-x.b))
  apply cancel (by decide : (0:Int)<4)
  balance add (add ab (coef 216 (nn h.units fourth)))
    (add (coef 29 (R ar g)) (coef 3 (nn (sq n) g)))

private theorem perturb (h : Valid n x) (d : Volumes n D c u v x)
    (hn : 0 ≤ n) (hc : 0 ≤ c) :
    n*n*n*D ≤ 54*(4*x.q)*u*v+120*(n*n*n)*(score n x+c*n) := by
  obtain ⟨hu,ud,_,_⟩ := d.range
  have he := nn hn h.fits
  have hm := h.holes
  have hs := sq (3*x.a-n)
  have ht := sq (3*x.b-n)
  have cn := nn hc hn
  have hp := score_nn h hn
  have pa : x.a*x.a ≤ u+(score n x+c*n) := by unfold score; have := d.left; omega
  have pb : x.b*x.b ≤ v+(score n x+c*n) := by unfold score; have := d.right; omega
  have pd : D ≤ x.a*x.a+x.b*x.b+4*(score n x+c*n) := by
    unfold score; have := d.total; omega
  obtain ⟨_,s,q⟩ := size_range h
  have bb := Int.mul_self_le_mul_self (Int.le_of_lt h.right)
    (show x.b ≤ n by have := h.left; omega)
  have pos := Int.add_nonneg hp cn
  have prod : x.a*x.a*(x.b*x.b) ≤ u*v+2*(n*n)*(score n x+c*n) := by
    balance add (add (R pa (sq x.b)) (L hu pb))
      (R (add bb (Int.le_trans ud d.degree)) pos)
  have pq := nn (sq n) hn
  balance add (add (L pq pd) (ideal_cross hn h))
    (add (coef 54 (L (coef 4 h.units) prod))
      (add (coef 108 (R q (nn (sq n) pos))) (coef 8 (nn pq cn))))

theorem converse (ord : 0 < n) (hc : 0 ≤ c) (hd : 0 < D) (hk : 0 ≤ K)
    (h : Valid n x) (data : 0 < x.q → ∃ u v, LowerData n D W K c u v x) :
    n*n*n ≤ 297*K+4617*(n*(score n x+c*n)) := by
  have hn := Int.le_of_lt ord
  have hp := score_nn h hn
  have cn := nn hc hn
  have pos := Int.add_nonneg hp cn
  have np := nn hn pos
  by_cases small : n*n ≤ 40*(score n x+c*n)
  · have a : n*n*n ≤ 40*(n*(score n x+c*n)) := by balance R small hn
    omega
  have hq : 0 < x.q := by
    by_cases q : 0 < x.q
    · exact q
    · have z : x.q = 0 := by have := h.units; omega
      have t := ideal hn h
      rw [z] at t
      simp only [Int.mul_zero, Int.zero_mul, Int.zero_add] at t
      have e : n*n ≤ 40*(score n x+c*n) := by
        apply cancel ord
        rw [← Int.mul_assoc n n n, show n*(40*(score n x+c*n)) =
          40*(n*score n x)+40*(n*(c*n)) by polynomial]
        have := nn hn hp; have := nn hn cn; omega
      contradiction
  obtain ⟨u,v,d⟩ := data hq
  have ub : n*n ≤ 36*D := by
    have e : n*n ≤ 2*((3*x.a-n)*(3*x.a-n))+18*(x.a*x.a) := by balance sq (6*x.a-n)
    have := d.volumes.left
    have := d.volumes.range.2.1
    have := h.holes; have := sq (3*x.b-n); have := nn hn h.fits
    have := sq (3*x.a-n)
    unfold score at small
    omega
  apply cancel hd
  have b := perturb h d.volumes hn hc
  balance add (add b (coef 27 d.cross))
    (add (coef 297 (L (Int.le_of_lt hd) d.walk))
      (add (coef 120 (R ub np)) (coef 297 (nn (nn (Int.le_of_lt hd) hn) hp))))

#print axioms ideal_cross
#print axioms converse
end Kemeny
