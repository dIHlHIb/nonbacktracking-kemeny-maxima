import Graphs

/-! Section 6.1. Squared bounds avoid roots. The order is m, n = zm,
and c/z is the absolute error constant. -/
namespace Kemeny
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem product_bound {x a b : Int} (p : x ≤ a) (q : 0 ≤ a+x)
    (r : x ≤ b) (s : 0 ≤ b+x) : x*x ≤ a*b := by
  by_cases h : 0 ≤ x
  · balance add (R p h) (L (Int.le_trans h p) r)
  · balance add (nn (show 0 ≤ 0-x by omega) q) (nn (show 0 ≤ a by omega) s)

private theorem square_three (x y z : Int) :
    (x+y+z)*(x+y+z) ≤ 3*(x*x+y*y+z*z) := by
  balance add (add (sq (x-y)) (sq (y-z))) (sq (x-z))

private theorem end_square {a n : Int} (p : 0 < a) (h : a ≤ n) :
    (9*(a*a)-n*n)*(9*(a*a)-n*n) ≤ 16*(n*n)*((3*a-n)*(3*a-n)) := by
  balance R (Int.mul_self_le_mul_self (show 0 ≤ 3*a+n by omega)
    (show 3*a+n ≤ 4*n by omega)) (sq (3*a-n))

theorem degree_accuracy {n D K c : Int} {A : Config → Prop} {x : Config}
    (i : Inputs A n D K c) (ax : A x) :
    (9*D-2*(n*n))*(9*D-2*(n*n)) ≤ 2000*(n*n)*(score n x+c*n) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_,lo⟩ := i
  obtain ⟨v,lc⟩ := lo x ax
  have hd := h.degree
  have dp := h.mass.positive
  have hn := Int.le_of_lt h.order
  have cn := nn h.cost hn
  have sp := score_nn v hn
  have pos := Int.add_nonneg sp cn
  have np := nn hn v.fits
  have dm := v.holes
  have aa := sq (3*x.a-n)
  have bb := sq (3*x.b-n)
  have hp := sq n
  by_cases q : 0 < x.q
  · obtain ⟨u,w,d⟩ := lc q
    have vl := d.volumes.left
    have vr := d.volumes.right
    have vt := d.volumes.total
    have vu := d.volumes.disjoint
    have va := v.left
    have vb := v.right
    have cap := (size_range v).2.1
    have upper : x.a*x.a+x.b*x.b ≤ n*n := by
      balance add (Int.mul_self_le_mul_self (size_range v).1 cap)
        (coef 2 (nn (Int.le_of_lt va) (Int.le_of_lt vb)))
    have lower := Int.add_nonneg (sq x.a) (sq x.b)
    have delta : (D-(x.a*x.a+x.b*x.b))*(D-(x.a*x.a+x.b*x.b)) ≤
        n*n*(4*(score n x+c*n)) := by
      unfold score; apply product_bound <;> omega
    have a := end_square va (show x.a ≤ n by omega)
    have b := end_square vb (show x.b ≤ n by omega)
    have e : (3*x.a-n)*(3*x.a-n)+(3*x.b-n)*(3*x.b-n) ≤ score n x+c*n := by
      unfold score; omega
    have t := square_three (9*(D-(x.a*x.a+x.b*x.b))) (9*(x.a*x.a)-n*n) (9*(x.b*x.b)-n*n)
    balance add t (add (coef 243 delta)
      (add (coef 3 (add a b)) (add (coef 48 (L hp e)) (coef 980 (nn hp pos)))))
  · have z : x.q = 0 := by have := v.units; omega
    have e : n*n ≤ 40*(score n x+c*n) := by
      have := (size_losses v hn).1
      have hl : leftover n x = n-(x.a+x.b) := by unfold leftover; omega
      have a := (size_losses v hn).2.2
      have b : n*n ≤ 2*((3*(x.a+x.b)-2*n)*(3*(x.a+x.b)-2*n)) +
          18*(n*leftover n x) := by
        rw [hl]
        balance add (sq (3*(x.a+x.b)-2*n-3*(n-(x.a+x.b))))
          (coef 18 (nn (diff (size_range v).2.1) (size_range v).1))
      omega
    have t : (9*D-2*(n*n))*(9*D-2*(n*n)) ≤ (7*(n*n))*(7*(n*n)) := by
      apply product_bound <;> omega
    balance add t (add (coef 49 (L hp e)) (coef 40 (nn hp pos)))

def Correction (E V D n z c : Int) :=
  E-V-z*D ≤ c*z*n ∧ 0 ≤ c*z*n+(E-V-z*D)

def gapError (E V n z : Int) := 9*(E-V)-2*z*n*n

private theorem at_max {n z c D E V K : Int} {x : Config} {A : Config → Prop}
    (hz : 0 < z) (zn : z ≤ n) (zc : z ≤ c) (i : Inputs A n D K c)
    (ax : A x) (st : Stable n K K c x) (cor : Correction E V D n z c) :
    gapError E V n z * gapError E V n z ≤
      500000000000000000000*(c*c*z*n*n*n) := by
  have hn : 0 < n := by omega
  have hp : 0 ≤ c := by omega
  have size : score n x+c*n ≤ 100000000000000000*(c*n) := by
    apply cancel hn
    have := st.2
    rw [Int.mul_add, show n*(c*n) = c*n*n by polynomial,
      show n*(100000000000000000*(c*n)) = 100000000000000000*(c*n*n) by polynomial]
    omega
  have err : (E-V-z*D)*(E-V-z*D) ≤ (c*z*n)*(c*z*n) :=
    product_bound cor.1 cor.2 cor.1 cor.2
  have pp := nn (nn (nn (sq c) (Int.le_of_lt hz)) (sq n)) (Int.le_of_lt hn)
  have t : (c*z*n)*(c*z*n) ≤ c*c*z*n*n*n := by
    balance L (nn (nn (sq c) (Int.le_of_lt hz)) (sq n)) zn
  have d : z*z*((9*D-2*(n*n))*(9*D-2*(n*n))) ≤ 200000000000000000000*(c*c*z*n*n*n) := by
    have s := add (degree_accuracy i ax) (coef 2000 (L (sq n) size))
    balance add (L (sq z) s) (coef 200000000000000000000
      (L (nn (nn hp (Int.le_of_lt hz)) (nn (sq n) (Int.le_of_lt hn))) zc))
  unfold gapError
  balance add (sq (9*(E-V-z*D)-z*(9*D-2*(n*n))))
    (add (coef 162 (add err t)) (add (coef 2 d) (coef 99999999999999999838 pp)))

namespace Graphs
variable {m : Nat} {z c E V : Int}

-- The pointwise walk comparison must supply the other mean on each
-- maximizer, since that mean may have a different denominator.
def Compared (m : Nat) (z c : Int) :=
  (∀ G : Graph m, ∀ e, Mean G .edge z e →
    ∃ v, Mean G .vertex z v ∧ Correction e v (volume G z) (z*m) z c) ∧
  (∀ G : Graph m, ∀ v, Mean G .vertex z v →
    ∃ e, Mean G .edge z e ∧ Correction e v (volume G z) (z*m) z c)

theorem difference (hz : 0 < z) (zc : z ≤ c)
    (pe : Prepared m .edge z c) (pv : Prepared m .vertex z c)
    (be : Construction m .edge z) (bv : Construction m .vertex z)
    (me : Maximum m .edge z E) (mv : Maximum m .vertex z V)
    (cmp : Compared m z c) :
    gapError E V (z*m) z * gapError E V (z*m) z ≤
      500000000000000000000*(c*c*z*(z*m)*(z*m)*(z*m)) := by
  obtain ⟨G,ge⟩ := me.1
  obtain ⟨T,tv⟩ := mv.1
  have := four G hz
  by_cases h : 0 ≤ gapError E V (z*m) z
  · obtain ⟨v,gv,cor⟩ := cmp.1 G E ge
    obtain ⟨⟨x,opt⟩,st⟩ := two_sided hz zc pe be me ge
    have k := at_max hz (by omega) zc (pe G E ge) opt.1 (st x opt) cor
    have := mv.2 G v gv
    exact Int.le_trans (Int.mul_self_le_mul_self h (by unfold gapError; omega)) k
  · obtain ⟨e,te,cor⟩ := cmp.2 T V tv
    obtain ⟨⟨x,opt⟩,st⟩ := two_sided hz zc pv bv mv tv
    have k := at_max hz (by omega) zc (pv T V tv) opt.1 (st x opt) cor
    have := me.2 T e te
    have a : gapError e V (z*m) z ≤ gapError E V (z*m) z := by unfold gapError; omega
    apply Int.le_trans _ k
    balance nn (diff a) (show 0 ≤ 0-gapError E V (z*m) z-gapError e V (z*m) z by omega)

#print axioms difference
end Graphs
end Kemeny
