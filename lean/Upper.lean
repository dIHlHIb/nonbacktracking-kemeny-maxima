import Mass

/-!
Sections 5–6. All inequalities here are homogeneous. In length units λ
one enters n = λ |V|, D = λ² ∑d, W and K in units λ³, and c in units λ.
An absolute bound for the O(1) in (3) and the two O(n²) errors suffices
for c/λ. The two walk choices enter through the last inequality only.
-/
namespace Kemeny
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

macro "coef " n:num h:term:max : term => `(L (by decide : (0:Int) ≤ $n) $h)

-- d is R*, low is L. Slack in the clipped intergroup resistance
-- sum is recorded separately as gap = R* J - W'.
structure Estimate (gs : Groups) (n D J d low B W K c gap : Int) : Prop where
  mass : Mass gs D J
  order : 0 < n
  fits : S gs ≤ n
  degree : D ≤ n*n
  cost : 0 ≤ c
  outside : 0 ≤ B
  count : B ≤ n-S gs
  diameter : d ≤ n
  resistance : 220000*d + 11*B ≤ 40000*(n-S gs) + 220000*c
  low_nn : 0 ≤ low
  omitted : 200000000*low ≤ 800000000*c*n + n*B
  gap_nn : 0 ≤ gap
  weighted : W + gap ≤ d*J + 2*low*d + c*n*n
  walk : K ≤ W + c*n*n

-- A cubic measure of the shortfall. Division by 4 n³ gives
-- 1 - 297 K/n³ + 3267 c/n.
def loss (n K c : Int) := 4*(n*n*n - 297*K + 3267*c*n*n)

variable {gs : Groups} {n D J d low B W K c gap : Int}

private theorem charge (h : Estimate gs n D J d low B W K c gap) :
    100000000*(K + gap - 10*c*n*n - d*J) ≤ n*n*B := by
  have p := coef 2 (L h.low_nn h.diameter)
  balance add (coef 100000000 (add (add h.walk h.weighted) p))
    (L (Int.le_of_lt h.order) h.omitted)

private theorem small_mass (h : Estimate gs n D J d low B W K c gap)
    (small : 500*J ≤ n*n) : n*n*n + 1188*gap ≤ loss n K c := by
  have hb : B ≤ n := by have := h.count; have := size_nn gs; omega
  have a : 100000000*(K+gap-10*c*n*n) ≤ 200001*(n*n*n) := by
    balance add (add (charge h) (L (sq n) hb))
      (add (coef 100000000 (R h.diameter h.mass.nonneg))
           (coef 200000 (L (Int.le_of_lt h.order) small)))
  have hc : 0 ≤ c*n*n := by balance nn h.cost (sq n)
  have hn := nn (sq n) (Int.le_of_lt h.order)
  rw [show 10*c*n*n = 10*(c*n*n) by polynomial] at a
  unfold loss
  rw [show 3267*c*n*n = 3267*(c*n*n) by polynomial]
  omega

-- This is the absorption in (7). It uses ε = 1/200000000 and δ = 1/20000.
theorem absorption (h : Estimate gs n D J d low B W K c gap)
    (large : n*n ≤ 500*J) :
    220000000*(K+gap-11*c*n*n) + 11*n*n*B ≤ 40000000*(n-S gs)*J := by
  have hj : J ≤ n*n := by
    have := (mass_bound h.mass).1
    have := Int.mul_self_le_mul_self (size_nn gs) h.fits
    have := h.mass.nonneg
    omega
  have pc : c*J ≤ c*n*n := by balance L h.cost hj
  have pr : 220000000*(d*J-c*n*n)+22*n*n*B ≤ 40000000*(n-S gs)*J := by
    balance add (coef 1000 (R h.resistance h.mass.nonneg))
      (add (coef 22 (R large h.outside)) (coef 220000000 pc))
  have hb : 0 ≤ n*n*B := nn (sq n) h.outside
  have po : 220000000*(K+gap-10*c*n*n-d*J) ≤ 11*n*n*B := by
    have := charge h
    rw [Int.mul_assoc 11]
    have e : 11*(n*n)*B = 11*(n*n*B) := by polynomial
    rw [e]
    omega
  balance add pr po

theorem cubic_identity (n s j : Int) :
    4*(n*n*n-54*(n-s)*j) =
    (3*s-2*n)*(3*s-2*n)*(3*s+n) + 27*(n-s)*(s*s-8*j) := by polynomial

private theorem large_loss (h : Estimate gs n D J d low B W K c gap)
    (large : n*n ≤ 500*J) :
    20000*(n*((3*S gs-2*n)*(3*S gs-2*n)) +
      27*(n-S gs)*(S gs*S gs-8*J) + 1188*gap) + n*n*B ≤ 20000*loss n K c := by
  have main : 20000*(1188*(K+gap-11*c*n*n) - 216*(n-S gs)*J) + n*n*B ≤ 0 := by
    have h₁ := absorption h large
    have h₂ := nn (sq n) h.outside
    have h₃ : 11*n*n*B = 11*(n*n*B) := by polynomial
    have h₄ : 40000000*(n-S gs)*J = 40000000*((n-S gs)*J) := by polynomial
    have h₅ : 216*(n-S gs)*J = 216*((n-S gs)*J) := by polynomial
    rw [h₃,h₄] at h₁
    rw [h₅]
    omega
  unfold loss
  balance add main (coef 60000 (nn (size_nn gs) (sq (3*S gs-2*n))))

-- Replace the factor n-S in the mass loss by a uniform multiple of n.
private theorem uniform_loss (s j : Int) (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hsn : s ≤ n) (hj : 0 ≤ j) (hb : 8*j ≤ s*s) :
    n*(s*s-8*j) ≤ 4*(n*((3*s-2*n)*(3*s-2*n)) + 27*(n-s)*(s*s-8*j)) := by
  have ha := nn (diff hsn) (diff hb)
  by_cases h : 6*s ≤ 5*n
  · balance add (L (diff hb) h) (add (coef 102 ha) (coef 4 (nn hn (sq (3*s-2*n)))))
  · have e : n ≤ 2*(3*s-2*n) := by omega
    have hh := Int.mul_self_le_mul_self hn e
    balance add (L hn (add (Int.mul_self_le_mul_self hs hsn) hh))
      (add (coef 8 (nn hn hj)) (coef 108 ha))

/-- The sharp upper estimate and five simultaneous stability bounds.
    No asymptotic assumptions or threshold on the order are used. -/
theorem upper (h : Estimate gs n D J d low B W K c gap) :
    297*K ≤ n*n*n + 3267*c*n*n ∧
    n*n*B ≤ 20000*loss n K c ∧
    n*((3*S gs-2*n)*(3*S gs-2*n)) ≤ 4*loss n K c ∧
    n*(S gs*S gs-8*J) ≤ 4*loss n K c ∧
    spread gs ≤ 4*loss n K c ∧ 1188*gap ≤ loss n K c := by
  have hn := Int.le_of_lt h.order
  have hs := size_nn gs
  have hj := h.mass.nonneg
  obtain ⟨cap,sp,_⟩ := mass_bound h.mass
  have ha := nn hn (sq (3*S gs-2*n))
  have hp := nn (nn (by decide : (0:Int) ≤ 27) (diff h.fits)) (diff cap)
  have hg := h.gap_nn
  have hB := nn (sq n) h.outside
  have he : 0 ≤ loss n K c ∧ n*n*B ≤ 20000*loss n K c ∧
      n*((3*S gs-2*n)*(3*S gs-2*n)) ≤ 4*loss n K c ∧
      n*(S gs*S gs-8*J) ≤ 4*loss n K c ∧ 1188*gap ≤ loss n K c := by
    by_cases big : n*n ≤ 500*J
    · have := large_loss h big
      have := uniform_loss _ _ hn hs h.fits hj cap
      omega
    · have := small_mass h (by omega)
      have h₁ : n*n*B ≤ n*n*n := L (sq n) (by have := h.count; omega)
      have h₂ : n*((3*S gs-2*n)*(3*S gs-2*n)) ≤ 4*(n*n*n) := by
        balance L hn (nn (show 0 ≤ 3*S gs by omega)
          (show 0 ≤ 4*n-3*S gs by have := h.fits; omega))
      have h₃ : n*(S gs*S gs-8*J) ≤ n*n*n := by
        balance L hn (add (Int.mul_self_le_mul_self hs h.fits) (coef 8 hj))
      omega
  have h₄ := R h.fits (diff cap)
  have e := he.1
  unfold loss at e
  omega

#print axioms absorption
#print axioms upper
end Kemeny
