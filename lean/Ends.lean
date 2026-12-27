import Upper

/-! The two large groups in Section 6. A filter keeps occurrences, so two
groups of identical sizes and weights are still counted separately. -/
namespace Kemeny
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def middle (n : Int) (g : Group) : Bool := decide (n < 4*g.s ∧ 5*g.s < 2*n)
def ends (n : Int) (gs : Groups) := gs.filter (middle n)
def variance (n : Int) := total fun g => g.s * ((3*g.s-n)*(3*g.s-n))

variable {gs : Groups} {n D J d low B W K c gap : Int}

private theorem shifted (n t : Int) (l : Groups) :
    2*variance n l ≤
      9*total (fun g => g.s*(2*g.s-t)*(2*g.s-t)) l + S l*((3*t-2*n)*(3*t-2*n)) := by
  induction l with
  | nil => simp [variance,S,total]
  | cons g l ih =>
    unfold variance S at *
    simp only [total]
    apply combine (add ih (coef 2 (nn (Int.le_of_lt g.size) (sq (3*g.s-3*t+n)))))
    -- 9u²+v²-2(3s-n)² = 2(3s-3t+n)², where u=2s-t, v=3t-2n.
    polynomial

private theorem outside_middle (n : Int) (hn : 0 ≤ n) (l : Groups) :
    n*n*(S l - S (ends n l)) ≤ 25*variance n l := by
  induction l with
  | nil => simp [S,total,ends,variance]
  | cons g l ih =>
    have hp := Int.le_of_lt g.size
    by_cases h : middle n g = true
    · have he : ends n (g::l) = g::ends n l := by simp [ends,h]
      rw [he]
      change n*n*(g.s+S l-(g.s+S (ends n l))) ≤
        25*(g.s*((3*g.s-n)*(3*g.s-n))+variance n l)
      balance add ih (coef 25 (nn hp (sq (3*g.s-n))))
    · have he : ends n (g::l) = ends n l := by simp [ends,h]
      rw [he]
      change n*n*(g.s+S l-S (ends n l)) ≤
        25*(g.s*((3*g.s-n)*(3*g.s-n))+variance n l)
      simp only [middle,decide_eq_true_eq] at h
      have bound : n*n ≤ 25*((3*g.s-n)*(3*g.s-n)) := by
        by_cases a : n < 4*g.s
        · balance Int.mul_self_le_mul_self hn (show n ≤ 5*(3*g.s-n) by omega)
        · balance Int.mul_self_le_mul_self hn (show n ≤ 5*(n-3*g.s) by omega)
      balance add ih (L hp bound)

private theorem exactly_two (l : Groups) (h : ∀ g ∈ l, n < 4*g.s ∧ 5*g.s < 2*n)
    (lo : 2*n < 5*S l) (hi : 4*S l ≤ 3*n) : ∃ a b, l = [a,b] := by
  match l with
  | [] => have : S [] = 0 := rfl; omega
  | [a] =>
    have := h a (by simp)
    have : S [a] = a.s := Int.add_zero _
    omega
  | [a,b] => exact ⟨a,b,rfl⟩
  | a::b::e::l =>
    have := h a (by simp)
    have := h b (by simp)
    have := h e (by simp)
    have := size_nn l
    change 4*(a.s+(b.s+(e.s+S l))) ≤ 3*n at hi
    omega

private theorem monotone_filter (f : Group → Int) (p : ∀ g, 0 ≤ f g) (l : Groups) :
    total f (ends n l) ≤ total f l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons g l ih =>
    by_cases h : middle n g = true
    · rw [show ends n (g::l) = g::ends n l by simp [ends,h]]
      exact add (Int.le_refl (f g)) ih
    · rw [show ends n (g::l) = ends n l by simp [ends,h]]
      exact Int.le_trans ih (Int.le_add_of_nonneg_left (p g))

theorem concentration (h : Estimate gs n D J d low B W K c gap) :
    variance n gs ≤ 20*loss n K c ∧ n*n*(S gs - S (ends n gs)) ≤ 500*loss n K c := by
  obtain ⟨_,_,hs,_,hv,_⟩ := upper h
  have t := shifted n (S gs) gs
  change 2*variance n gs ≤ 9*spread gs + _ at t
  have := R h.fits (sq (3*S gs-2*n))
  have := outside_middle n (Int.le_of_lt h.order) gs
  omega

theorem clipping_loss (h : Estimate gs n D J d low B W K c gap)
    (big : n*n ≤ 500*J) :
    n*(U gs-H gs) ≤ 250000*loss n K c := by
  obtain ⟨cap,_,clip⟩ := mass_bound h.mass
  have area := Int.le_trans (area_le gs) (Int.mul_self_le_mul_self (size_nn gs) h.fits)
  have du : D*U gs ≤ n*n*(n*n) :=
    Int.le_trans (R h.degree (area_nn gs)) (L (sq n) area)
  have s := Int.mul_self_le_mul_self (sq n) big
  have t : U gs-H gs ≤ 62500*(S gs*S gs-8*J) := by
    have pos := Int.mul_pos h.order h.order
    apply cancel (Int.mul_pos pos pos)
    balance add (R s (diff (cap_sum gs))) (coef 62500 (add clip (R du (diff cap))))
  have := (upper h).2.2.2.1
  have k : n*(U gs-H gs) ≤ 62500*(n*(S gs*S gs-8*J)) := by balance L (Int.le_of_lt h.order) t
  omega

theorem near_size (h : Estimate gs n D J d low B W K c gap)
    (near : 1000000000*loss n K c ≤ n*n*n) :
    n*n ≤ 500*J ∧ n ≤ 2*S gs ∧ 4*S gs ≤ 3*n := by
  have hn := Int.le_of_lt h.order
  have hp := Int.mul_pos (Int.mul_pos h.order h.order) h.order
  obtain ⟨_,_,hs,hj,_,_⟩ := upper h
  have close : n ≤ 2*S gs ∧ 4*S gs ≤ 3*n := by
    have bound : (4*(3*S gs-2*n))*(4*(3*S gs-2*n)) ≤ n*n := by
      apply cancel h.order
      have k : n*(4*(3*S gs-2*n)*(4*(3*S gs-2*n))) =
          16*(n*((3*S gs-2*n)*(3*S gs-2*n))) := by polynomial
      rw [k, ← Int.mul_assoc n n n]; omega
    by_cases hl : n ≤ 2*S gs
    · by_cases hr : 4*S gs ≤ 3*n
      · exact ⟨hl,hr⟩
      · have := Int.mul_self_lt_mul_self hn (show n < 4*(3*S gs-2*n) by omega)
        omega
    · have bad : n*n < (4*(3*S gs-2*n))*(4*(3*S gs-2*n)) := by
        rw [show 4*(3*S gs-2*n)*(4*(3*S gs-2*n)) =
          4*(2*n-3*S gs)*(4*(2*n-3*S gs)) by polynomial]
        exact Int.mul_self_lt_mul_self hn (by omega)
      omega
  have lb : n*n*n ≤ 4*(n*(S gs*S gs)) := by
    balance L hn (Int.mul_self_le_mul_self hn close.1)
  have j' : n*(S gs*S gs-8*J) = n*(S gs*S gs)-8*(n*J) := by polynomial
  rw [j'] at hj
  refine ⟨cancel h.order ?_,close⟩
  rw [show n*(500*J) = 500*(n*J) by polynomial, ← Int.mul_assoc]
  omega

structure TwoEnds (gs : Groups) (n K c : Int) (a b : Group) : Prop where
  selected : ends n gs = [a,b]
  left : n < 4*a.s
  right : n < 4*b.s
  sizes : n*((3*a.s-n)*(3*a.s-n)+(3*b.s-n)*(3*b.s-n)) ≤ 80*loss n K c
  rest : n*n*(S gs-a.s-b.s) ≤ 500*loss n K c
  missing : n*((a.s*a.s-a.h)+(b.s*b.s-b.h)) ≤ 250000*loss n K c
  heavyA : n*n ≤ 32*a.h
  heavyB : n*n ≤ 32*b.h

theorem two_groups (h : Estimate gs n D J d low B W K c gap)
    (near : 1000000000*loss n K c ≤ n*n*n) :
    ∃ a b, TwoEnds gs n K c a b := by
  obtain ⟨big,lo,hi⟩ := near_size h near
  obtain ⟨var,outside⟩ := concentration h
  have hn := Int.le_of_lt h.order
  have ss : S (ends n gs) ≤ S gs := monotone_filter Group.s (fun g => Int.le_of_lt g.size) gs
  have hm : ∀ g ∈ ends n gs, n < 4*g.s ∧ 5*g.s < 2*n := by
    intro g hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  have enough : 2*n < 5*S (ends n gs) := by
    have a : 10*(S gs-S (ends n gs)) < n := by
      have t := Int.mul_pos h.order h.order
      have p := Int.mul_pos t h.order
      have e : n*n*(10*(S gs-S (ends n gs))) = 10*(n*n*(S gs-S (ends n gs))) := by polynomial
      by_cases bad : n ≤ 10*(S gs-S (ends n gs))
      · have := L (sq n) bad; omega
      · omega
    omega
  obtain ⟨a,b,ab⟩ := exactly_two _ hm enough (by omega)
  have ha := (hm a (by rw [ab]; simp)).1
  have hb := (hm b (by rw [ab]; simp)).1
  have miss : n*((a.s*a.s-a.h)+(b.s*b.s-b.h)) ≤ 250000*loss n K c := by
    have id : ∀ l, total (fun g => g.s*g.s-g.h) l = U l-H l := by
      intro l; induction l with
      | nil => rfl
      | cons g l ih =>
        rw [total,ih]; change _ = g.s*g.s+U l-(g.h+H l); polynomial
    have t := monotone_filter (n:=n) (fun g => g.s*g.s-g.h) (fun g => diff g.cap) gs
    rw [ab,id gs] at t
    simp only [total,Int.add_zero] at t
    exact Int.le_trans (L hn t) (clipping_loss h big)
  have heavy : ∀ g : Group, n < 4*g.s → n*(g.s*g.s-g.h) ≤ 250000*loss n K c → n*n ≤ 32*g.h := by
    intro g p q
    have k : n*n*n ≤ 16*(n*(g.s*g.s)) := by balance L hn (Int.mul_self_le_mul_self hn (Int.le_of_lt p))
    rw [Int.mul_sub] at q
    apply cancel h.order
    rw [show n*(32*g.h) = 32*(n*g.h) by polynomial, ← Int.mul_assoc]
    have := nn hn g.weight
    omega
  refine ⟨a,b,ab,ha,hb,?_,?_,miss,heavy a ha ?_,heavy b hb ?_⟩
  · have t := monotone_filter (n:=n) (fun g => g.s*((3*g.s-n)*(3*g.s-n)))
      (fun g => nn (Int.le_of_lt g.size) (sq _)) gs
    rw [ab] at t
    simp only [total,Int.add_zero] at t
    apply Int.le_trans _ (show 4*variance n gs ≤ 80*loss n K c by omega)
    unfold variance
    balance add (coef 4 t) (add (R (Int.le_of_lt ha) (sq (3*a.s-n))) (R (Int.le_of_lt hb) (sq (3*b.s-n))))
  · rw [ab,show S [a,b] = a.s+b.s by simp [S,total]] at outside
    rw [Int.sub_sub]; exact outside
  · have := nn hn (diff b.cap); rw [Int.mul_add] at miss; omega
  · have := nn hn (diff a.cap); rw [Int.mul_add] at miss; omega

#print axioms two_groups
end Kemeny
