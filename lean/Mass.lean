import Algebra

/-!
Sections 5 and 6. Sizes and weights may be expressed in a common unit
of length, with areas for weights. J is specified by 2 D J = 2 sum_{i<j} hᵢ hⱼ.
Using sizes directly avoids adjoining square roots of the clipped weights.
-/
namespace Kemeny
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Group where
  s : Int
  h : Int
  size : 0 < s
  weight : 0 ≤ h
  cap : h ≤ s*s

abbrev Groups := List Group
def total (f : Group → Int) : Groups → Int
  | [] => 0
  | g::gs => f g + total f gs

def S := total Group.s
def H := total Group.h
def U := total fun g => g.s*g.s
def V := total fun g => g.s*g.s*g.s
def X := total fun g => g.s*g.s*g.s*g.s
def Y := total fun g => g.h*g.h
def pairs (gs : Groups) : Int := H gs * H gs - Y gs
def spread (gs : Groups) := total (fun g => g.s * (2*g.s-S gs) * (2*g.s-S gs)) gs

variable {gs : Groups} {D J : Int}

theorem total_nn {f : Group → Int} (p : ∀ g ∈ gs, 0 ≤ f g) : 0 ≤ total f gs := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih =>
    exact Int.add_nonneg (p g (by simp)) (ih fun x hx => p x (by simp [hx]))

theorem member_le {f : Group → Int} (p : ∀ g, 0 ≤ f g) {g : Group} (hg : g ∈ gs) :
    f g ≤ total f gs := by
  induction gs with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    rcases List.mem_cons.mp hg with rfl|h
    · exact Int.le_add_of_nonneg_right (total_nn fun z _ => p z)
    · exact Int.le_trans (ih h) (Int.le_add_of_nonneg_left (p y))

theorem size_nn (gs : Groups) : 0 ≤ S gs := total_nn fun g _ => Int.le_of_lt g.size
theorem weight_nn (gs : Groups) : 0 ≤ H gs := total_nn fun g _ => g.weight
theorem area_nn (gs : Groups) : 0 ≤ U gs := total_nn fun g _ => sq g.s
theorem cap_sum (gs : Groups) : H gs ≤ U gs := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih => exact add g.cap ih

theorem area_le (gs : Groups) : U gs ≤ S gs * S gs := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih =>
    change g.s*g.s+U gs ≤ (g.s+S gs)*(g.s+S gs)
    have t := nn (Int.le_of_lt g.size) (size_nn gs)
    balance add ih (add t t)

-- The covariance identity has cross terms x y (x+y) (x-y)².
private theorem row (x : Int) (hx : 0 ≤ x) (gs : Groups) :
    0 ≤ x*X gs + S gs*x*x*x*x - x*x*V gs - U gs*x*x*x := by
  induction gs with
  | nil => simp [S,U,V,X,total]
  | cons g gs ih =>
    change 0 ≤ x*(g.s*g.s*g.s*g.s+X gs) + (g.s+S gs)*x*x*x*x -
      x*x*(g.s*g.s*g.s+V gs) - (g.s*g.s+U gs)*x*x*x
    have hy := Int.le_of_lt g.size
    balance add ih (nn (nn (nn hx hy) (Int.add_nonneg hx hy)) (sq (x-g.s)))

theorem covariance (gs : Groups) : U gs * V gs ≤ S gs * X gs := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih =>
    change (g.s*g.s+U gs)*(g.s*g.s*g.s+V gs) ≤
      (g.s+S gs)*(g.s*g.s*g.s*g.s+X gs)
    balance add ih (row g.s (Int.le_of_lt g.size) gs)

private theorem spread_eq (t : Int) (gs : Groups) :
    total (fun g => g.s*(2*g.s-t)*(2*g.s-t)) gs =
      4*V gs - 4*t*U gs + t*t*S gs := by
  induction gs with
  | nil => simp [S,U,V,total]
  | cons g gs ih =>
    rw [total, ih]
    change _ = 4*(g.s*g.s*g.s+V gs) - 4*t*(g.s*g.s+U gs) + t*t*(g.s+S gs)
    polynomial

theorem full_loss (gs : Groups) :
    U gs * spread gs ≤ S gs * (U gs*(S gs*S gs) - 4*(U gs*U gs - X gs)) := by
  unfold spread
  rw [spread_eq]
  balance L (by decide : (0 : Int) ≤ 4) (covariance gs)

structure Mass (gs : Groups) (D J : Int) : Prop where
  positive : 0 < D
  enough : H gs ≤ D
  nonneg : 0 ≤ J
  ratio : pairs gs = 2*D*J

-- Even after omitting one group, at least J weight remains. Retain
-- the square of this remainder when comparing the two pair sums.
private theorem remainder (m : Mass gs D J) {g : Group} (hg : g ∈ gs) :
    2*D*J + J*J ≤ D*((U gs-g.s*g.s)+(H gs-g.h)) := by
  have ha : g.h ≤ H gs := member_le Group.weight hg
  have hb : g.h*g.h ≤ Y gs := member_le (f := fun t => t.h*t.h) (fun t => sq t.h) hg
  have hc : H gs-g.h ≤ U gs-g.s*g.s := by
    have h : g.s*g.s-g.h ≤ total (fun t => t.s*t.s-t.h) gs :=
      member_le (f := fun t => t.s*t.s-t.h) (fun t => diff t.cap) hg
    have eq : ∀ l, total (fun t => t.s*t.s-t.h) l = U l-H l := by
      intro l
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rw [total, ih]
        change _ = t.s*t.s+U ts-(t.h+H ts)
        polynomial
    rw [eq] at h
    omega
  have e := m.ratio
  unfold pairs at e
  have h : 2*D*J+(H gs-g.h)*(H gs-g.h) ≤ 2*D*(H gs-g.h) := by
    rw [← e]
    balance add hb (L (by decide : (0:Int) ≤ 2) (R m.enough (diff ha)))
  have hj : J ≤ H gs-g.h := by
    apply cancel (Int.mul_pos (by decide : (0:Int)<2) m.positive)
    have := sq (H gs-g.h)
    omega
  have hsq := Int.mul_self_le_mul_self m.nonneg hj
  have h' : 2*D*(H gs-g.h) ≤ D*((U gs-g.s*g.s)+(H gs-g.h)) := by
    balance L (Int.le_of_lt m.positive) hc
  omega

private theorem clipping (m : Mass gs D J) :
    2*D*J*U gs + J*J*(U gs-H gs) ≤ D*(U gs*U gs-X gs) := by
  have aux : ∀ l : Groups, (∀ g ∈ l, g ∈ gs) →
      (2*D*J+J*J)*(U l-H l) ≤
        D*((U gs+H gs)*(U l-H l) - (X l-Y l)) := by
    intro l
    induction l with
    | nil => simp [U,H,X,Y,total]
    | cons g l ih =>
      intro sub
      have hp := R (remainder m (sub g (by simp))) (diff g.cap)
      have hq := ih fun t ht => sub t (by simp [ht])
      change (2*D*J+J*J)*(g.s*g.s+U l-(g.h+H l)) ≤
        D*((U gs+H gs)*(g.s*g.s+U l-(g.h+H l)) -
          (g.s*g.s*g.s*g.s+X l-(g.h*g.h+Y l)))
      balance add hp hq
  have he := m.ratio
  unfold pairs at he
  have main := aux gs (fun _ h => h)
  have p : 2*D*J*H gs ≤ D*(H gs*H gs-Y gs) := by
    rw [he]
    balance R m.enough (nn (nn (by decide : (0:Int) ≤ 2) (Int.le_of_lt m.positive)) m.nonneg)
  balance add main p

theorem spread_nn (gs : Groups) : 0 ≤ spread gs := by
  apply total_nn
  intro g _
  balance nn (Int.le_of_lt g.size) (sq (2*g.s-S gs))

/-- Quantitative form of (5). The last term also detects clipping. -/
theorem mass_loss (m : Mass gs D J) :
    D*U gs*spread gs + 4*S gs*J*J*(U gs-H gs) ≤
        D*U gs*S gs*(S gs*S gs-8*J) := by
  have a := L (Int.le_of_lt m.positive) (full_loss gs)
  have b := L (nn (by decide : (0:Int) ≤ 4) (size_nn gs)) (clipping m)
  balance add a b

theorem mass_bound (m : Mass gs D J) :
    8*J ≤ S gs*S gs ∧ spread gs ≤ S gs*(S gs*S gs-8*J) ∧
    4*J*J*(U gs-H gs) ≤ D*U gs*(S gs*S gs-8*J) := by
  cases gs with
  | nil =>
    have h := m.ratio
    have e : 2*D*J = 0 := h.symm
    have j := (Int.mul_eq_zero.mp e).resolve_left
      (Int.ne_of_gt (Int.mul_pos (by decide : (0:Int)<2) m.positive))
    simp [j,S,H,U,spread,total]
  | cons g l =>
    have ps : 0 < S (g::l) := Int.add_pos_of_pos_of_nonneg g.size (size_nn l)
    have pu : 0 < U (g::l) :=
      Int.add_pos_of_pos_of_nonneg (Int.mul_pos g.size g.size) (area_nn l)
    have pd := Int.mul_pos m.positive pu
    have h := mass_loss m
    have t := nn (Int.le_of_lt pd) (spread_nn (g::l))
    have r := nn (nn (nn (nn (by decide : (0:Int) ≤ 4)
      (Int.le_of_lt ps)) m.nonneg) m.nonneg) (diff (cap_sum (g::l)))
    have k : spread (g::l) ≤ S (g::l)*(S (g::l)*S (g::l)-8*J) := by
      apply cancel pd
      balance add h r
    refine ⟨?_,k,?_⟩
    · have := Int.nonneg_of_mul_nonneg_right (Int.le_trans (spread_nn _) k) ps
      omega
    · apply cancel ps
      balance add h t

#print axioms mass_bound
end Kemeny
