import Converse

/-! Quantitative estimates with the configuration minimum and the
maximum kept separate. The next module specializes to graph statistics. -/
namespace Kemeny
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def Minimum (A : Config → Prop) (n : Int) (x : Config) :=
  A x ∧ ∀ y, A y → score n x ≤ score n y

-- These are the graph and walk inputs to Sections 5–6. They do not
-- assert a bound on the maximum or the existence of two large groups.
def Inputs (A : Config → Prop) (n D K c : Int) : Prop :=
  0 ≤ K ∧ ∃ gs J d low B W gap,
    Estimate gs n D J d low B W K c gap ∧
    (∀ a b, ends n gs = [a,b] → ∃ x r, A x ∧ BridgeData gs n D d low c gap a b x r) ∧
    (∀ x, A x → Valid n x ∧ (0 < x.q → ∃ u v, LowerData n D W K c u v x))

def Rounded (n z : Int) (x : Config) :=
  x.m = 0 ∧ leftover n x = 0 ∧ 0 ≤ n-12*x.q ∧ n-12*x.q < 12*z ∧
  x.a-x.b ≤ z ∧ x.b-x.a ≤ z

def Window (n M c : Int) :=
  n*n*n ≤ 297*M+600000*(c*n*n) ∧ 297*M ≤ n*n*n+3267*(c*n*n)

-- Divide both sides by n³. Here c is a fixed multiple of one vertex
-- and score n x / (9 n²) equals F.
def Stable (n M K c : Int) (x : Config) :=
  c*n*n+M-K ≤ 8000*(c*n*n+n*score n x) ∧
  c*n*n+n*score n x ≤ 100000000000000000*(c*n*n+M-K)

variable {n z D K c M : Int} {x : Config} {A : Config → Prop}

theorem Inputs.upper_bound (i : Inputs A n D K c) :
    297*K ≤ n*n*n+3267*(c*n*n) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_,_⟩ := i
  balance (upper h).1

theorem Inputs.lower_bound (i : Inputs A n D K c) (ax : A x) :
    n*n*n ≤ 297*K+4617*(n*score n x+c*n*n) := by
  obtain ⟨hk,_,_,_,_,_,_,_,h,_,data⟩ := i
  balance converse h.order h.cost h.mass.positive hk (data x ax).1 (data x ax).2

private theorem square_interval {a b : Int} (h : a ≤ b) (l : 0 ≤ b+a) : a*a ≤ b*b := by
  balance nn (diff h) l

theorem rounded_bound (i : Inputs A n D K c) (ax : A x) (r : Rounded n z x)
    (hz : 0 < z) (zm : z ≤ n) (zc : z ≤ c) (maximal : K ≤ M) :
    n*n*n ≤ 297*M+600000*(c*n*n) := by
  have lb := i.lower_bound ax
  obtain ⟨hm,hl,hlow,hhigh,ha,hb⟩ := r
  have he := hl
  unfold leftover at he
  have hn : 0 ≤ n := by omega
  have t : score n x ≤ 128*(c*n) := by
    unfold score
    rw [hm,hl]
    have p := square_interval (show 3*x.a-n ≤ 8*z by omega) (by omega)
    have q := square_interval (show 3*x.b-n ≤ 8*z by omega) (by omega)
    have b : z*z ≤ c*n := Int.le_trans (R zc (Int.le_of_lt hz)) (L (by omega : 0 ≤ c) zm)
    balance add (add p q) (coef 128 b)
  have e : n*score n x ≤ 128*(c*n*n) := by balance L hn t
  have := nn (nn (show 0 ≤ c by omega) hn) hn
  omega

-- A zero-unit configuration with two singleton ends controls the
-- branch where the shortfall is not small.
def singles (z : Int) : Config := ⟨z,z,0,0⟩

theorem singles_bound (hz : 0 < z) (order : 4*z ≤ n) :
    score n (singles z) ≤ 11*(n*n) := by
  have a := square_interval (show 3*z-n ≤ n by omega) (by omega)
  have b := L (show 0 ≤ n by omega) (show n-z-z ≤ n by omega)
  unfold score leftover singles
  dsimp only
  balance add (add a a) (coef 9 b)

theorem stability (i : Inputs A n D K c) (mx : Minimum A n x)
    (fallback : A (singles z)) (hz : 0 < z) (order : 4*z ≤ n)
    (win : Window n M c) (maximal : K ≤ M) : Stable n M K c x := by
  have lower := i.lower_bound mx.1
  obtain ⟨_,gs,_,_,_,_,_,_,h,route,data⟩ := i
  have hn := Int.le_of_lt h.order
  have hc := nn (nn h.cost hn) hn
  have hp := nn hn (score_nn (data x mx.1).1 hn)
  have opt : n*score n x ≤ 11000000000*(loss n K c+c*n*n) := by
    by_cases near : 1000000000*loss n K c ≤ n*n*n
    · obtain ⟨a,b,e⟩ := two_groups h near
      obtain ⟨y,r,ay,t⟩ := route a b e.selected
      have := L hn (mx.2 y ay)
      have := necessity h near e t
      omega
    · have a := Int.le_trans (mx.2 _ fallback) (singles_bound hz order)
      have b : n*score n x ≤ 11*(n*n*n) := by balance L hn a
      omega
  have eq : loss n K c = 4*(n*n*n-297*K+3267*(c*n*n)) := by unfold loss; polynomial
  unfold Stable
  obtain ⟨_,_⟩ := win
  omega

-- Recover the error in the unit count without treating q as a free variable.
theorem unit_count (h : Valid n x) (hn : 0 ≤ n) :
    (12*x.q-n)*(12*x.q-n) ≤ 6*score n x := by
  obtain ⟨a,_,b⟩ := size_losses h hn
  have ol : leftover n x ≤ n := by
    unfold leftover; have := h.left; have := h.right; have := h.units; omega
  have le : 9*(leftover n x*leftover n x) ≤ score n x := by
    balance add b (coef 9 (L h.fits ol))
  have sqsum := sq (3*(x.a+x.b)-2*n-3*leftover n x)
  unfold leftover at sqsum le
  balance add (coef 2 (add a le)) sqsum

#print axioms rounded_bound
#print axioms stability
#print axioms unit_count
end Kemeny
