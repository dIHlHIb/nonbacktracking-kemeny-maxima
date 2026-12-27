import Stability

/-! Graph statements. One vertex has length z. Choose a common multiple
of the denominators for the finite problems at a given order. Hitting
times and K are multiplied by z³, degree sums by z². The statements
are conditional on the listed inputs, including availability of the
maxima at this precision. -/
namespace Kemeny
namespace Graphs

abbrev Arc (m : Nat) := Fin m × Fin m
abbrev Adj (m : Nat) := Fin m → Fin m → Bool
variable {m : Nat}

inductive Path (f : Adj m) (s : Fin m) : Fin m → Prop where
  | start : Path f s s
  | step {u v} : Path f s u → f u v = true → Path f s v

def neighbors (f : Adj m) (v : Fin m) := (List.finRange m).filter (f v)

structure Graph (m : Nat) where
  adj : Adj m
  order : 4 ≤ m
  simple : ∀ i, adj i i = false
  symmetric : ∀ i j, adj i j = adj j i
  connected : ∀ i j, Path adj i j
  degree : ∀ i, 2 ≤ (neighbors adj i).length
  notCycle : ∃ i, 3 ≤ (neighbors adj i).length

def arcs (G : Graph m) : List (Arc m) :=
  (List.finRange m).flatMap fun u => (neighbors G.adj u).map fun v => (u,v)

def volume (G : Graph m) (z : Int) : Int := z*z*(arcs G).length

inductive Kind where
  | edge
  | vertex
  deriving DecidableEq

def successors (G : Graph m) (i : Arc m) :=
  (arcs G).filter fun j => i.2 == j.1 && j.2 != i.1

def hit (kind : Kind) (i t : Arc m) := match kind with
  | .edge => i == t
  | .vertex => i.2 == t.2

-- Use (previous,current) for an arc. A uniform arc gives head law d/D
-- and a uniform previous neighbor. Averaging over this neighbor makes
-- the first step uniform. The target head has the same d/D law.
def FirstHits (G : Graph m) (kind : Kind) (z : Int) (f : Arc m → Arc m → Int) :=
  ∀ t ∈ arcs G, ∀ i ∈ arcs G, 0 ≤ f t i ∧
    if hit kind i t then f t i = 0 else
      (↑(successors G i).length : Int)*(f t i-z*z*z) =
        ((successors G i).map (f t)).sum

def Mean (G : Graph m) (kind : Kind) (z K : Int) :=
  ∃ f, FirstHits G kind z f ∧
    K * (arcs G).length * (arcs G).length =
      ((arcs G).map fun t => ((arcs G).map (f t)).sum).sum

def without (G : Graph m) (e : Arc m) : Adj m := fun u v =>
  G.adj u v && (u,v) != e && (v,u) != e

def boundary (G : Graph m) (U : List (Fin m)) :=
  (arcs G).filter fun e => U.contains e.1 && !(U.contains e.2)

def separates (G : Graph m) (A B : List (Fin m)) (e : Arc m) :=
  (¬ Path (without G e) e.1 e.2) ∧
  ∀ a ∈ A, ∀ b ∈ B, ¬ Path (without G e) a b

def UnitBetween (G : Graph m) (A B U : List (Fin m)) :=
  U.length = 4 ∧ (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.adj u v = true) ∧
  ∃ e f, boundary G U = [e,f] ∧ e.1 ≠ f.1 ∧ separates G A B e ∧ separates G A B f

def holes (G : Graph m) (A : List (Fin m)) :=
  (A.flatMap fun u => A.filter fun v => u < v && !(G.adj u v)).length

def represents (G : Graph m) (z : Int) (x : Config) :=
  ∃ (A B : List (Fin m)) (us : List (List (Fin m))),
    A ≠ [] ∧ B ≠ [] ∧ (A ++ B ++ us.flatten).Nodup ∧
    (∀ u ∈ us, UnitBetween G A B u) ∧
    x = ⟨z*A.length, z*B.length, z*us.length, z*z*(holes G A + holes G B : Nat)⟩

theorem fallback (G : Graph m) (z : Int) : represents G z (singles z) := by
  have := G.order
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ab : a ≠ b := by intro e; have := congrArg Fin.val e; contradiction
  refine ⟨[a],[b],[],by simp,by simp,by simp [ab],by simp,?_⟩
  simp [holes,singles]

-- The hypotheses use the actual configuration predicate, including
-- separation of both entire end sets, and actual graph degree count.
def Prepared (m : Nat) (kind : Kind) (z c : Int) :=
  ∀ G : Graph m, ∀ K, Mean G kind z K →
    Inputs (represents G z) (z*m) (volume G z) K c

def Construction (m : Nat) (kind : Kind) (z : Int) :=
  ∃ G : Graph m, ∃ K x, Mean G kind z K ∧ represents G z x ∧ Rounded (z*m) z x

def Maximum (m : Nat) (kind : Kind) (z M : Int) :=
  (∃ G : Graph m, Mean G kind z M) ∧
  ∀ G : Graph m, ∀ K, Mean G kind z K → K ≤ M

variable {kind : Kind} {z c M K : Int} {G : Graph m} {x : Config}

theorem four (G : Graph m) (hz : 0 < z) : 4*z ≤ z*m := by
  have hm : (4:Int) ≤ m := by have := G.order; omega
  rw [Int.mul_comm 4]
  exact L (Int.le_of_lt hz) hm

theorem quadratic (hz : 0 < z) (zc : z ≤ c)
    (p : Prepared m kind z c) (build : Construction m kind z) (mx : Maximum m kind z M) :
    Window (z*m) M c := by
  obtain ⟨G,K,x,h,a,r⟩ := build
  obtain ⟨T,t⟩ := mx.1
  have := four G hz
  exact ⟨rounded_bound (p G K h) a r hz (by omega) zc (mx.2 G K h), (p T M t).upper_bound⟩

theorem listed (i : Fin m) : i ∈ List.finRange m := by
  have h : i.val < (List.finRange m).length := by simp
  have eq : (List.finRange m)[i.val] = i := by simp
  exact eq ▸ List.getElem_mem h

private theorem count (l r : List (Fin m)) (nd : l.Nodup) (sub : ∀ v ∈ l, v ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    have ar := sub a (by simp)
    have p := ih (r.erase a) nd fun u hu =>
      (List.mem_erase_of_ne (show u ≠ a by intro e; subst u; contradiction)).mpr
        (sub u (by simp [hu]))
    rw [List.length_erase_of_mem ar] at p
    cases r with
    | nil => contradiction
    | cons _ _ => simp_all only [List.length_cons,Nat.add_sub_cancel,Nat.add_le_add_iff_right]

theorem valid (hz : 0 < z) (r : represents G z x) : Valid (z*m) x := by
  obtain ⟨A,B,us,ha,hb,nd,units,rfl⟩ := r
  have size : us.flatten.length = 4*us.length := by
    clear nd
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.flatten_cons,List.length_append,(units u (by simp)).1,
        ih (fun v hv => units v (by simp [hv])),List.length_cons]
      omega
  have cap := count _ (List.finRange m) nd (fun v _ => listed v)
  rw [List.length_append,List.length_append,size,List.length_finRange] at cap
  have ap : (0:Int) < A.length := by cases A <;> simp_all
  have bp : (0:Int) < B.length := by cases B <;> simp_all
  refine ⟨Int.mul_pos hz ap,Int.mul_pos hz bp,nn (Int.le_of_lt hz) (Int.ofNat_nonneg _),
    nn (sq z) (Int.ofNat_nonneg _),?_⟩
  have ci : (A.length : Int)+B.length+4*us.length ≤ m := by omega
  change 0 ≤ z*m-z*A.length-z*B.length-4*(z*us.length)
  balance L (Int.le_of_lt hz) ci

theorem minimum_exists (G : Graph m) (hz : 0 < z) :
    ∃ x, Minimum (represents G z) (z*m) x := by
  have hn := nn (Int.le_of_lt hz) (Int.ofNat_nonneg m)
  have aux : ∀ k : Nat, ∀ y, represents G z y → score (z*m) y ≤ k →
      ∃ x, Minimum (represents G z) (z*m) x := by
    intro k
    induction k with
    | zero =>
      intro y hy sy
      refine ⟨y,hy,fun u hu => ?_⟩
      have := score_nn (valid hz hu) hn; omega
    | succ k ih =>
      intro y hy sy
      by_cases opt : ∀ u, represents G z u → score (z*m) y ≤ score (z*m) u
      · exact ⟨y,hy,opt⟩
      · have better : ∃ u, represents G z u ∧ score (z*m) u < score (z*m) y := by
          apply Classical.byContradiction
          intro no; apply opt; intro u hu
          by_cases a : score (z*m) y ≤ score (z*m) u
          · exact a
          · exact False.elim (no ⟨u,hu,by omega⟩)
        obtain ⟨u,hu,su⟩ := better
        exact ih u hu (by omega)
  exact aux (score (z*m) (singles z)).toNat _ (fallback G z) (by omega)

/-- Conditional Theorem 2. The minimum exists and the comparison
holds for every minimizing configuration. -/
theorem two_sided (hz : 0 < z) (zc : z ≤ c)
    (p : Prepared m kind z c) (build : Construction m kind z) (mx : Maximum m kind z M)
    (h : Mean G kind z K) :
    (∃ x, Minimum (represents G z) (z*m) x) ∧
    ∀ x, Minimum (represents G z) (z*m) x → Stable (z*m) M K c x := by
  exact ⟨minimum_exists G hz, fun _ opt =>
    stability (p G K h) opt (fallback G z) hz (four G hz)
      (quadratic hz zc p build mx) (mx.2 G K h)⟩

#print axioms quadratic
#print axioms minimum_exists
#print axioms two_sided
end Graphs
end Kemeny
