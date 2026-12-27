import Graphs

/-! Section 6. Extend separation of representatives to entire groups.
The predicate high may be any predicate disjoint from the chosen unit.
A link uses one or two edges of G. The middle vertex may be low. -/
namespace Kemeny.Graphs
variable {m : Nat} {G : Graph m} {U A B : List (Fin m)}
  {a b x y : Fin m} {e f : Arc m} {high : Fin m → Prop}

inductive Chain (G : Graph m) (high : Fin m → Prop) (a : Fin m) : Fin m → Prop where
  | start : high a → Chain G high a a
  | link {x y} : Chain G high a x → high y →
    (G.adj x y = true ∨ ∃ v, G.adj x v = true ∧ G.adj v y = true) → Chain G high a y

theorem Path.append {g : Adj m} (p : Path g a x) (q : Path g x y) : Path g a y := by
  induction q with
  | start => exact p
  | step _ h ih => exact .step ih h

private theorem boundary_mem (hx : x ∈ U) (hy : y ∉ U) (adj : G.adj x y = true) :
    (x,y) ∈ boundary G U := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨x,listed x, List.mem_map.mpr ⟨y,?_,rfl⟩⟩,?_⟩
  · exact List.mem_filter.mpr ⟨listed y,adj⟩
  · simp [hx,hy]

private theorem single_neighbor (bd : boundary G U = [e,f]) (ports : e.1 ≠ f.1)
    {v : Fin m} (hv : v ∈ U) (hx : x ∉ U) (hy : y ∉ U)
    (vx : G.adj v x = true) (vy : G.adj v y = true) : x = y := by
  have p := boundary_mem hv hx vx
  have q := boundary_mem hv hy vy
  rw [bd] at p q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at p q
  rcases p with rfl|rfl <;> rcases q with h|h
  · exact (congrArg Prod.snd h).symm
  · have bad : v = f.1 := congrArg Prod.fst h
    exact False.elim (ports bad)
  · exact False.elim (ports (congrArg Prod.fst h).symm)
  · exact (congrArg Prod.snd h).symm

private theorem outside_edge {g : Arc m} (hg : g.1 ∈ U) (hx : x ∉ U)
    (hy : y ∉ U) (adj : G.adj x y = true) : without G g x y = true := by
  have a : (x,y) ≠ g := by intro h; rw [← h] at hg; exact hx hg
  have b : (y,x) ≠ g := by intro h; rw [← h] at hg; exact hy hg
  simp [without,adj,a,b]

private theorem survives (bd : boundary G U = [e,f]) (ports : e.1 ≠ f.1)
    (low : ∀ v, high v → v ∉ U) {g : Arc m} (hg : g.1 ∈ U) (h : Chain G high a x) :
    high x ∧ Path (without G g) a x ∧ Path (without G g) x a := by
  induction h with
  | start hi => exact ⟨hi,.start,.start⟩
  | @link x y _ hy edge ih =>
    obtain ⟨hx,ax,xa⟩ := ih
    refine ⟨hy,?_⟩
    have dx := low x hx
    have dy := low y hy
    rcases edge with xy|⟨v,xv,vy⟩
    · have yx := (G.symmetric y x).trans xy
      exact ⟨.step ax (outside_edge hg dx dy xy),
        Path.append (.step .start (outside_edge hg dy dx yx)) xa⟩
    · have vx := (G.symmetric v x).trans xv
      by_cases hv : v ∈ U
      · have eq := single_neighbor bd ports hv dx dy vx vy
        rw [← eq]; exact ⟨ax,xa⟩
      · have yv := (G.symmetric y v).trans vy
        exact ⟨.step (.step ax (outside_edge hg dx hv xv)) (outside_edge hg hv dy vy),
          Path.append (.step (.step .start (outside_edge hg dy hv yv)) (outside_edge hg hv dx vx)) xa⟩

theorem whole_sets (unit : UnitBetween G [a] [b] U) (low : ∀ v, high v → v ∉ U)
    (left : ∀ x ∈ A, Chain G high a x) (right : ∀ y ∈ B, Chain G high b y) :
    UnitBetween G A B U := by
  obtain ⟨size,clique,e,f,bd,ports,s,t⟩ := unit
  have lift : ∀ g ∈ boundary G U, separates G [a] [b] g → separates G A B g := by
    intro g h sep
    have hv : g.1 ∈ U := by
      have p := (List.mem_filter.mp h).2
      simp at p
      exact p.1
    refine ⟨sep.1,?_⟩
    intro x hx y hy xy
    have ax := (survives bd ports low hv (left x hx)).2.1
    have yb := (survives bd ports low hv (right y hy)).2.2
    exact sep.2 a (by simp) b (by simp) ((ax.append xy).append yb)
  exact ⟨size,clique,e,f,bd,ports,lift e (by simp [bd]) s,lift f (by simp [bd]) t⟩

#print axioms whole_sets
end Kemeny.Graphs
