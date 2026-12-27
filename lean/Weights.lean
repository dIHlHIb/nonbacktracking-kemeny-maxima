import Upper

/-! The summation in (4). List order chooses one occurrence of each
unordered pair. The original denominator is retained. A common grid
can include all the reduced weights, even when they are fractional. -/
namespace Kemeny.Weights
set_option maxHeartbeats 2500000

structure Entry where
  raw : Int
  kept : Int
  positive : 0 ≤ kept
  reduce : kept ≤ raw

def mass (f : Entry → Int) : List Entry → Int
  | [] => 0
  | a::l => f a + mass f l

-- The two indices count positions from the end of the list. Equal
-- degrees may therefore have different pair resistances.
def row (f : Entry → Int) (a : Entry) (r : Nat → Int) : List Entry → Int
  | [] => 0
  | b::l => f a*f b*r l.length + row f a r l

def weighted (f : Entry → Int) (r : Nat → Nat → Int) : List Entry → Int
  | [] => 0
  | a::l => row f a (r l.length) l + weighted f r l

abbrev full := mass Entry.raw
abbrev retained := mass Entry.kept

private theorem row_loss (a : Entry) (r : Nat → Int) (d : Int)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ d) (l : List Entry) :
    0 ≤ row Entry.raw a r l - row Entry.kept a r l ∧
    row Entry.raw a r l - row Entry.kept a r l ≤
    d*((a.raw-a.kept)*full l+a.raw*(full l-retained l)) := by
  induction l with
  | nil => simp [row,full,retained,mass]
  | cons b l ih =>
    have loss : 0 ≤ a.raw*b.raw-a.kept*b.kept := by
      balance add (R a.reduce (Int.le_trans b.positive b.reduce)) (L a.positive b.reduce)
    have hh := hr l.length
    have hp := Int.le_trans hh.1 hh.2
    unfold full retained at *
    simp only [row,mass]
    constructor
    · balance add ih.1 (nn loss hh.1)
    · balance add ih.2 (add (L loss hh.2) (nn hp (nn (diff a.reduce) (diff b.reduce))))

theorem pair_loss (r : Nat → Nat → Int) (d : Int)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ d) (l : List Entry) :
    0 ≤ weighted Entry.raw r l - weighted Entry.kept r l ∧
    weighted Entry.raw r l - weighted Entry.kept r l ≤ d*full l*(full l-retained l) := by
  induction l with
  | nil => simp [weighted,full,retained,mass]
  | cons a l ih =>
    have h := row_loss a (r l.length) d (hr l.length) l
    have hd := Int.le_trans (hr 0 0).1 (hr 0 0).2
    have t := nn hd (nn (Int.le_trans a.positive a.reduce) (diff a.reduce))
    unfold full retained at *
    simp only [weighted,mass]
    constructor
    · balance add ih.1 h.1
    · balance add (add ih.2 h.2) t

-- Each high group spends at most its external incidences on clipping.
structure Part where
  vertices : Int
  degree : Int
  external : Int
  out_nn : 0 ≤ external
  simple : degree ≤ vertices*vertices+external

def clipped (g : Part) := min g.degree (g.vertices*g.vertices)

theorem discard (l : List Part) (low D kept : Int)
    (hd : D = (l.map Part.degree).sum+low) (hk : kept = (l.map clipped).sum)
    (out : (l.map Part.external).sum ≤ low) : D-kept ≤ 2*low := by
  have bound : (l.map Part.degree).sum ≤ (l.map clipped).sum + (l.map Part.external).sum := by
    clear hd hk out
    induction l with
    | nil => simp
    | cons g l ih =>
      have s : g.degree ≤ clipped g + g.external := by
        unfold clipped
        have := g.out_nn
        have := g.simple
        rw [Int.min_def]; split <;> omega
      simp only [List.map_cons,List.sum_cons]
      omega
  omega

-- inside is the numerator from within-group pairs after reduction.
theorem omitted_weight (r : Nat → Nat → Int) (l : List Entry)
    (D d W W' inside low c n : Int) (hd : 0 < D)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ d)
    (degree : full l = D) (loss : D-retained l ≤ 2*low)
    (raw : weighted Entry.raw r l = D*W)
    (kept : weighted Entry.kept r l = D*W'+inside)
    (within : 0 ≤ inside ∧ inside ≤ D*c*n*n) :
    0 ≤ W-W' ∧ W-W' ≤ 2*low*d+c*n*n := by
  obtain ⟨a,b⟩ := pair_loss r d hr l
  rw [raw,kept] at a
  rw [raw,kept,degree] at b
  have pos := Int.le_trans (hr 0 0).1 (hr 0 0).2
  constructor
  · apply cancel hd
    balance add a within.1
  · apply cancel hd
    balance add (add b (L (nn pos (Int.le_of_lt hd)) loss)) within.2

#print axioms pair_loss
#print axioms discard
#print axioms omitted_weight
end Kemeny.Weights
