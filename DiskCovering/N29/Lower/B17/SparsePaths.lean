module

public import DiskCovering.N29.Lower.B17.Unit22Geometry

@[expose] public section

/-! A word in a source rectangle gets its actual graph before any path is
tested. Each successful bounded walk therefore prices the same physical
configuration, including all box-dependent ordinary and seam witnesses. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def neighbors (es : List (Nat × Nat)) (a : Nat) : List Nat :=
  es.flatMap fun e =>
    (if a = e.1 then [e.2] else []) ++ (if a = e.2 then [e.1] else [])

private theorem neighbors_sound {p : Nat → Point} {r : ℝ} {es : List (Nat × Nat)}
    (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ r)
    {a b : Nat} (hb : b ∈ neighbors es a) : length (vsub (p a) (p b)) ≤ r := by
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hb
  have hr := edges e he
  rcases List.mem_append.mp hm with left | right
  · split at left
    next eqn => simpa only [eqn,List.mem_singleton.mp left] using hr
    next => contradiction
  · split at right
    next eqn =>
      rw [eqn,List.mem_singleton.mp right,length_vsub_swap]
      exact hr
    next => contradiction

abbrev Adjacency := Vector (List Nat) 85

def adjacency (es : List (Nat × Nat)) : Adjacency :=
  Vector.ofFn (fun i : Fin 85 => neighbors es i.val)

def adjacencyArray : List (Nat × Nat) → Array (List Nat)
  | [] => Array.replicate 85 []
  | (u, v) :: es => ((adjacencyArray es).modify v (u :: ·)).modify u (v :: ·)

theorem adjacencyArray_size (es : List (Nat × Nat)) : (adjacencyArray es).size = 85 := by
  induction es with
  | nil => simp [adjacencyArray]
  | cons e es ih => cases e; simpa only [adjacencyArray, Array.size_modify] using ih

private theorem adjacencyArray_get (es : List (Nat × Nat)) (i : Nat) (hi : i < 85) :
    (adjacencyArray es)[i]'(by simpa only [adjacencyArray_size] using hi) = neighbors es i := by
  induction es with
  | nil => simp [adjacencyArray, neighbors]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    simp only [adjacencyArray, Array.getElem_modify]
    unfold neighbors at ih ⊢
    rw [ih, List.flatMap_cons]
    by_cases a : i = u
    · subst u
      by_cases b : i = v
      · subst v; simp
      · simp [b, Ne.symm b]
    · by_cases b : i = v
      · subst v; simp [a, Ne.symm a]
      · simp [a, b, Ne.symm a, Ne.symm b]

def adjacencyExecutable (es : List (Nat × Nat)) : Adjacency :=
  ⟨adjacencyArray es, adjacencyArray_size es⟩

@[csimp] theorem adjacency_eq_executable : adjacency = adjacencyExecutable := by
  funext es
  apply Vector.ext
  intro i hi
  simpa only [adjacency, Vector.getElem_ofFn, adjacencyExecutable, Vector.getElem_mk] using
    (adjacencyArray_get es i hi).symm

def rowAt (g : Adjacency) (v : Nat) : List Nat :=
  if h : v < 85 then g[v] else []

/-- This is a bounded graph walk with optional early termination. A positive
answer at depth k means at most k actual edges, including a possible length zero. -/
def walk (adj : Adjacency) (b : Nat) : Nat → Nat → Bool
  | 0,a => decide (a=b)
  | k+1,a => decide (a=b) || (rowAt adj a).any (walk adj b k)

theorem walk_sound {adj : Adjacency} {p : Nat → Point} {r : ℝ}
    (hr : 0 ≤ r) (edges : ∀ a b, b ∈ rowAt adj a → length (vsub (p a) (p b)) ≤ r)
    {a b k : Nat} (h : walk adj b k a = true) : length (vsub (p a) (p b)) ≤ (k : ℝ)*r := by
  induction k generalizing a with
  | zero =>
    have h' : a=b := of_decide_eq_true h
    subst a
    simp [length,vsub,sqNorm]
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with same | step
    · have he : a=b := of_decide_eq_true same
      subst a
      simp [length,vsub,sqNorm]; positivity
    · obtain ⟨v,hv,hrest⟩ := List.any_eq_true.mp step
      have e := edges a v hv
      have t := ih hrest
      have ht := length_vsub_triangle (p a) (p v) (p b)
      push_cast
      linarith

theorem adjacency_sound {p : Nat → Point} {r : ℝ} {es : List (Nat × Nat)}
    (bound : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ r)
    (a b : Nat) (hb : b ∈ rowAt (adjacency es) a) : length (vsub (p a) (p b)) ≤ r := by
  by_cases ha : a < 85
  · have lookup : rowAt (adjacency es) a = neighbors es a := by
      simp only [rowAt, dite_eq_left ha, adjacency, Vector.getElem_ofFn]
    rw [lookup] at hb
    exact neighbors_sound (a := a) (b := b) bound hb
  · simp only [rowAt, dite_eq_right ha, List.not_mem_nil] at hb

def wordWithPrices (prices : List Price) (w : List Int) : Bool :=
  let adj := adjacency (rods faces w)
  validFaces w && checkSurface w &&
  prices.all fun e => walk adj e.stop e.cost e.start

def wordCheck (row : SparseRow) (w : List Int) : Bool :=
  wordWithPrices (sparsePrices row) w

/-- The rectangle is tested against every original directed word, including
words claimed by more than one row. The prices are constant on one row. -/
def rectangleCheck (row : SparseRow) : Bool :=
  let prices := sparsePrices row
  words.all fun w => !containsWord row w || wordWithPrices prices w

theorem word_of_rectangle {row : SparseRow} {w : List Int} (h : rectangleCheck row = true)
    (hw : w ∈ words) (hit : containsWord row w = true) : wordCheck row w = true := by
  have x := List.all_eq_true.mp h w hw
  simpa only [hit,Bool.not_true,Bool.false_or,wordCheck] using x

theorem energy_of_word {row : SparseRow} {w : List Int} {p : Nat → Point} {r : ℝ}
    (hit : wordCheck row w = true) (hr : 0 ≤ r)
    (actual : ∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r) :
    energy p (sparsePrices row) ≤ (pathCharge (sparsePrices row) : ℝ)*r^2 := by
  apply priced_energy_bound hr
  intro e he
  have each := (Bool.and_eq_true_iff.mp hit).2
  exact walk_sound hr (adjacency_sound actual) (List.all_eq_true.mp each e he)

end DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths
