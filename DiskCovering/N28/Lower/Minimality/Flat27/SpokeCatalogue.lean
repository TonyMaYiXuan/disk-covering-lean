module

public import DiskCovering.N28.Lower.Minimality.Flat27.SpokePairs
public import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.List.Sublists
meta import DiskCovering.N28.Lower.Minimality.Flat27.SpokePairs
meta import DiskCovering.Exact.Root.BoundedCompositions

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs

open scoped BigOperators

/-- First prune the two independent necessary tests. Only 52 anchored
ordered spoke pairs and 1053 nine-slot advances reach the joint test.
Exactly 620 satisfy the local degree lower bounds. -/
private def masks : List Mask := ((List.finRange 9).sublists.map List.toFinset).filter fun s =>
  decide (0∈s ∧ 4≤s.card ∧ s.card≤6)

private def shapes : List Pair := (masks.product masks).filter fun p => decide (Shape p)

private def wordList : (n : ℕ) → ℕ → List (Fin n → ℕ)
  | 0, total => if total=0 then [Fin.elim0] else []
  | n+1, total => (List.range (min 3 total+1)).flatMap fun digit =>
      (wordList n (total-digit)).map (Fin.cons digit)

private theorem mem_wordList (n total : ℕ) (w : Fin n → ℕ) :
    w∈wordList n total ↔ w∈Exact.Root.BoundedCompositions.words 3 n total := by
  induction n generalizing total with
  | zero => by_cases h : total=0 <;> simp [wordList,Exact.Root.BoundedCompositions.words,h]
  | succ n ih => simp only [wordList,Exact.Root.BoundedCompositions.words,List.mem_flatMap,
      List.mem_range,List.mem_map,ih,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]

private theorem wordList_complete (n total : ℕ) (w : Fin n → ℕ)
    (bounded : ∀ i,w i≤3) (sum : (∑ i,w i)=total) : w∈wordList n total :=
  (mem_wordList n total w).mpr ((Exact.Root.BoundedCompositions.mem_words 3 n total w).mpr ⟨bounded,sum⟩)

attribute [irreducible] wordList

private def readDigits (digits : Fin 9 → ℕ) : Gaps := fun i => Fin.ofNat 4 (digits i)

private def legalDigits (choices : List (Fin 9 → ℕ)) : List Gaps :=
  (choices.map readDigits).filter fun g => decide (GapsOK g)

private def gaps : List Gaps := legalDigits (wordList 9 16)

private def degreeTable (P : Pair) : Vector Nat 9 := Vector.ofFn fun i =>
  (close P i).card + spoke P i + 1

@[noinline] private def edgeCheck (P : Pair) (fs : List (Finset (Fin 27))) : Bool :=
  decide (∃ b : Bool,∀ i j : Inner,raw P b i j →
    ∃ f∈fs,innerNumber i∈f ∧ innerNumber j∈f)

@[noinline] private def rowCheck (P : Pair) (counts : Vector Nat 9) (G : Gaps) : Bool :=
  if ∀ i : Fin 9,5+(if 0<(G i).val then 1 else 0)≤counts.get i+(G i).val then
    let w := word P G
    decide (Readable w G) && edgeCheck P (faces w)
  else true

private theorem rowCheck_sound {P : Pair} {G : Gaps}
    (localBound : Local P G) (h : rowCheck P (degreeTable P) G = true) : Recovered P G := by
  have fits : ∀ i : Fin 9,5+(if 0<(G i).val then 1 else 0)≤(degreeTable P).get i+(G i).val := by
    intro i
    rw [degreeTable,Exact.Certificate.FiniteTable.vector_get_ofFn]
    exact localBound i
  have row : (decide (Readable (word P G) G) && edgeCheck P (faces (word P G))) = true := by
    simpa only [rowCheck,ite_eq_left fits] using h
  obtain ⟨readable,edges⟩ := Bool.and_eq_true_iff.mp row
  exact ⟨of_decide_eq_true readable,of_decide_eq_true edges⟩

private def check : Bool :=
  let words := gaps
  shapes.all fun p =>
    let counts := degreeTable p
    words.all (rowCheck p counts)

set_option maxRecDepth 65536 in
private theorem checked : check = true := by native_decide

private theorem mask_mem {s : Mask} (h : 0∈s ∧ 4≤s.card ∧ s.card≤6) : s∈masks := by
  let chosen := (List.finRange 9).filter (fun i => decide (i∈s))
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨chosen,List.mem_sublists.mpr List.filter_sublist,?_⟩,
    decide_eq_true h⟩
  ext i
  simp [chosen]

private theorem shape_mem {P : Pair} (p : Shape P) : P∈shapes := by
  obtain ⟨first,second⟩ := Finset.mem_inter.mp p.1
  have left := p.2.2.2 0
  have right := p.2.2.2 1
  exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨mask_mem ⟨first,left.1,left.2.1⟩,
    mask_mem ⟨second,right.1,right.2.1⟩⟩,decide_eq_true p⟩

private theorem digits_mem (choices : List (Fin 9 → ℕ)) {G : Gaps} (g : GapsOK G)
    (h : (fun i => (G i).val)∈choices) : G∈legalDigits choices := by
  have readback : readDigits (fun i => (G i).val) = G := by
    funext i
    exact Fin.ext (Nat.mod_eq_of_lt (G i).isLt)
  unfold legalDigits
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,h,readback⟩,decide_eq_true g⟩

private theorem gaps_mem {G : Gaps} (g : GapsOK G) : G∈gaps := by
  have listed : (fun i => (G i).val)∈wordList 9 16 :=
    wordList_complete 9 16 (fun i => (G i).val) (fun i => Nat.le_of_lt_succ (G i).isLt) g.1
  exact digits_mem (wordList 9 16) g listed

theorem catalogue : Complete := by
  intro P G p g fits
  have all : shapes.all (fun p => gaps.all (rowCheck p (degreeTable p))) = true := checked
  exact rowCheck_sound fits (List.all_eq_true.mp (List.all_eq_true.mp all P (shape_mem p)) G (gaps_mem g))

end DiskCovering.N28.Lower.Minimality.Flat27.TwoDeepRoute.SpokePairs
