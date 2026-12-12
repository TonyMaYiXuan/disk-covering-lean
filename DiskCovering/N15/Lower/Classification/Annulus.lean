module

public import DiskCovering.N15.Lower.Classification.Census.ParameterDomain
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N15.Lower.Classification.Census.ParameterDomain
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
The finite combinatorics of an annulus with isolated single ears.

The inputs below are the literal order of the original outer owners.  An
entry is ordinary, an ear middle, or a BII guard.  Guard entries cut this
original order into positive fans.  In particular the full fan weight
counts deleted ear middles too.  The output is the same `Parameters` and
the same face generator used by the exhaustive census.

The small finite statements concern 10 or 11 original positions and four
or five core labels.  They do not assume a generated graph or a candidate
embedding.  Their geometric inputs are supplied by `ActiveBoundary`.
-/

namespace DiskCovering.N15.Lower.Classification.Annulus

open scoped BigOperators
open Geometry.FiniteComplex.FiniteDirectedCycles

/-- `0` is ordinary, `1` is a deleted ear middle, and `2` is a guard. -/
abbrev Marking (B : ℕ) := Fin B → Fin 3

def markAt {B : ℕ} (M : Marking B) (i : ℕ) : Fin 3 :=
  if h : 0 < B then M ⟨i % B,Nat.mod_lt _ h⟩ else 0

def cuts {B : ℕ} (M : Marking B) : List ℕ :=
  (List.range B).filter (fun i => decide (markAt M i = 2))

def start {B : ℕ} (M : Marking B) (j : ℕ) : ℕ := (cuts M).getD j 0
def stop {B : ℕ} (M : Marking B) (j : ℕ) : ℕ := (cuts M).getD (j+1) B

def span {B : ℕ} (M : Marking B) (j : ℕ) : List ℕ :=
  (List.range (stop M j-start M j)).map (fun i => start M j+i)

def isEarAfter {B : ℕ} (M : Marking B) (i : ℕ) : Bool :=
  decide (markAt M (i+1) = 1)

def edgeStep {B : ℕ} (M : Marking B) (i : ℕ) : ℕ :=
  DiskCovering.N15.Lower.Classification.Census.step (isEarAfter M i)

def nextActive {B : ℕ} (M : Marking B) (i : ℕ) : ℕ :=
  (i+edgeStep M i)%B

def fan {B : ℕ} (M : Marking B) (j : ℕ) : DiskCovering.N15.Lower.Classification.Census.Fan :=
  ((span M j).filter (fun i => decide (markAt M i ≠ 1))).map (isEarAfter M)

def parameters {B : ℕ} (M : Marking B) : DiskCovering.N15.Lower.Classification.Census.Parameters :=
  (List.range (cuts M).length).map (fan M)

/-- The core label of the active edge beginning at `i`. -/
def block {B : ℕ} (M : Marking B) (i : ℕ) : ℕ :=
  ((cuts M).filter (fun p => decide (p ≤ i))).length-1

def ownerIndices {B : ℕ} (M : Marking B) (j : ℕ) : Finset ℕ :=
  ((List.range (stop M j-start M j+1)).map
    (fun t => (start M j+t)%B)).toFinset

def DirectFanIncidence {B : ℕ} (M : Marking B) (j b : ℕ) : Prop :=
  ∃ i ∈ List.range B, markAt M i ≠ 1 ∧ block M i = j ∧
    (b = i ∨ b = nextActive M i)

instance {B : ℕ} (M : Marking B) (j b : ℕ) :
    Decidable (DirectFanIncidence M j b) := by
  unfold DirectFanIncidence
  infer_instance

/-- Three face types of the peeled annulus, before adding the III fan. -/
def annularTable {B : ℕ} (M : Marking B) : List Face :=
  ((List.range (cuts M).length).map (fun j =>
    (start M j,B+(j+(cuts M).length-1)%(cuts M).length,B+j))) ++
  (((List.range B).filter (fun i => decide (markAt M i ≠ 1))).map
    (fun i => (i,nextActive M i,B+block M i))) ++
  (((List.range B).filter (fun i => decide (markAt M i = 1))).map
    (fun i => ((i+B-1)%B,i,(i+1)%B)))

def ValidMarking {B : ℕ} (M : Marking B) : Prop :=
  (B = 10 ∨ B = 11) ∧ markAt M 0 = 2 ∧
    (cuts M).length = 15-B ∧
    (∀ i : Fin B, M i = 1 → markAt M (i.val+1) ≠ 1) ∧
    (B = 10 → ∀ i : Fin B, M i ≠ 1)

instance {B : ℕ} (M : Marking B) : Decidable (ValidMarking M) := by
  unfold ValidMarking
  infer_instance

/-- The same literal marks before a starting guard has been selected. -/
def CyclicMarking {B : ℕ} (M : Marking B) : Prop :=
  (B = 10 ∨ B = 11) ∧ (cuts M).length = 15-B ∧
    (∀ i : Fin B, M i = 1 → markAt M (i.val+1) ≠ 1) ∧
    (B = 10 → ∀ i : Fin B, M i ≠ 1)

instance {B : ℕ} (M : Marking B) : Decidable (CyclicMarking M) := by
  unfold CyclicMarking
  infer_instance

/-- Every clause here is a finite statement about the actual original
outer positions.  The upper bound on each fan is intentionally absent:
that bound is supplied later by the real three-rod endpoint geometry. -/
def PartitionSpec {B : ℕ} (M : Marking B) : Prop :=
  (parameters M).length = 15-B ∧
  DiskCovering.N15.Lower.Classification.Census.totalWeight (parameters M) = B ∧
  (∀ j : Fin (15-B),
    fan M j.val ≠ [] ∧
    DiskCovering.N15.Lower.Classification.Census.fanWeight (fan M j.val) = stop M j.val-start M j.val ∧
    start M j.val < stop M j.val ∧ stop M j.val ≤ B ∧
    (ownerIndices M j.val).card = DiskCovering.N15.Lower.Classification.Census.fanWeight (fan M j.val)+1 ∧
    (∀ b ∈ ownerIndices M j.val,
      b < B ∧ (DirectFanIncidence M j.val b ∨
        (DirectFanIncidence M j.val ((b+B-1)%B) ∧
          DirectFanIncidence M j.val ((b+1)%B))))) ∧
  (B = 10 → ∀ w ∈ parameters M, ∀ e ∈ w, e = false) ∧
  ((DiskCovering.N15.Lower.Classification.Census.annulusFaces B (15-B) 0 0 (parameters M)).map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset =
    ((annularTable M).map DiskCovering.N15.Lower.Classification.Face.vertexSet).toFinset ∧
  (∀ i : Fin B, markAt M i.val ≠ 1 → block M i.val < 15-B) ∧
  (∀ j : Fin (15-B), markAt M (start M j.val) = 2 ∧
    block M (start M j.val) = j.val) ∧
  ((List.range (cuts M).length).map (start M)).Nodup

instance {B : ℕ} (M : Marking B) : Decidable (PartitionSpec M) := by
  unfold PartitionSpec DirectFanIncidence
  infer_instance

private theorem partition_ten : ∀ M : Marking 10,
    ValidMarking M → PartitionSpec M := by native_decide

private theorem partition_eleven : ∀ M : Marking 11,
    ValidMarking M → PartitionSpec M := by native_decide

theorem partition_spec {B : ℕ} (M : Marking B) (hM : ValidMarking M) :
    PartitionSpec M := by
  rcases hM.1 with hB | hB
  · subst B
    exact partition_ten M hM
  · subst B
    exact partition_eleven M hM

theorem parameters_valid {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (hbound : ∀ j : Fin (15-B),
      DiskCovering.N15.Lower.Classification.Census.fanWeight (fan M j.val) ≤ DiskCovering.N15.Lower.Classification.Census.stepLimit B) :
    DiskCovering.N15.Lower.Classification.Census.ParametersValid B (parameters M) := by
  have hs := partition_spec M hM
  refine ⟨hM.1,hs.1,?_,hs.2.1⟩
  intro w hw
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  have hjI : j < 15-B := by
    have hjc := List.mem_range.mp hj
    rw [hM.2.2.1] at hjc
    exact hjc
  refine ⟨(hs.2.2.1 ⟨j,hjI⟩).1,hbound ⟨j,hjI⟩,?_⟩
  intro hB e he
  exact hs.2.2.2.1 hB (fan M j)
    (List.mem_map.mpr ⟨j,hj,rfl⟩) e he

def IndexSpec {B : ℕ} (M : Marking B) : Prop :=
  (∀ b : Fin B,
    block M b.val < 15-B ∧
    (markAt M b.val = 2 → start M (block M b.val) = b.val) ∧
    (0 < b.val → markAt M b.val ≠ 2 →
      block M (b.val-1) = block M b.val)) ∧
  (∀ j : Fin (15-B),
    start M j.val < B ∧
    block M ((start M j.val+B-1)%B) =
      ((j.val+(15-B)-1)%(15-B))) ∧
  Function.Injective (fun j : Fin (15-B) => start M j.val) ∧
  start M 0 = 0

instance {B : ℕ} (M : Marking B) : Decidable (IndexSpec M) := by
  unfold IndexSpec Function.Injective
  infer_instance

private theorem index_ten : ∀ M : Marking 10,
    ValidMarking M → IndexSpec M := by native_decide

private theorem index_eleven : ∀ M : Marking 11,
    ValidMarking M → IndexSpec M := by native_decide

theorem index_spec {B : ℕ} (M : Marking B) (hM : ValidMarking M) :
    IndexSpec M := by
  rcases hM.1 with hB | hB
  · subst B
    exact index_ten M hM
  · subst B
    exact index_eleven M hM

theorem boundary_pos {B : ℕ} {M : Marking B} (hM : ValidMarking M) : 0 < B := by
  rcases hM.1 with rfl | rfl <;> decide

theorem core_pos {B : ℕ} {M : Marking B} (hM : ValidMarking M) : 0 < 15-B := by
  rcases hM.1 with rfl | rfl <;> decide

def previous {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

private theorem previous_ten : ∀ i : Fin 10,
    (previous i).val = (i.val+10-1)%10 := by native_decide
private theorem previous_eleven : ∀ i : Fin 11,
    (previous i).val = (i.val+11-1)%11 := by native_decide
private theorem previous_four : ∀ i : Fin 4,
    (previous i).val = (i.val+4-1)%4 := by native_decide
private theorem previous_five : ∀ i : Fin 5,
    (previous i).val = (i.val+5-1)%5 := by native_decide

theorem previous_boundary_val {B : ℕ} (hB : B = 10 ∨ B = 11) (i : Fin B) :
    (previous i).val = (i.val+B-1)%B := by
  rcases hB with rfl | rfl
  · exact previous_ten i
  · exact previous_eleven i

theorem previous_core_val {I : ℕ} (hI : I = 4 ∨ I = 5) (i : Fin I) :
    (previous i).val = (i.val+I-1)%I := by
  rcases hI with rfl | rfl
  · exact previous_four i
  · exact previous_five i

/-- The actual inner letter is constant at every original owner that is
not a guard.  At an ear middle it repeats the letter on its bypass edge. -/
def NoChangeOutsideGuards {B I : ℕ} (M : Marking B) (w : Fin B → Fin I) : Prop :=
  ∀ b : Fin B, markAt M b.val ≠ 2 → w b = w (previous b)

def cutIndex {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (j : Fin (15-B)) : Fin B :=
  ⟨start M j.val,((index_spec M hM).2.1 j).1⟩

def cutWord {B I : ℕ} (M : Marking B) (hM : ValidMarking M)
    (w : Fin B → Fin I) (j : Fin (15-B)) : Fin I :=
  w (cutIndex M hM j)

/-- This is the only unbounded induction in the word-to-fan conversion.
All positions between two consecutive guards have one and the same
actual inner label, including original positions deleted as ears. -/
theorem word_eq_cutWord {B I : ℕ} (M : Marking B) (hM : ValidMarking M)
    (w : Fin B → Fin I) (hw : NoChangeOutsideGuards M w) (b : Fin B) :
    w b = cutWord M hM w ⟨block M b.val,((index_spec M hM).1 b).1⟩ := by
  have hindex := index_spec M hM
  have haux : ∀ n : ℕ, ∀ hn : n < B,
      w ⟨n,hn⟩ = cutWord M hM w
        ⟨block M n,(hindex.1 ⟨n,hn⟩).1⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hg : markAt M n = 2
      · have hs := (hindex.1 ⟨n,hn⟩).2.1 hg
        unfold cutWord cutIndex
        congr 1
        apply Fin.ext
        exact hs.symm
      · have hn0 : 0 < n := by
          by_contra h
          have hnz : n = 0 := by omega
          subst n
          exact hg hM.2.1
        have hp : previous (⟨n,hn⟩ : Fin B) = ⟨n-1,by omega⟩ := by
          apply Fin.ext
          rw [previous_boundary_val hM.1]
          have he : n+B-1 = (n-1)+B := by omega
          rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        have hb := (hindex.1 ⟨n,hn⟩).2.2 hn0 hg
        rw [hw ⟨n,hn⟩ hg,hp,ih (n-1) (by omega) (by omega)]
        congr 1
        exact Fin.ext hb
  exact haux b.val b.isLt

theorem cutIndex_guard {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (j : Fin (15-B)) : markAt M (cutIndex M hM j).val = 2 :=
  ((partition_spec M hM).2.2.2.2.2.2.1 j).1

theorem cutIndex_injective {B : ℕ} (M : Marking B) (hM : ValidMarking M) :
    Function.Injective (cutIndex M hM) := by
  intro i j hij
  exact (index_spec M hM).2.2.1 (congrArg Fin.val hij)

theorem word_previous_cut {B I : ℕ} (M : Marking B) (hM : ValidMarking M)
    (w : Fin B → Fin I) (hw : NoChangeOutsideGuards M w)
    (j : Fin (15-B)) :
    w (previous (cutIndex M hM j)) = cutWord M hM w (previous j) := by
  rw [word_eq_cutWord M hM w hw]
  congr 1
  apply Fin.ext
  change block M (previous (cutIndex M hM j)).val = (previous j).val
  have hI : 15-B = 4 ∨ 15-B = 5 := by
    rcases hM.1 with rfl | rfl <;> norm_num
  rw [previous_core_val hI,previous_boundary_val hM.1]
  exact ((index_spec M hM).2.1 j).2

/-- The two different inner sites at a guard are exactly one edge of the
actual Hamiltonian core.  Distinct actual guards use distinct edges. -/
def GuardTransitions {B I : ℕ} (M : Marking B) (w : Fin B → Fin I) : Prop :=
  (∀ b : Fin B, markAt M b.val = 2 →
    w (previous b) ≠ w b ∧
      (w b = finRotate I (w (previous b)) ∨
        w (previous b) = finRotate I (w b))) ∧
  (∀ b c : Fin B, markAt M b.val = 2 → markAt M c.val = 2 →
    ({w (previous b),w b} : Finset (Fin I)) =
      ({w (previous c),w c} : Finset (Fin I)) → b = c)

def PreviousCycleWord {I : ℕ} (w : Fin I → Fin I) : Prop :=
  (∀ j, w (previous j) ≠ w j ∧
    (w j = finRotate I (w (previous j)) ∨
      w (previous j) = finRotate I (w j))) ∧
  Function.Injective (fun j => ({w (previous j),w j} : Finset (Fin I)))

instance {I : ℕ} (w : Fin I → Fin I) : Decidable (PreviousCycleWord w) := by
  unfold PreviousCycleWord Function.Injective
  infer_instance

theorem cutWord_closed {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (w : Fin B → Fin (15-B)) (hw : NoChangeOutsideGuards M w)
    (hg : GuardTransitions M w) : PreviousCycleWord (cutWord M hM w) := by
  constructor
  · intro j
    have ht := hg.1 (cutIndex M hM j) (cutIndex_guard M hM j)
    simpa only [word_previous_cut M hM w hw j,cutWord] using ht
  · intro i j hij
    apply cutIndex_injective M hM
    apply hg.2 _ _ (cutIndex_guard M hM i) (cutIndex_guard M hM j)
    simpa only [word_previous_cut M hM w hw,cutWord] using hij

/-- A closed walk that uses every edge of a four/five-cycle just once has
one consistent direction.  The inputs will be the inner letters between
successive actual BII guards. -/
def CycleWord {I : ℕ} (w : Fin I → Fin I) : Prop :=
  (∀ j, w j ≠ w (finRotate I j) ∧
    (w (finRotate I j) = finRotate I (w j) ∨
      w j = finRotate I (w (finRotate I j)))) ∧
  Function.Injective (fun j =>
    ({w j,w (finRotate I j)} : Finset (Fin I)))

instance {I : ℕ} (w : Fin I → Fin I) : Decidable (CycleWord w) := by
  unfold CycleWord Function.Injective
  infer_instance

def DihedralWord {I : ℕ} (w : Fin I → Fin I) : Prop :=
  (∀ j, w (finRotate I j) = finRotate I (w j)) ∨
    (∀ j, w j = finRotate I (w (finRotate I j)))

instance {I : ℕ} (w : Fin I → Fin I) : Decidable (DihedralWord w) := by
  unfold DihedralWord
  infer_instance

private theorem cycleWord_four : ∀ w : Fin 4 → Fin 4,
    CycleWord w → DihedralWord w := by native_decide

private theorem cycleWord_five : ∀ w : Fin 5 → Fin 5,
    CycleWord w → DihedralWord w := by native_decide

theorem cycleWord_dihedral {I : ℕ} (hI : I = 4 ∨ I = 5)
    (w : Fin I → Fin I) (hw : CycleWord w) : DihedralWord w := by
  rcases hI with rfl | rfl
  · exact cycleWord_four w hw
  · exact cycleWord_five w hw

private theorem cycleWord_four_injective : ∀ w : Fin 4 → Fin 4,
    CycleWord w → Function.Bijective w := by native_decide

private theorem cycleWord_five_injective : ∀ w : Fin 5 → Fin 5,
    CycleWord w → Function.Bijective w := by native_decide

theorem cycleWord_bijective {I : ℕ} (hI : I = 4 ∨ I = 5)
    (w : Fin I → Fin I) (hw : CycleWord w) : Function.Bijective w := by
  rcases hI with rfl | rfl
  · exact cycleWord_four_injective w hw
  · exact cycleWord_five_injective w hw

private theorem previousCycleWord_four : ∀ w : Fin 4 → Fin 4,
    PreviousCycleWord w → CycleWord w := by native_decide

private theorem previousCycleWord_five : ∀ w : Fin 5 → Fin 5,
    PreviousCycleWord w → CycleWord w := by native_decide

theorem previousCycleWord_cycleWord {I : ℕ} (hI : I = 4 ∨ I = 5)
    (w : Fin I → Fin I) (hw : PreviousCycleWord w) : CycleWord w := by
  rcases hI with rfl | rfl
  · exact previousCycleWord_four w hw
  · exact previousCycleWord_five w hw

def fanFrom {I : ℕ} (p : Fin I) : Finset (Finset (Fin I)) :=
  Finset.univ.image (fun j : Fin (I-2) =>
    {p,(finRotate I)^[j.val+1] p,(finRotate I)^[j.val+2] p})

def mappedFan {I : ℕ} (w : Fin I → Fin I) (p : Fin I) :
    Finset (Finset (Fin I)) :=
  (fanFrom p).image (fun s => s.image w)

private theorem cycleWord_four_fan : ∀ w : Fin 4 → Fin 4, ∀ p : Fin 4,
    CycleWord w → mappedFan w p = fanFrom (w p) := by native_decide

private theorem cycleWord_five_fan : ∀ w : Fin 5 → Fin 5, ∀ p : Fin 5,
    CycleWord w → mappedFan w p = fanFrom (w p) := by native_decide

/-- Both possible directions preserve the complete fan at the selected
pivot.  This equality includes all III faces, not merely its boundary. -/
theorem cycleWord_fan {I : ℕ} (hI : I = 4 ∨ I = 5)
    (w : Fin I → Fin I) (hw : CycleWord w) (p : Fin I) :
    mappedFan w p = fanFrom (w p) := by
  rcases hI with rfl | rfl
  · exact cycleWord_four_fan w p hw
  · exact cycleWord_five_fan w p hw

def shiftIndex {B : ℕ} (s b : Fin B) : Fin B :=
  ⟨(s.val+b.val)%B,Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

def shiftMark {B : ℕ} (M : Marking B) (s : Fin B) : Marking B :=
  fun b => M (shiftIndex s b)

def shiftWord {B I : ℕ} (w : Fin B → Fin I) (s : Fin B) : Fin B → Fin I :=
  fun b => w (shiftIndex s b)

@[simp] theorem markAt_fin {B : ℕ} (M : Marking B) (b : Fin B) :
    markAt M b.val = M b := by
  have hB : 0 < B := Nat.zero_lt_of_lt b.isLt
  unfold markAt
  rw [dite_eq_left hB]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt b.isLt)

private theorem shiftIndex_ten : ∀ s : Fin 10,
    Function.Bijective (shiftIndex s) ∧
    ∀ b, shiftIndex s (previous b) = previous (shiftIndex s b) := by native_decide

private theorem shiftIndex_eleven : ∀ s : Fin 11,
    Function.Bijective (shiftIndex s) ∧
    ∀ b, shiftIndex s (previous b) = previous (shiftIndex s b) := by native_decide

theorem shiftIndex_spec {B : ℕ} (hB : B = 10 ∨ B = 11) (s : Fin B) :
    Function.Bijective (shiftIndex s) ∧
    ∀ b, shiftIndex s (previous b) = previous (shiftIndex s b) := by
  rcases hB with rfl | rfl
  · exact shiftIndex_ten s
  · exact shiftIndex_eleven s

theorem shiftIndex_next {B : ℕ} (hB : B = 10 ∨ B = 11) (s b : Fin B) :
    shiftIndex s (finRotate B b) = finRotate B (shiftIndex s b) := by
  apply (finRotate B).symm.injective
  have h := (shiftIndex_spec hB s).2 (finRotate B b)
  simpa only [previous,(finRotate B).symm_apply_apply] using h.symm

theorem markAt_succ {B : ℕ} (M : Marking B) (b : Fin B) :
    markAt M (b.val+1) = M (finRotate B b) := by
  have hB : 0 < B := Nat.zero_lt_of_lt b.isLt
  unfold markAt
  rw [dite_eq_left hB]
  congr 1
  apply Fin.ext
  exact (finRotate_val b).symm

def nextActiveIndex {B : ℕ} (M : Marking B) (b : Fin B) : Fin B :=
  ⟨nextActive M b.val,Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩

theorem nextActiveIndex_eq {B : ℕ} (M : Marking B) (b : Fin B) :
    nextActiveIndex M b =
      if M (finRotate B b) = 1 then finRotate B (finRotate B b)
        else finRotate B b := by
  have hval (n : ℕ) := finRotate_iterate_val n b
  by_cases h : M (finRotate B b) = 1
  · rw [ite_eq_left h]
    apply Fin.ext
    simpa only [nextActiveIndex,nextActive,edgeStep,isEarAfter,markAt_succ,
      h,decide_true,DiskCovering.N15.Lower.Classification.Census.step,ite_true,
      Function.iterate_succ_apply',Function.iterate_zero_apply] using (hval 2).symm
  · rw [ite_eq_right h]
    apply Fin.ext
    simpa only [nextActiveIndex,nextActive,edgeStep,isEarAfter,markAt_succ,
      h,decide_false,DiskCovering.N15.Lower.Classification.Census.step,Bool.false_eq_true,ite_false,
      Function.iterate_one] using (hval 1).symm

private theorem shiftCompose_ten : ∀ s t b : Fin 10,
    shiftIndex s (shiftIndex t b) = shiftIndex (shiftIndex s t) b := by native_decide

private theorem shiftCompose_eleven : ∀ s t b : Fin 11,
    shiftIndex s (shiftIndex t b) = shiftIndex (shiftIndex s t) b := by native_decide

theorem shiftIndex_compose {B : ℕ} (hB : B = 10 ∨ B = 11) (s t b : Fin B) :
    shiftIndex s (shiftIndex t b) = shiftIndex (shiftIndex s t) b := by
  rcases hB with rfl | rfl
  · exact shiftCompose_ten s t b
  · exact shiftCompose_eleven s t b

theorem shiftIndex_zero {B : ℕ} (s : Fin B) (hB : 0 < B) :
    shiftIndex s ⟨0,hB⟩ = s := by
  apply Fin.ext
  simp only [shiftIndex,add_zero,Nat.mod_eq_of_lt s.isLt]

private theorem cyclicShiftMark_ten : ∀ M : Marking 10, ∀ s : Fin 10,
    CyclicMarking M → M s = 2 → ValidMarking (shiftMark M s) := by native_decide

private theorem cyclicShiftMark_eleven : ∀ M : Marking 11, ∀ s : Fin 11,
    CyclicMarking M → M s = 2 → ValidMarking (shiftMark M s) := by native_decide

theorem cyclicShiftMark_valid {B : ℕ} (M : Marking B) (hM : CyclicMarking M)
    (s : Fin B) (hs : M s = 2) : ValidMarking (shiftMark M s) := by
  rcases hM.1 with hB | hB
  · subst B
    exact cyclicShiftMark_ten M s hM hs
  · subst B
    exact cyclicShiftMark_eleven M s hM hs

private theorem shiftMark_ten : ∀ M : Marking 10, ∀ s : Fin 10,
    ValidMarking M → M s = 2 → ValidMarking (shiftMark M s) := by native_decide

private theorem shiftMark_eleven : ∀ M : Marking 11, ∀ s : Fin 11,
    ValidMarking M → M s = 2 → ValidMarking (shiftMark M s) := by native_decide

theorem shiftMark_valid {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (s : Fin B) (hs : M s = 2) : ValidMarking (shiftMark M s) := by
  rcases hM.1 with hB | hB
  · subst B
    exact shiftMark_ten M s hM hs
  · subst B
    exact shiftMark_eleven M s hM hs

theorem shiftWord_noChange {B I : ℕ} (M : Marking B) (hB : B = 10 ∨ B = 11)
    (w : Fin B → Fin I) (hw : NoChangeOutsideGuards M w) (s : Fin B) :
    NoChangeOutsideGuards (shiftMark M s) (shiftWord w s) := by
  intro b hb
  have hsb : markAt M (shiftIndex s b).val ≠ 2 := by
    simpa only [markAt_fin,shiftMark] using hb
  have he := hw (shiftIndex s b) hsb
  simpa only [shiftWord,←(shiftIndex_spec hB s).2 b] using he

theorem shiftWord_transitions {B I : ℕ} (M : Marking B) (hB : B = 10 ∨ B = 11)
    (w : Fin B → Fin I) (hw : GuardTransitions M w) (s : Fin B) :
    GuardTransitions (shiftMark M s) (shiftWord w s) := by
  constructor
  · intro b hb
    have hsb : markAt M (shiftIndex s b).val = 2 := by
      simpa only [markAt_fin,shiftMark] using hb
    have he := hw.1 (shiftIndex s b) hsb
    simpa only [shiftWord,←(shiftIndex_spec hB s).2 b] using he
  · intro b c hb hc he
    apply (shiftIndex_spec hB s).1.1
    apply hw.2 (shiftIndex s b) (shiftIndex s c)
      (by simpa only [markAt_fin,shiftMark] using hb)
      (by simpa only [markAt_fin,shiftMark] using hc)
    simpa only [shiftWord,←(shiftIndex_spec hB s).2 b,
      ←(shiftIndex_spec hB s).2 c] using he

/-- The original outer order, every ear, every guard, and the inner word
are shifted together.  The new first fan is exactly the one at the actual
III pivot; this is the compatibility required by `Census.coreFaces`. -/
theorem normalize_at_pivot {B : ℕ} (M : Marking B) (hM : ValidMarking M)
    (w : Fin B → Fin (15-B)) (hw : NoChangeOutsideGuards M w)
    (hg : GuardTransitions M w) (pivot : Fin (15-B)) :
    ∃ s : Fin B, ∃ hs : ValidMarking (shiftMark M s),
      NoChangeOutsideGuards (shiftMark M s) (shiftWord w s) ∧
      GuardTransitions (shiftMark M s) (shiftWord w s) ∧
      cutWord (shiftMark M s) hs (shiftWord w s) ⟨0,core_pos hs⟩ = pivot := by
  have hI : 15-B = 4 ∨ 15-B = 5 := by
    rcases hM.1 with rfl | rfl <;> norm_num
  have hc := previousCycleWord_cycleWord hI _ (cutWord_closed M hM w hw hg)
  obtain ⟨j,hj⟩ := (cycleWord_bijective hI _ hc).2 pivot
  let s := cutIndex M hM j
  have hsg : M s = 2 := by simpa only [markAt_fin] using cutIndex_guard M hM j
  let hs := shiftMark_valid M hM s hsg
  refine ⟨s,hs,shiftWord_noChange M hM.1 w hw s,
    shiftWord_transitions M hM.1 w hg s,?_⟩
  have hzero : cutIndex (shiftMark M s) hs ⟨0,core_pos hs⟩ =
      ⟨0,boundary_pos hs⟩ := by
    apply Fin.ext
    exact (index_spec (shiftMark M s) hs).2.2.2
  have hshift : shiftIndex s ⟨0,boundary_pos hs⟩ = s := by
    apply Fin.ext
    simp only [shiftIndex,add_zero,Nat.mod_eq_of_lt s.isLt]
  change w (shiftIndex s (cutIndex (shiftMark M s) hs ⟨0,core_pos hs⟩)) = pivot
  rw [hzero,hshift]
  exact hj

end DiskCovering.N15.Lower.Classification.Annulus
