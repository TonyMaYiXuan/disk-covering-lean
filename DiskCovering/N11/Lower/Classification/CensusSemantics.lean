module

public import DiskCovering.N11.Lower.Classification.FaceTableIndex
meta import DiskCovering.N11.Lower.Classification.FaceTableIndex
public import DiskCovering.N11.Lower.Classification.WeakCensusInput
meta import DiskCovering.N11.Lower.Classification.WeakCensusInput
public import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks
meta import DiskCovering.N11.Lower.Classification.Frontier.FiniteChecks
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Pure semantic layer for the N=11 frontier search.

This file intentionally imports the checker definitions, but no theorem which
evaluates an actual six-gate Boolean.  The first theorem is the fuel-indexed
induction used by the weak-record adapter below.  Keeping the fuel in the
compatibility predicate is essential: the executable checker returns `true` at
zero-fuel leaves and at an empty frontier with missing vertices, so those two
branches need their own semantic discharge rather than a blanket terminal
assumption.
-/

namespace DiskCovering.N11.Lower.Classification.Frontier11
open Frontier.Frontier11 (MaskState acceptMask advance bitIndices boundCodeCheck boundaryMask candidates chooseAux decodeFaces edgeFaceMasks edgeUniverse faceEdgeMasks faceUniverse faceVertexMasks initialState oneBit popCount searchFuel)
open Geometry.Basic (length)

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem edgeUniverse_size : edgeUniverse.size = 55 := by
  decide +kernel

theorem faceUniverse_size : faceUniverse.size = 165 := by
  decide +kernel

/- The mask is built from the complete 165-face universe, rather than from a
  row number or a bucket hash.  The representative checks below exercise the
  same correspondence used by the semantic adapter, without evaluating the
  full search. -/
def maskFromIndices (is : List ℕ) : ℕ :=
  is.foldl (fun m k => Nat.lor m (oneBit k)) 0

def selectedIndices (fs : List DiskCovering.N11.Lower.Classification.Face) : List ℕ :=
  (List.range faceUniverse.size).filter fun k =>
    match faceUniverse[k]? with
    | none => false
    | some f => decide (f ∈ fs)

def faceMaskOfList (fs : List Face) : ℕ :=
  maskFromIndices (selectedIndices fs)

theorem candidate_faceMask_decode :
    decodeFaces (faceMaskOfList Residual.ResidualGeometry.candidateCase.faces) =
      Residual.ResidualGeometry.candidateCase.faces := by
  native_decide

theorem wheel_faceMask_decode :
    decodeFaces (faceMaskOfList (Residual.ResidualGeometry.actualCases 0).faces) =
      (Residual.ResidualGeometry.actualCases 0).faces := by
  native_decide

theorem testBit_oneBit (i k : ℕ) :
    Nat.testBit (oneBit k) i = decide (i = k) := by
  by_cases h : i = k
  · subst i
    simp [oneBit, Nat.testBit_shiftLeft]
  · by_cases hle : k ≤ i
    · have hdiff : 0 < i - k := by omega
      change Nat.testBit (1 <<< k) i = _
      rw [Nat.testBit_shiftLeft]
      have hbit : Nat.testBit 1 (i - k) = decide (0 = i - k) := by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i - k))
      rw [hbit]
      simp [h, hle]
      omega
    · simp [oneBit, Nat.testBit_shiftLeft, h, hle]

theorem foldMask_testBit (is : List ℕ) (i : ℕ) :
    Nat.testBit (maskFromIndices is) i = decide (i ∈ is) := by
  unfold maskFromIndices
  have haux : ∀ (xs : List ℕ) (acc : ℕ),
      Nat.testBit (xs.foldl (fun m k => Nat.lor m (oneBit k)) acc) i =
        (Nat.testBit acc i || decide (i ∈ xs)) := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      change (Nat.testBit (acc ||| oneBit x) i || decide (i ∈ xs)) = _
      rw [Nat.testBit_lor, testBit_oneBit]
      simp only [List.mem_cons]
      by_cases hix : i = x <;> by_cases him : i ∈ xs <;>
        simp [hix, him, Bool.or_comm]
  simpa using haux is 0

theorem foldl_filter_mask (xs : List ℕ) (p : ℕ → Bool) :
    xs.foldl (fun m k => if p k then Nat.lor m (oneBit k) else m) 0 =
      (xs.filter p).foldl (fun m k => Nat.lor m (oneBit k)) 0 := by
  have haux : ∀ (ys : List ℕ) (acc : ℕ),
      ys.foldl (fun m k => if p k then Nat.lor m (oneBit k) else m) acc =
        (ys.filter p).foldl (fun m k => Nat.lor m (oneBit k)) acc := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons x ys ih =>
      intro acc
      cases hp : p x with
      | false =>
          simpa [List.foldl_cons, hp] using ih acc
      | true =>
          simpa [List.foldl_cons, hp] using ih (Nat.lor acc (oneBit x))
  exact haux xs 0

theorem bitIndices_maskFromIndices (is : List ℕ) (width : ℕ)
    (hsort : is.Pairwise (fun a b => a < b))
    (hwidth : ∀ i ∈ is, i < width) :
    bitIndices (maskFromIndices is) width = is := by
  have hnd₁ : (bitIndices (maskFromIndices is) width).Nodup := by
    exact (List.nodup_range.filter _)
  have hnd₂ : is.Nodup := hsort.nodup
  have hp : List.Perm (bitIndices (maskFromIndices is) width) is := by
    apply (List.perm_ext_iff_of_nodup hnd₁ hnd₂).2
    intro i
    constructor
    · intro hi
      have hi' := List.mem_filter.mp hi
      have hbit : Nat.testBit (maskFromIndices is) i = true := hi'.2
      have hmem : i ∈ is := by
        have htest := foldMask_testBit is i
        rw [hbit] at htest
        exact of_decide_eq_true htest.symm
      exact hmem
    · intro hi
      have hlt := hwidth i hi
      have hbit : Nat.testBit (maskFromIndices is) i = true := by
        rw [foldMask_testBit]
        exact decide_eq_true hi
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hbit⟩
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega)
    ((List.pairwise_lt_range).filter _) hsort hp

def selectedEdgeIndices (es : List DiskCovering.N11.Lower.Classification.Edge) : List ℕ :=
  (List.range edgeUniverse.size).filter fun k =>
    match edgeUniverse[k]? with
    | none => false
    | some e => decide (e ∈ es)

def selectedBoundaryIndices (B : ℕ) : List ℕ :=
  (List.range edgeUniverse.size).filter fun k =>
    match edgeUniverse[k]? with
    | none => false
    | some e => boundaryEdge B e

theorem boundaryMask_eq_maskFromIndices (B : ℕ) :
    boundaryMask B = maskFromIndices (selectedBoundaryIndices B) := by
  let p : ℕ → Bool := fun k =>
    match edgeUniverse[k]? with
    | none => false
    | some e => boundaryEdge B e
  have h := foldl_filter_mask (List.range edgeUniverse.size) p
  change (List.range edgeUniverse.size).foldl (fun m k =>
      match edgeUniverse[k]? with
      | none => m
      | some e => if boundaryEdge B e then Nat.lor m (oneBit k) else m) 0 =
    ((List.range edgeUniverse.size).filter p).foldl
      (fun m k => Nat.lor m (oneBit k)) 0
  have hstep :
      (fun m k => match edgeUniverse[k]? with
        | none => m
        | some e => if boundaryEdge B e then Nat.lor m (oneBit k) else m) =
      (fun m k => if p k then Nat.lor m (oneBit k) else m) := by
    funext m k
    dsimp [p]
    by_cases hnone : edgeUniverse[k]? = none
    · simp [hnone]
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hnone
      simp [he]
  rw [hstep]
  simpa [p] using h

theorem selectedBoundaryIndices_sorted (B : ℕ) :
    (selectedBoundaryIndices B).Pairwise (fun a b => a < b) := by
  unfold selectedBoundaryIndices
  exact List.pairwise_lt_range.filter _

theorem selectedBoundaryIndices_width (B : ℕ) (k : ℕ)
    (hk : k ∈ selectedBoundaryIndices B) : k < edgeUniverse.size := by
  exact List.mem_range.mp (List.mem_filter.mp hk).1

theorem bitIndices_boundaryMask (B : ℕ) :
    bitIndices (boundaryMask B) edgeUniverse.size = selectedBoundaryIndices B := by
  rw [boundaryMask_eq_maskFromIndices]
  exact bitIndices_maskFromIndices _ _ (selectedBoundaryIndices_sorted B)
    (selectedBoundaryIndices_width B)

def edgeIndicesOfFace (f : Face) : List ℕ :=
  (List.range edgeUniverse.size).filter fun k =>
    match edgeUniverse[k]? with
    | none => false
    | some e => decide (e ∈ faceEdges f)

def faceEdgeMaskOfFace (f : Face) : ℕ := maskFromIndices (edgeIndicesOfFace f)

theorem faceEdgeMasks_mask_spec (k : Fin faceUniverse.size) (f : Face)
    (hget : faceUniverse[k.val]? = some f) :
    (faceEdgeMasks[k.val]?).getD 0 = faceEdgeMaskOfFace f := by
  change ((faceUniverse.map (fun f =>
      (List.range edgeUniverse.size).foldl (fun m k =>
        match edgeUniverse[k]? with
        | some e => if e ∈ faceEdges f then Nat.lor m (oneBit k) else m
        | none => m) 0))[k.val]?).getD 0 = _
  simp only [Array.getElem?_map]
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  let p : ℕ → Bool := fun j =>
    match edgeUniverse[j]? with
    | none => false
    | some e => decide (e ∈ faceEdges f)
  have h := foldl_filter_mask (List.range edgeUniverse.size) p
  have hstep :
      (fun m j => match edgeUniverse[j]? with
        | some e => if e ∈ faceEdges f then Nat.lor m (oneBit j) else m
        | none => m) =
      (fun m j => if p j then Nat.lor m (oneBit j) else m) := by
    funext m j
    dsimp [p]
    by_cases hnone : edgeUniverse[j]? = none
    · simp [hnone]
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hnone
      simp [he]
  rw [hstep]
  simpa [p, faceEdgeMaskOfFace, edgeIndicesOfFace, maskFromIndices] using h

theorem edgeIndicesOfFace_sorted (f : Face) :
    (edgeIndicesOfFace f).Pairwise (fun a b => a < b) := by
  unfold edgeIndicesOfFace
  exact List.pairwise_lt_range.filter _

theorem edgeIndicesOfFace_width (f : Face) (k : ℕ)
    (hk : k ∈ edgeIndicesOfFace f) : k < edgeUniverse.size := by
  exact List.mem_range.mp (List.mem_filter.mp hk).1

theorem bitIndices_faceEdgeMasks_spec (k : Fin faceUniverse.size) (f : Face)
    (hget : faceUniverse[k.val]? = some f) :
    bitIndices ((faceEdgeMasks[k.val]?).getD 0) edgeUniverse.size =
      edgeIndicesOfFace f := by
  rw [faceEdgeMasks_mask_spec k f hget]
  exact bitIndices_maskFromIndices _ _ (edgeIndicesOfFace_sorted f)
    (edgeIndicesOfFace_width f)

def faceVertexMaskOfFace (f : Face) : ℕ :=
  maskFromIndices (DiskCovering.N11.Lower.Classification.faceVertices f)

theorem faceVertexMasks_mask_spec (k : Fin faceUniverse.size) (f : Face)
    (hget : faceUniverse[k.val]? = some f) :
    (faceVertexMasks[k.val]?).getD 0 = faceVertexMaskOfFace f := by
  change ((faceUniverse.map (fun f =>
      (DiskCovering.N11.Lower.Classification.faceVertices f).foldl
        (fun m v => Nat.lor m (oneBit v)) 0))[k.val]?).getD 0 = _
  simp only [Array.getElem?_map]
  rw [hget]
  simp [faceVertexMaskOfFace, maskFromIndices, DiskCovering.N11.Lower.Classification.faceVertices]

theorem faceVertexIndices_sorted (f : Face)
    (hab : f.1 < f.2.1) (hbc : f.2.1 < f.2.2) :
    (DiskCovering.N11.Lower.Classification.faceVertices f).Pairwise (fun a b => a < b) := by
  rcases f with ⟨a, b, c⟩
  simp_all [DiskCovering.N11.Lower.Classification.faceVertices, List.pairwise_cons]
  omega

theorem faceVertexIndices_width (f : Face)
    (h0 : f.1 < 11) (h1 : f.2.1 < 11) (h2 : f.2.2 < 11) (i : ℕ)
    (hi : i ∈ DiskCovering.N11.Lower.Classification.faceVertices f) : i < 11 := by
  rcases f with ⟨a, b, c⟩
  simp_all [DiskCovering.N11.Lower.Classification.faceVertices, List.mem_cons]
  omega

theorem bitIndices_faceVertexMasks_spec (k : Fin faceUniverse.size) (f : Face)
    (hget : faceUniverse[k.val]? = some f)
    (h0 : f.1 < 11) (h1 : f.2.1 < 11) (h2 : f.2.2 < 11)
    (hab : f.1 < f.2.1) (hbc : f.2.1 < f.2.2) :
    bitIndices ((faceVertexMasks[k.val]?).getD 0) 11 =
      DiskCovering.N11.Lower.Classification.faceVertices f := by
  rw [faceVertexMasks_mask_spec k f hget]
  exact bitIndices_maskFromIndices _ _ (faceVertexIndices_sorted f hab hbc)
    (faceVertexIndices_width f h0 h1 h2)

def faceIndicesOfEdge (e : Edge) : List ℕ :=
  (List.range faceUniverse.size).filter fun k =>
    match faceUniverse[k]? with
    | none => false
    | some f => decide (e ∈ faceEdges f)

def edgeFaceMaskOfEdge (e : Edge) : ℕ := maskFromIndices (faceIndicesOfEdge e)

theorem edgeFaceMasks_mask_spec (k : Fin edgeUniverse.size) (e : Edge)
    (hget : edgeUniverse[k.val]? = some e) :
    (edgeFaceMasks[k.val]?).getD 0 = edgeFaceMaskOfEdge e := by
  change ((edgeUniverse.map (fun e =>
      (List.range faceUniverse.size).foldl (fun m j =>
        match faceUniverse[j]? with
        | some f => if e ∈ faceEdges f then Nat.lor m (oneBit j) else m
        | none => m) 0))[k.val]?).getD 0 = _
  simp only [Array.getElem?_map]
  rw [hget]
  simp only [Option.map_some, Option.getD_some]
  let p : ℕ → Bool := fun j =>
    match faceUniverse[j]? with
    | none => false
    | some f => decide (e ∈ faceEdges f)
  have h := foldl_filter_mask (List.range faceUniverse.size) p
  have hstep :
      (fun m j => match faceUniverse[j]? with
        | some f => if e ∈ faceEdges f then Nat.lor m (oneBit j) else m
        | none => m) =
      (fun m j => if p j then Nat.lor m (oneBit j) else m) := by
    funext m j
    dsimp [p]
    by_cases hnone : faceUniverse[j]? = none
    · simp [hnone]
    · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hnone
      simp [hf]
  rw [hstep]
  simpa [p, edgeFaceMaskOfEdge, faceIndicesOfEdge, maskFromIndices] using h

theorem faceIndicesOfEdge_sorted (e : Edge) :
    (faceIndicesOfEdge e).Pairwise (fun a b => a < b) := by
  unfold faceIndicesOfEdge
  exact List.pairwise_lt_range.filter _

theorem faceIndicesOfEdge_width (e : Edge) (k : ℕ)
    (hk : k ∈ faceIndicesOfEdge e) : k < faceUniverse.size := by
  exact List.mem_range.mp (List.mem_filter.mp hk).1

theorem bitIndices_edgeFaceMasks_spec (k : Fin edgeUniverse.size) (e : Edge)
    (hget : edgeUniverse[k.val]? = some e) :
    bitIndices ((edgeFaceMasks[k.val]?).getD 0) faceUniverse.size =
      faceIndicesOfEdge e := by
  rw [edgeFaceMasks_mask_spec k e hget]
  exact bitIndices_maskFromIndices _ _ (faceIndicesOfEdge_sorted e)
    (faceIndicesOfEdge_width e)

theorem faceMaskOfList_eq_maskFromIndices (fs : List DiskCovering.N11.Lower.Classification.Face) :
    faceMaskOfList fs = maskFromIndices (selectedIndices fs) := by
  rfl

theorem selectedIndices_sorted (fs : List DiskCovering.N11.Lower.Classification.Face) :
    (selectedIndices fs).Pairwise (fun a b => a < b) := by
  unfold selectedIndices
  exact (List.pairwise_lt_range.filter _)

theorem selectedIndices_width (fs : List DiskCovering.N11.Lower.Classification.Face) (k : ℕ)
    (hk : k ∈ selectedIndices fs) : k < faceUniverse.size := by
  exact List.mem_range.mp (List.mem_filter.mp hk).1

theorem bitIndices_faceMaskOfList (fs : List DiskCovering.N11.Lower.Classification.Face) :
    bitIndices (faceMaskOfList fs) faceUniverse.size = selectedIndices fs := by
  rw [faceMaskOfList_eq_maskFromIndices]
  exact bitIndices_maskFromIndices _ _ (selectedIndices_sorted fs)
    (selectedIndices_width fs)

theorem faceUniverse_mem_of_valid (f : Face)
    (h0 : f.1 < 11) (h1 : f.2.1 < 11) (h2 : f.2.2 < 11)
    (hab : f.1 < f.2.1) (hbc : f.2.1 < f.2.2) :
    f ∈ faceUniverse.toList := by
  rcases f with ⟨a, b, c⟩
  simp_all [faceUniverse]

theorem weak_faces_subset_universe
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    ∀ f ∈ input.data.faces, f ∈ faceUniverse.toList := by
  intro f hf
  have hvalid := input.faces_valid f hf
  have h0 : f.1 < 11 := lt_trans hvalid.1 (lt_trans hvalid.2.1 hvalid.2.2)
  have h1 : f.2.1 < 11 := lt_trans hvalid.2.1 hvalid.2.2
  exact faceUniverse_mem_of_valid f h0 h1 hvalid.2.2 hvalid.1 hvalid.2.1

theorem weak_faces_nodup
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    input.data.faces.Nodup := input.faces_nodup

theorem selectedIndices_eq_list (fs : List Face) :
    selectedIndices fs = selectedIndicesList faceUniverse.toList fs := by
  have hsize : faceUniverse.size = faceUniverse.toList.length := by simp
  have hget (k : ℕ) : faceUniverse[k]? = listGet? faceUniverse.toList k := by
    change (faceUniverse.toList.toArray)[k]? = listGet? faceUniverse.toList k
    rw [list_toArray_get?_eq]
  simp only [selectedIndices, selectedIndicesList, hsize]
  apply List.filter_congr
  intro k hk
  rw [hget]
  rfl

def decodeFacesList (selected : ℕ) : List Face :=
  (bitIndices selected faceUniverse.size).filterMap
    (listGet? faceUniverse.toList)

theorem decodeFaces_eq_decodeFacesList (selected : ℕ) :
    decodeFaces selected = decodeFacesList selected := by
  simp only [decodeFaces, decodeFacesList, faceUniverse]
  simp_rw [list_toArray_get?_eq]

def faceIndex (f : Face) : ℕ := indexOfFace f faceUniverse.toList

theorem faceUniverse_get?_faceIndex (f : Face)
    (hmem : f ∈ faceUniverse.toList) :
    faceUniverse[faceIndex f]? = some f := by
  change (faceUniverse.toList.toArray)[faceIndex f]? = some f
  rw [list_toArray_get?_eq]
  exact indexOfFace_get?_of_mem f faceUniverse.toList hmem

theorem faceIndex_lt_size (f : Face)
    (hmem : f ∈ faceUniverse.toList) : faceIndex f < faceUniverse.size := by
  have hget := indexOfFace_get?_of_mem f faceUniverse.toList hmem
  have hlt := listGet?_some_lt faceUniverse.toList (faceIndex f) f hget
  simpa using hlt

def indexOfEdge (e : Edge) : List Edge → ℕ
  | [] => 0
  | g :: gs => if e = g then 0 else indexOfEdge e gs + 1

def edgeIndex (e : Edge) : ℕ := indexOfEdge e edgeUniverse.toList

theorem edgeUniverse_nodup : edgeUniverse.toList.Nodup := by
  native_decide

theorem edgeUniverse_get?_injective :
    ∀ i j : Fin edgeUniverse.size,
      edgeUniverse[i.val]? = edgeUniverse[j.val]? → i.val = j.val := by
  native_decide

theorem faceEdgeMasks_lt_two_pow :
    ∀ f : Fin faceUniverse.size,
      (faceEdgeMasks[f.val]?).getD 0 < 2 ^ edgeUniverse.size := by
  native_decide

theorem faceVertexMasks_lt_two_pow :
    ∀ f : Fin faceUniverse.size,
      (faceVertexMasks[f.val]?).getD 0 < 2 ^ 11 := by
  native_decide

theorem indexOfEdge_get?_of_mem (e : Edge) :
    ∀ xs : List Edge, e ∈ xs → listGet? xs (indexOfEdge e xs) = some e := by
  intro xs
  induction xs with
  | nil => simp
  | cons g gs ih =>
      intro hmem
      by_cases heg : e = g
      · subst g
        simp [indexOfEdge, listGet?]
      · have htail : e ∈ gs := by
          simpa [heg] using hmem
        have hget := ih htail
        simp [indexOfEdge, listGet?, heg, hget]

theorem edgeUniverse_get?_edgeIndex (e : Edge)
    (hmem : e ∈ edgeUniverse.toList) :
    edgeUniverse[edgeIndex e]? = some e := by
  change (edgeUniverse.toList.toArray)[edgeIndex e]? = some e
  rw [list_toArray_get?_eq]
  exact indexOfEdge_get?_of_mem e edgeUniverse.toList hmem

theorem edgeIndex_lt_size (e : Edge)
    (hmem : e ∈ edgeUniverse.toList) : edgeIndex e < edgeUniverse.size := by
  have hget := edgeUniverse_get?_edgeIndex e hmem
  have hlt := listGet?_some_lt edgeUniverse.toList (edgeIndex e) e
    (by rw [← list_toArray_get?_eq]; exact hget)
  simpa using hlt

theorem edgeIndex_mem_selectedEdgeIndices (es : List Edge) (e : Edge)
    (hmem : e ∈ edgeUniverse.toList) :
    edgeIndex e ∈ selectedEdgeIndices es ↔ e ∈ es := by
  unfold selectedEdgeIndices
  have hlt := edgeIndex_lt_size e hmem
  have hget := edgeUniverse_get?_edgeIndex e hmem
  simp only [List.mem_filter, List.mem_range, hlt, true_and, hget,
    decide_eq_true_eq]

theorem edgeIndex_mem_selectedBoundaryIndices (B : ℕ) (e : Edge)
    (hmem : e ∈ edgeUniverse.toList) :
    edgeIndex e ∈ selectedBoundaryIndices B ↔ boundaryEdge B e := by
  unfold selectedBoundaryIndices
  have hlt := edgeIndex_lt_size e hmem
  have hget := edgeUniverse_get?_edgeIndex e hmem
  simp only [List.mem_filter, List.mem_range, hlt, true_and, hget]

theorem edgeUniverse_mem_of_valid (e : Edge)
    (ha : e.1 < 11) (hb : e.2 < 11) (hab : e.1 < e.2) :
    e ∈ edgeUniverse.toList := by
  rcases e with ⟨a, b⟩
  simp_all [edgeUniverse]

theorem edgeIndex_mem_edgeIndicesOfFace (f : Face) (e : Edge)
    (hmem : e ∈ edgeUniverse.toList) :
    edgeIndex e ∈ edgeIndicesOfFace f ↔ e ∈ faceEdges f := by
  unfold edgeIndicesOfFace
  have hlt := edgeIndex_lt_size e hmem
  have hget := edgeUniverse_get?_edgeIndex e hmem
  simp only [List.mem_filter, List.mem_range, hlt, true_and, hget,
    decide_eq_true_eq]

def selectedFacesByMask (m : ℕ) (fs : List Face) : Finset Face :=
  fs.toFinset.filter (fun f => faceIndex f ∈ bitIndices m faceUniverse.size)

theorem selectedFacesByMask_card_le (m : ℕ) (fs : List Face) :
    (selectedFacesByMask m fs).card ≤ fs.length := by
  exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le fs)

def selectedTargetFaces {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    Finset Face := selectedFacesByMask s.selected input.data.faces

def remainingTargetFaces {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    Finset Face := input.data.faces.toFinset \ selectedTargetFaces input s

theorem selectedTargetFaces_subset {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    selectedTargetFaces input s ⊆ input.data.faces.toFinset := by
  exact Finset.filter_subset _ _

theorem initial_selectedTargetFaces_empty {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (B : ℕ) :
    selectedTargetFaces input (initialState B) = ∅ := by
  ext f
  simp [selectedTargetFaces, selectedFacesByMask, initialState, bitIndices]

theorem remainingTargetFaces_subset {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    remainingTargetFaces input s ⊆ input.data.faces.toFinset := by
  exact Finset.sdiff_subset

theorem remainingTargetFaces_card {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    (remainingTargetFaces input s).card =
      input.data.faces.toFinset.card - (selectedTargetFaces input s).card := by
  exact Finset.card_sdiff_of_subset (selectedTargetFaces_subset input s)

theorem remainingTargetFaces_card_le {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState) :
    (remainingTargetFaces input s).card ≤ input.data.faces.length := by
  exact (Finset.card_le_card (remainingTargetFaces_subset input s)).trans
    (List.toFinset_card_le input.data.faces)

theorem initial_remainingTargetFaces_card_le_fuel {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    (remainingTargetFaces input (initialState input.data.boundaryCount)).card ≤
      if input.data.boundaryCount = 9 then 11 else 10 := by
  have hnodup : input.data.faces.toFinset.card = input.data.faces.length :=
    List.toFinset_card_of_nodup input.faces_nodup
  rw [remainingTargetFaces, initial_selectedTargetFaces_empty]
  simp [hnodup]
  have hbudget := input.face_budget
  rcases input.families with h | h
  · simp [h.1]
    omega
  · simp [h.1]
    omega

theorem mem_selectedFacesByMask_iff (m : ℕ) (fs : List Face) (f : Face) :
    f ∈ selectedFacesByMask m fs ↔
      f ∈ fs ∧ faceIndex f ∈ bitIndices m faceUniverse.size := by
  simp [selectedFacesByMask]

theorem faceEdgeMask_at_faceIndex (f : Face)
    (hmem : f ∈ faceUniverse.toList) :
    (faceEdgeMasks[faceIndex f]?).getD 0 = faceEdgeMaskOfFace f := by
  exact faceEdgeMasks_mask_spec ⟨faceIndex f, faceIndex_lt_size f hmem⟩ f
    (faceUniverse_get?_faceIndex f hmem)

theorem faceVertexMask_at_faceIndex (f : Face)
    (hmem : f ∈ faceUniverse.toList) :
    (faceVertexMasks[faceIndex f]?).getD 0 = faceVertexMaskOfFace f := by
  exact faceVertexMasks_mask_spec ⟨faceIndex f, faceIndex_lt_size f hmem⟩ f
    (faceUniverse_get?_faceIndex f hmem)

theorem faceIndex_mem_edgeFaceMask (ke : Fin edgeUniverse.size) (e : Edge)
    (heget : edgeUniverse[ke.val]? = some e) (f : Face)
    (hfmem : f ∈ faceUniverse.toList) (hef : e ∈ faceEdges f) :
    faceIndex f ∈ bitIndices ((edgeFaceMasks[ke.val]?).getD 0)
      faceUniverse.size := by
  rw [bitIndices_edgeFaceMasks_spec ke e heget]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (faceIndex_lt_size f hfmem), ?_⟩
  rw [faceUniverse_get?_faceIndex f hfmem]
  simp [hef]

theorem faceIndex_mem_edgeFaceMask_iff (ke : Fin edgeUniverse.size) (e : Edge)
    (heget : edgeUniverse[ke.val]? = some e) (f : Face)
    (hfmem : f ∈ faceUniverse.toList) :
    faceIndex f ∈ bitIndices ((edgeFaceMasks[ke.val]?).getD 0)
      faceUniverse.size ↔ e ∈ faceEdges f := by
  constructor
  · intro h
    rw [bitIndices_edgeFaceMasks_spec ke e heget] at h
    unfold faceIndicesOfEdge at h
    have ht := List.mem_filter.mp h
    have hgf := faceUniverse_get?_faceIndex f hfmem
    exact of_decide_eq_true (by simpa [hgf] using ht.2)
  · intro h
    exact faceIndex_mem_edgeFaceMask ke e heget f hfmem h

theorem edge_mem_faceEdgeMask_iff (kf : Fin faceUniverse.size) (f : Face)
    (hfget : faceUniverse[kf.val]? = some f) (ke : Fin edgeUniverse.size)
    (e : Edge) (heget : edgeUniverse[ke.val]? = some e) :
    ke.val ∈ bitIndices ((faceEdgeMasks[kf.val]?).getD 0)
      edgeUniverse.size ↔ e ∈ faceEdges f := by
  rw [bitIndices_faceEdgeMasks_spec kf f hfget]
  unfold edgeIndicesOfFace
  have ht : ke.val < edgeUniverse.size := by
    exact ke.isLt
  have heval : edgeUniverse[ke.val]'ht = e := by
    simpa using (getElem?_eq_some_iff.mp heget).choose_spec
  simp [List.mem_filter, ht, heval, decide_eq_true_eq]

theorem faceIndex_mem_faceMaskOfList (fs : List Face) (f : Face)
    (hf : f ∈ fs) (hsub : ∀ g ∈ fs, g ∈ faceUniverse.toList) :
    faceIndex f ∈ bitIndices (faceMaskOfList fs) faceUniverse.size := by
  rw [bitIndices_faceMaskOfList]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (faceIndex_lt_size f (hsub f hf)), ?_⟩
  rw [faceUniverse_get?_faceIndex f (hsub f hf)]
  simp [hf]

theorem face_mem_decodeFaces_of_index (m : ℕ) (f : Face)
    (hmem : f ∈ faceUniverse.toList)
    (hidx : faceIndex f ∈ bitIndices m faceUniverse.size) :
    f ∈ decodeFaces m := by
  unfold decodeFaces
  apply List.mem_filterMap.mpr
  exact ⟨faceIndex f, hidx, faceUniverse_get?_faceIndex f hmem⟩

theorem faceUniverse_sorted :
    (faceUniverse.toList).Pairwise
      (fun a b => compareFace a b ≠ .gt) := by
  native_decide

theorem weak_face_count_bound
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    (input.data.boundaryCount = 9 ∧ input.data.interiorCount = 2 ∧
      input.data.faces.length ≤ 11) ∨
    (input.data.boundaryCount = 10 ∧ input.data.interiorCount = 1 ∧
      input.data.faces.length ≤ 10) := by
  have hbudget := input.face_budget
  rcases input.families with h | h
  · left
    exact ⟨h.1, h.2, by omega⟩
  · right
    exact ⟨h.1, h.2, by omega⟩

def universeFilter (fs : List Face) : List Face :=
  faceUniverse.toList.filter (fun f => f ∈ fs)

theorem decodeFacesList_faceMaskOfList (fs : List Face) :
    decodeFacesList (faceMaskOfList fs) = universeFilter fs := by
  unfold decodeFacesList
  rw [bitIndices_faceMaskOfList, selectedIndices_eq_list]
  exact selectedIndicesList_filterMap faceUniverse.toList fs

theorem faceUniverse_nodup : faceUniverse.toList.Nodup := by
  native_decide

theorem universeFilter_mem_iff (fs : List Face)
    (hsub : ∀ f ∈ fs, f ∈ faceUniverse.toList) (f : Face) :
    f ∈ universeFilter fs ↔ f ∈ fs := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    have hu := hsub f h
    exact List.mem_filter.mpr ⟨hu, by simp [h]⟩

theorem compareFace_antisymm {a b : Face}
    (hab : compareFace a b ≠ .gt) (hba : compareFace b a ≠ .gt) : a = b := by
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  by_cases h₁ : a₁ = b₁
  · subst b₁
    by_cases h₂ : a₂ = b₂
    · subst b₂
      by_cases h₃ : a₃ = b₃
      · subst b₃
        rfl
      · rcases lt_or_gt_of_ne h₃ with hlt | hgt
        · exfalso
          apply hba
          simp [compareFace, Nat.compare_eq_gt.mpr hlt]
        · exfalso
          apply hab
          simp [compareFace, Nat.compare_eq_gt.mpr hgt]
    · rcases lt_or_gt_of_ne h₂ with hlt | hgt
      · exfalso
        apply hba
        simp [compareFace, Nat.compare_eq_gt.mpr hlt]
      · exfalso
        apply hab
        simp [compareFace, Nat.compare_eq_gt.mpr hgt]
  · rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · exfalso
      apply hba
      simp [compareFace, Nat.compare_eq_gt.mpr hlt]
    · exfalso
      apply hab
      simp [compareFace, Nat.compare_eq_gt.mpr hgt]

theorem universeFilter_eq_of_sorted (fs : List Face)
    (hsub : ∀ f ∈ fs, f ∈ faceUniverse.toList)
    (hnodup : fs.Nodup)
    (hsort : fs.Pairwise (fun a b => compareFace a b ≠ .gt)) :
    universeFilter fs = fs := by
  have hnd : (universeFilter fs).Nodup := faceUniverse_nodup.filter _
  have hp : List.Perm (universeFilter fs) fs := by
    apply (List.perm_ext_iff_of_nodup hnd hnodup).2
    intro f
    exact universeFilter_mem_iff fs hsub f
  exact List.Perm.eq_of_pairwise (fun a b _ _ => compareFace_antisymm)
    (faceUniverse_sorted.filter _) hsort hp

theorem universeFilter_candidate_eq :
    universeFilter Residual.ResidualGeometry.candidateCase.faces =
      Residual.ResidualGeometry.candidateCase.faces := by
  native_decide

/- The weak record is a finite incidence problem.  These two lemmas are the
  maximum principle used by the frontier adapter: a missing highest face
  exposes either an unfilled boundary edge or an internal edge with exactly
  one selected incident face. -/
def Needed11 (boundary : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Edge)
    (selected : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge) : Prop :=
  (e ∈ boundary ∧ DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet selected e = 0) ∨
  (e ∉ boundary ∧ DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet selected e = 1)

theorem boundaryEdge_iff_mem_boundaryEdges (B : ℕ) (e : Edge) :
    boundaryEdge B e = true ↔ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B := by
  have hcanon (a b : ℕ) :
      DiskCovering.N11.Lower.Classification.canonEdge a b = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge a b := by
    by_cases hab : a ≤ b <;>
      simp [DiskCovering.N11.Lower.Classification.canonEdge, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hab]
  unfold boundaryEdge DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges
  simp only [List.any_eq_true, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    have he' : e = DiskCovering.N11.Lower.Classification.canonEdge i ((i + 1) % B) :=
      of_decide_eq_true he
    exact ⟨i, hi, hcanon i ((i + 1) % B) ▸ he'.symm⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, decide_eq_true he.symm⟩

def frontierNeeded11 (B : ℕ) (S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (s : MaskState) : Prop :=
  ∀ i, i < edgeUniverse.size →
    (i ∈ bitIndices s.frontier edgeUniverse.size ↔
      ∃ e, edgeUniverse[i]? = some e ∧
        Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e)

theorem initial_frontierNeeded11 (B : ℕ)
    (_hB : B = 9 ∨ B = 10) :
    frontierNeeded11 B ∅ (initialState B) := by
  intro i hi
  have hbound : i ∈ bitIndices (boundaryMask B) edgeUniverse.size ↔
      i ∈ selectedBoundaryIndices B := by
    rw [bitIndices_boundaryMask]
  change i ∈ bitIndices (boundaryMask B) edgeUniverse.size ↔ _
  rw [hbound]
  have hget : edgeUniverse[i]? ≠ none := by
    simp [hi]
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hget
  have heq : edgeUniverse[i]'hi = e := by
    simpa using (getElem?_eq_some_iff.mp he).choose_spec
  have hsel : i ∈ selectedBoundaryIndices B ↔ boundaryEdge B e := by
    unfold selectedBoundaryIndices
    have hmem : edgeUniverse[i]? = some e := he
    simp [hi, heq]
  have hneed0 : Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) (∅ : Finset Face) e ↔
      e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B := by
    simp [Needed11, DiskCovering.N11.Lower.Classification.WeakCensus11.countAt, DiskCovering.N11.Lower.Classification.WeakCensus11.incident]
  rw [hsel]
  constructor
  · intro hb
    refine ⟨e, he, ?_⟩
    exact hneed0.mpr ((boundaryEdge_iff_mem_boundaryEdges B e).mp hb)
  · rintro ⟨e', he', hneed'⟩
    have heq' : e' = e :=
      (Option.some.inj (he.symm.trans he')).symm
    subst e'
    exact (boundaryEdge_iff_mem_boundaryEdges B e).mpr (hneed0.mp hneed')

theorem incident_mono11 {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hSQ : S ⊆ Q) (e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e ⊆
      DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
  intro f hf
  obtain ⟨hfS, hfe⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hSQ hfS, hfe⟩

theorem countAt_insert11 {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge} (hfS : f ∉ S) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet (insert f S) e =
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e +
        if e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f then 1 else 0 := by
  classical
  simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt, DiskCovering.N11.Lower.Classification.WeakCensus11.incident]
  by_cases hef : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f
  · rw [Finset.filter_insert]
    simp [hfS, hef]
  · rw [Finset.filter_insert]
    simp [hef]

theorem needed_insert11 {B : ℕ} {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (hSQ : S ⊆ Q) (hfQ : f ∈ Q) (hfS : f ∉ S)
    (hb : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 1)
    (hi : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 2) :
    Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) (insert f S) e ↔
      (Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e ∧
        e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) ∨
      (¬ Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e ∧
        e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) := by
  classical
  by_cases heb : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B
  · have hq := hb e heb
    by_cases hef : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f
    · have hstrict :
          DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e <
            DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨incident_mono11 hSQ e, ?_⟩
        intro heq
        have hf : f ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨hfQ, hef⟩
        exact hfS (Finset.mem_filter.mp hf).1
      have hcs : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 0 := by
        omega
      have hci := countAt_insert11 (e := e) hfS
      rw [ite_eq_left hef, hcs] at hci
      simp [Needed11, heb, hef, hcs, hci]
    · have hci := countAt_insert11 (e := e) hfS
      rw [ite_eq_right hef] at hci
      simp [Needed11, heb, hef, hci]
  · have hq := hi e heb
    by_cases hef : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f
    · have hstrict :
          DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e <
            DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨incident_mono11 hSQ e, ?_⟩
        intro heq
        have hf : f ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨hfQ, hef⟩
        exact hfS (Finset.mem_filter.mp hf).1
      have hcsle : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e ≤
          DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
        exact Finset.card_le_card (incident_mono11 hSQ e)
      have hci := countAt_insert11 (e := e) hfS
      rw [ite_eq_left hef] at hci
      rcases hq with hq | hq
      · omega
      · have hcs : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 0 ∨
            DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 1 := by
          omega
        rcases hcs with hcs | hcs <;>
          simp [Needed11, heb, hef, hci, hcs]
    · have hci := countAt_insert11 (e := e) hfS
      rw [ite_eq_right hef] at hci
      simp [Needed11, heb, hef, hci]
theorem missing_face_strict_count11 {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hSQ : S ⊆ Q) {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (hfQ : f ∈ Q) (hfS : f ∉ S)
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge} (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) :
    DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e <
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨incident_mono11 hSQ e, ?_⟩
  intro heq
  have hf : f ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨hfQ, he⟩
  exact hfS (Finset.mem_filter.mp hf).1

theorem no_frontier_eq11 {B : ℕ} {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hSQ : S ⊆ Q)
    (hb : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 1)
    (hi : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 2)
    (height : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → ℝ)
    (hexit : DiskCovering.N11.Lower.Classification.WeakCensus11.Escape DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
      (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) Q height)
    (hclosed : ∀ e, ¬ Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e) :
    S = Q := by
  classical
  by_contra hne
  have hmissing : (Q \ S).Nonempty := by
    by_contra hempty
    have he : Q \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hQS : Q ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp he
    exact hne (Finset.Subset.antisymm hSQ hQS)
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image (Q \ S) height hmissing
  obtain ⟨hfQ, hfS⟩ := Finset.mem_sdiff.mp hf
  obtain ⟨e, hef, hescape⟩ := hexit f hfQ
  have hlt := missing_face_strict_count11 hSQ hfQ hfS hef
  by_cases heb : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B
  · have hzero : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 0 := by
      rw [hb e heb] at hlt
      omega
    exact hclosed e (Or.inl ⟨heb, hzero⟩)
  · obtain ⟨g, hgQ, heg, hfg⟩ := hescape.resolve_left heb
    have hgS : g ∈ S := by
      by_contra hg
      have hle := hmax g (Finset.mem_sdiff.mpr ⟨hgQ, hg⟩)
      linarith
    have hpos : 0 < DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e :=
      Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hgS, heg⟩⟩
    have hone : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 1 := by
      rcases hi e heb with hz | ht <;> omega
    exact hclosed e (Or.inr ⟨heb, hone⟩)

theorem required_extension11 {B : ℕ} {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hSQ : S ⊆ Q)
    (hb : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 1)
    (hi : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 2)
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (he : Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e) :
    ∃ f ∈ Q, f ∉ S ∧ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f := by
  classical
  have hmono : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e ≤
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e :=
    Finset.card_le_card (incident_mono11 hSQ e)
  have hlt : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e <
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e := by
    rcases he with ⟨heb, hzero⟩ | ⟨heb, hone⟩
    · rw [hzero, hb e heb]
      omega
    · rcases hi e heb with hzero | htwo <;> omega
  by_contra hnone
  have hreverse :
      DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e ⊆
        DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
    intro f hf
    obtain ⟨hfQ, hfe⟩ := Finset.mem_filter.mp hf
    have hfS : f ∈ S := by
      by_contra hn
      exact hnone ⟨f, hfQ, hn, hfe⟩
    exact Finset.mem_filter.mpr ⟨hfS, hfe⟩
  have hh := Finset.card_le_card hreverse
  have hh' : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e ≤
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
    simpa only [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] using hh
  omega

noncomputable def neededEdgesFinset (B : ℕ) (S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Edge :=
  letI := Classical.decEq DiskCovering.N11.Lower.Classification.WeakCensus11.Edge
  letI := Classical.propDecidable
  edgeUniverse.toList.toFinset.filter
    (fun e => Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e)

theorem faceEdgeSet_card_le_three (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) :
    (DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f).card ≤ 3 := by
  unfold DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges
  exact (List.toFinset_card_le _).trans (by simp)

theorem neededEdgesFinset_card_le_three_remaining
    {B : ℕ} {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (hSQ : S ⊆ Q)
    (hb : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 1)
    (hi : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 2) :
    (neededEdgesFinset B S).card ≤ 3 * (Q \ S).card := by
  classical
  let R : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face := Q \ S
  have hsub : neededEdgesFinset B S ⊆ R.biUnion DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet := by
    intro e he
    have he' : e ∈ edgeUniverse.toList.toFinset.filter
        (fun e => Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e) := by
      simpa [neededEdgesFinset] using he
    have hneed : Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e := by
      exact (Finset.mem_filter.mp he').2
    obtain ⟨f, hfQ, hfS, hfe⟩ := required_extension11 hSQ hb hi hneed
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_sdiff.mpr ⟨hfQ, hfS⟩, hfe⟩
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_biUnion_le_card_mul R DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet 3
    (fun f hf => faceEdgeSet_card_le_three f)
  exact hcard.trans (by simpa [R, Nat.mul_comm] using hunion)

def edgeAt (i : ℕ) : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge :=
  (edgeUniverse[i]?).getD (0, 0)

theorem edgeAt_get (i : ℕ) (e : Edge) (he : edgeUniverse[i]? = some e) :
    edgeAt i = e := by
  simp [edgeAt, he]

theorem edgeAt_injective {i j : ℕ}
    (hi : i < edgeUniverse.size) (hj : j < edgeUniverse.size)
    (hij : edgeAt i = edgeAt j) : i = j := by
  apply edgeUniverse_get?_injective ⟨i, hi⟩ ⟨j, hj⟩
  have hgi : edgeUniverse[i]? = some (edgeAt i) := by
    simp [edgeAt, hi]
  have hgj : edgeUniverse[j]? = some (edgeAt j) := by
    simp [edgeAt, hj]
  exact hgi.trans ((congrArg some hij).trans hgj.symm)

def frontierEdgeSet (s : MaskState) : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Edge :=
  (bitIndices s.frontier 55).toFinset.image edgeAt

theorem frontierEdgeSet_card (s : MaskState) :
    (frontierEdgeSet s).card = popCount s.frontier 55 := by
  classical
  have hcardI : (bitIndices s.frontier 55).toFinset.card =
      (bitIndices s.frontier 55).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have hinj : Set.InjOn edgeAt (bitIndices s.frontier 55).toFinset := by
    intro i hi j hj hij
    have hiList : i ∈ bitIndices s.frontier 55 := by
      exact List.mem_toFinset.mp hi
    have hi' : i < edgeUniverse.size := by
      have h := List.mem_filter.mp hiList
      simpa [edgeUniverse_size] using h.1
    have hjList : j ∈ bitIndices s.frontier 55 := by
      exact List.mem_toFinset.mp hj
    have hj' : j < edgeUniverse.size := by
      have h := List.mem_filter.mp hjList
      simpa [edgeUniverse_size] using h.1
    exact edgeAt_injective hi' hj' hij
  unfold frontierEdgeSet
  rw [Finset.card_image_iff.mpr hinj, hcardI]
  rfl

theorem frontierEdgeSet_subset_needed
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hfrontier : frontierNeeded11 B S s) :
    frontierEdgeSet s ⊆ neededEdgesFinset B S := by
  classical
  intro e he
  rcases Finset.mem_image.mp he with ⟨i, hi, hEi⟩
  have hiList : i ∈ bitIndices s.frontier 55 := by simpa using hi
  have hiSize : i < edgeUniverse.size := by
    have h := List.mem_filter.mp hiList
    simpa [edgeUniverse_size] using h.1
  obtain ⟨e', he', hneed⟩ := (hfrontier i hiSize).mp (by
    simpa [edgeUniverse_size] using hiList)
  have hAt : edgeAt i = e' := edgeAt_get i e' he'
  have hlist : listGet? edgeUniverse.toList i = some e' := by
    rw [← list_toArray_get?_eq]
    simpa [Array.toArray_toList] using he'
  have hmem : e' ∈ edgeUniverse.toList := listGet?_mem _ _ _ hlist
  have hneed' : e' ∈ edgeUniverse.toList.filter
      (fun e => decide (Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hneed⟩
  have hfin : e' ∈ neededEdgesFinset B S := by
    simpa [neededEdgesFinset] using hneed'
  have heq : e = e' := hEi.symm.trans hAt
  simpa [heq] using hfin

theorem frontier_card_le_three_remaining
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hB : B = input.data.boundaryCount)
    (hfrontier : frontierNeeded11 B S s)
    (hSQ : S ⊆ input.data.faces.toFinset) :
    popCount s.frontier 55 ≤ 3 * (input.data.faces.toFinset \ S).card := by
  have hcard := Finset.card_le_card (frontierEdgeSet_subset_needed s hfrontier)
  have hneeded := neededEdgesFinset_card_le_three_remaining hSQ
    input.boundary_counts input.other_counts
  have hfront := frontierEdgeSet_card s
  rw [hfront] at hcard
  exact hcard.trans (by simpa [hB] using hneeded)

theorem compareFace_le_total (a b : Face) :
    compareFace a b ≠ .gt ∨ compareFace b a ≠ .gt := by
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  by_cases h₁ : a₁ < b₁
  · left
    simp [compareFace, Nat.compare_eq_ite_lt, h₁]
  by_cases h₂ : b₁ < a₁
  · right
    simp [compareFace, Nat.compare_eq_ite_lt, h₂]
  have h₁eq : a₁ = b₁ := by omega
  subst b₁
  by_cases h₃ : a₂ < b₂
  · left
    simp [compareFace, Nat.compare_eq_ite_lt, h₃]
  by_cases h₄ : b₂ < a₂
  · right
    simp [compareFace, Nat.compare_eq_ite_lt, h₄]
  have h₂eq : a₂ = b₂ := by omega
  subst b₂
  by_cases h₅ : a₃ < b₃
  · left
    simp [compareFace, Nat.compare_eq_ite_lt, h₅]
  by_cases h₆ : b₃ < a₃
  · right
    simp [compareFace, Nat.compare_eq_ite_lt, h₆]
  have h₃eq : a₃ = b₃ := by omega
  subst b₃
  exact Or.inl (by simp [compareFace])




def lexFaceLE (a b : Face) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)

theorem compareFace_le_iff_lex (a b : Face) :
    compareFace a b ≠ .gt ↔ lexFaceLE a b := by
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  by_cases h₁ : a₁ < b₁
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₁]
  by_cases h₂ : b₁ < a₁
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₁, h₂]
    omega
  have h₁eq : a₁ = b₁ := by omega
  subst b₁
  by_cases h₃ : a₂ < b₂
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₃]
  by_cases h₄ : b₂ < a₂
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₃, h₄]
    omega
  have h₂eq : a₂ = b₂ := by omega
  subst b₂
  by_cases h₅ : a₃ < b₃
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₅]
    omega
  by_cases h₆ : b₃ < a₃
  · simp [compareFace, lexFaceLE, Nat.compare_eq_ite_lt, h₅, h₆]
  have h₃eq : a₃ = b₃ := by omega
  subst b₃
  simp [compareFace, lexFaceLE]

theorem lexFaceLE_trans (a b c : Face) :
    lexFaceLE a b → lexFaceLE b c → lexFaceLE a c := by
  intro hab hbc
  rcases a with ⟨a₁, a₂, a₃⟩
  rcases b with ⟨b₁, b₂, b₃⟩
  rcases c with ⟨c₁, c₂, c₃⟩
  unfold lexFaceLE at *
  rcases hab with hab | ⟨hab, hab'⟩
  · rcases hbc with hbc | ⟨hbc, hbc'⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases hbc with hbc | ⟨hbc, hbc'⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, ?_⟩
      rcases hab' with hab' | ⟨hab', hab''⟩
      · rcases hbc' with hbc' | ⟨hbc', hbc''⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases hbc' with hbc' | ⟨hbc', hbc''⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩

theorem weak_faces_sorted
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    input.data.faces.Pairwise (fun a b => compareFace a b ≠ .gt) := by
  rw [input.faces_canonical]
  unfold DiskCovering.N11.Lower.Classification.WeakCensus11.canonicalFaces
  have htrans : ∀ (a b c : Face),
      DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE a b = true → DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE b c = true →
      DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE a c = true := by
    intro a b c hab hbc
    have hab' : compareFace a b ≠ .gt := by
      exact of_decide_eq_true hab
    have hbc' : compareFace b c ≠ .gt := by
      exact of_decide_eq_true hbc
    have hac := lexFaceLE_trans a b c
      ((compareFace_le_iff_lex a b).mp hab')
      ((compareFace_le_iff_lex b c).mp hbc')
    exact decide_eq_true ((compareFace_le_iff_lex a c).mpr hac)
  have htotal : ∀ (a b : Face),
      (DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE a b || DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE b a) = true := by
    intro a b
    simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.faceLE, Bool.or_eq_true]
    rcases compareFace_le_total a b with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  have hs := List.pairwise_mergeSort htrans htotal
    (input.data.faces.map
      (fun f => DiskCovering.N11.Lower.Classification.WeakCensus11.orderedFace f.1 f.2.1 f.2.2))
  exact hs.imp (by
    intro a b h
    exact of_decide_eq_true h)

theorem weak_universeFilter_eq
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    universeFilter input.data.faces = input.data.faces := by
  exact universeFilter_eq_of_sorted input.data.faces
    (weak_faces_subset_universe input) input.faces_nodup
    (weak_faces_sorted input)

theorem weak_faceMask_decode
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    decodeFaces (faceMaskOfList input.data.faces) = input.data.faces := by
  rw [decodeFaces_eq_decodeFacesList, decodeFacesList_faceMaskOfList,
    weak_universeFilter_eq]

theorem bitIndices_eq_natBitIndices (m width : ℕ) (hm : m < 2 ^ width) :
    bitIndices m width = Nat.bitIndices m := by
  have hnd₁ : (bitIndices m width).Nodup := by
    exact (List.nodup_range.filter _)
  have hnd₂ : Nat.bitIndices m |>.Nodup := Nat.bitIndices_nodup
  have hp : List.Perm (bitIndices m width) (Nat.bitIndices m) := by
    apply (List.perm_ext_iff_of_nodup hnd₁ hnd₂).2
    intro i
    constructor
    · intro hi
      have hi' := List.mem_filter.mp hi
      exact Nat.mem_bitIndices.mpr hi'.2
    · intro hi
      have hbit : Nat.testBit m i = true := Nat.mem_bitIndices.mp hi
      have hpow : 2 ^ i ≤ m := Nat.two_pow_le_of_mem_bitIndices hi
      have hlt : i < width := by
        by_contra hnot
        have hwi : width ≤ i := Nat.le_of_not_gt hnot
        have hpow' : 2 ^ width ≤ 2 ^ i := Nat.pow_le_pow_right Nat.zero_lt_two hwi
        omega
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hbit⟩
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega)
    ((List.pairwise_lt_range).filter _) Nat.bitIndices_sorted.pairwise hp

theorem mem_bitIndices_xor (a b width i : ℕ) :
    i ∈ bitIndices (Nat.xor a b) width ↔
      ((i ∈ bitIndices a width) ∧ i ∉ bitIndices b width) ∨
      (i ∉ bitIndices a width ∧ i ∈ bitIndices b width) := by
  simp only [bitIndices, List.mem_filter]
  by_cases hlt : i < width <;>
    by_cases ha : Nat.testBit a i = true <;>
      by_cases hb : Nat.testBit b i = true <;> simp [hlt, ha, hb]

theorem mem_bitIndices_land (a b width i : ℕ) :
    i ∈ bitIndices (Nat.land a b) width ↔
      i ∈ bitIndices a width ∧ i ∈ bitIndices b width := by
  simp only [bitIndices, List.mem_filter]
  by_cases hlt : i < width <;>
    by_cases ha : Nat.testBit a i = true <;>
      by_cases hb : Nat.testBit b i = true <;> simp [hlt, ha, hb]

theorem mem_bitIndices_lor (a b width i : ℕ) :
    i ∈ bitIndices (Nat.lor a b) width ↔
      i ∈ bitIndices a width ∨ i ∈ bitIndices b width := by
  simp only [bitIndices, List.mem_filter]
  by_cases hlt : i < width <;>
    by_cases ha : Nat.testBit a i = true <;>
      by_cases hb : Nat.testBit b i = true <;> simp [hlt, ha, hb]

theorem mem_bitIndices_foldl_lor (xs : List ℕ) (mask : ℕ → ℕ)
    (width i : ℕ) :
    i ∈ bitIndices
        (xs.foldl (fun m k => Nat.lor m (mask k)) 0) width ↔
      ∃ k ∈ xs, i ∈ bitIndices (mask k) width := by
  have haux : ∀ (ys : List ℕ) (acc : ℕ),
      i ∈ bitIndices (ys.foldl (fun m k => Nat.lor m (mask k)) acc) width ↔
        i ∈ bitIndices acc width ∨ ∃ k ∈ ys, i ∈ bitIndices (mask k) width := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, ih, mem_bitIndices_lor]
        simp only [List.mem_cons]
        constructor
        · intro h
          rcases h with h | h
          · rcases h with hacc | hx
            · exact Or.inl hacc
            · exact Or.inr ⟨x, Or.inl rfl, hx⟩
          · rcases h with ⟨k, hk, hkbit⟩
            exact Or.inr ⟨k, Or.inr hk, hkbit⟩
        · intro h
          rcases h with hacc | ⟨k, hk, hkbit⟩
          · exact Or.inl (Or.inl hacc)
          · rcases hk with rfl | hk
            · exact Or.inl (Or.inr hkbit)
            · exact Or.inr ⟨k, hk, hkbit⟩
  have hzero : i ∉ bitIndices 0 width := by simp [bitIndices]
  simpa [hzero] using haux xs 0

def closedEdgeMask (s : MaskState) (f : ℕ) : ℕ :=
  Nat.land s.frontier ((faceEdgeMasks[f]?).getD 0)

def forbiddenFaceMask (s : MaskState) (f : ℕ) : ℕ :=
  (bitIndices (closedEdgeMask s f) 55).foldl (fun m e =>
    Nat.lor m ((edgeFaceMasks[e]?).getD 0)) 0

theorem mem_forbiddenFaceMask (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (forbiddenFaceMask s f) 165 ↔
      ∃ e ∈ bitIndices (closedEdgeMask s f) 55,
        i ∈ bitIndices ((edgeFaceMasks[e]?).getD 0) 165 := by
  unfold forbiddenFaceMask
  exact mem_bitIndices_foldl_lor _ (fun e =>
    (edgeFaceMasks[e]?).getD 0) 165 i

theorem bitIndices_fullMask165 :
    bitIndices (2 ^ 165 - 1) 165 = List.range 165 := by
  native_decide

theorem mem_bitIndices_fullMask_xor (m i : ℕ) :
    i ∈ bitIndices (Nat.xor (2 ^ 165 - 1) m) 165 ↔
      i < 165 ∧ i ∉ bitIndices m 165 := by
  rw [mem_bitIndices_xor, bitIndices_fullMask165]
  constructor
  · rintro (⟨hfull, hnot⟩ | ⟨hnotfull, hm⟩)
    · exact ⟨List.mem_range.mp hfull, hnot⟩
    · exact False.elim (hnotfull (List.mem_filter.mp hm).1)
  · intro h
    exact Or.inl ⟨List.mem_range.mpr h.1, h.2⟩

theorem initialState_available_faceIndex (B : ℕ) (f : Face)
    (hmem : f ∈ faceUniverse.toList) :
    faceIndex f ∈ bitIndices (initialState B).available 165 := by
  change faceIndex f ∈ bitIndices (2 ^ 165 - 1) 165
  rw [bitIndices_fullMask165]
  exact List.mem_range.mpr (faceIndex_lt_size f hmem)

theorem advance_frontier_mem (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (advance s f).frontier 55 ↔
      ((i ∈ bitIndices s.frontier 55) ∧
        i ∉ bitIndices ((faceEdgeMasks[f]?).getD 0) 55) ∨
      (i ∉ bitIndices s.frontier 55 ∧
        i ∈ bitIndices ((faceEdgeMasks[f]?).getD 0) 55) := by
  change i ∈ bitIndices
      (Nat.xor s.frontier ((faceEdgeMasks[f]?).getD 0)) 55 ↔ _
  exact mem_bitIndices_xor _ _ _ _

theorem chooseAux_sound
    (available : ℕ) (P : ℕ → Prop) :
    ∀ (es : List ℕ) (best : Option ℕ),
      (∀ m, best = some m → ∀ i ∈ bitIndices m 165, P i) →
      (∀ e ∈ es, ∀ i ∈ bitIndices
        (Nat.land available ((edgeFaceMasks[e]?).getD 0)) 165, P i) →
      ∀ i ∈ bitIndices (chooseAux available es best) 165, P i := by
  intro es
  induction es with
  | nil =>
      intro best hbest hall i hi
      cases best with
      | none =>
          have : False := by simp [chooseAux, bitIndices] at hi
          exact this.elim
      | some m => simpa [chooseAux] using hbest m rfl i hi
  | cons e es ih =>
      intro best hbest hall i hi
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old => if popCount current 165 < popCount old 165 then current else old
      have hdef : chooseAux available (e :: es) best =
          if popCount chosen 165 ≤ 1 then chosen
          else chooseAux available es (some chosen) := by
        rfl
      have hcurrent : ∀ j ∈ bitIndices current 165, P j := by
        intro j hj
        exact hall e (by simp) j hj
      have hchosen : ∀ j ∈ bitIndices chosen 165, P j := by
        cases best with
        | none => simpa [chosen] using hcurrent
        | some old =>
            by_cases hlt : popCount current 165 < popCount old 165
            · simpa [chosen, hlt] using hcurrent
            · simpa [chosen, hlt] using hbest old rfl
      by_cases hstop : popCount chosen 165 ≤ 1
      · rw [hdef, ite_eq_left hstop] at hi
        exact hchosen i hi
      · rw [hdef, ite_eq_right hstop] at hi
        exact ih (best := some chosen)
          (fun m hm => by
            have hm' : m = chosen := (Option.some.inj hm).symm
            subst m
            exact hchosen)
          (fun e' he' => hall e' (by simp [he'])) i hi

theorem chooseAux_nonempty
    (available : ℕ) :
    ∀ (es : List ℕ) (best : Option ℕ),
      ((best = none ∧ es ≠ []) ∨ ∃ m, best = some m ∧
        ∃ i, i ∈ bitIndices m 165) →
      (∀ e ∈ es, ∃ i, i ∈ bitIndices
        (Nat.land available ((edgeFaceMasks[e]?).getD 0)) 165) →
      ∃ i, i ∈ bitIndices (chooseAux available es best) 165 := by
  intro es
  induction es with
  | nil =>
      intro best hnonempty hall
      cases best with
      | none =>
          rcases hnonempty with ⟨_, hne⟩ | ⟨m, hm, hnon⟩
          · exact (hne rfl).elim
          · cases hm
      | some m =>
          obtain ⟨m', hm', hnon⟩ := hnonempty.resolve_left (by simp)
          have hmval : m = m' := Option.some.inj hm'
          subst m'
          simpa [chooseAux] using hnon
  | cons e es ih =>
      intro best hnonempty hall
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old => if popCount current 165 < popCount old 165 then current else old
      have hdef : chooseAux available (e :: es) best =
          if popCount chosen 165 ≤ 1 then chosen
          else chooseAux available es (some chosen) := by
        rfl
      have hcurrent : ∃ i, i ∈ bitIndices current 165 :=
        hall e (by simp)
      have hchosen : ∃ i, i ∈ bitIndices chosen 165 := by
        cases best with
        | none => simpa [chosen] using hcurrent
        | some old =>
            by_cases hlt : popCount current 165 < popCount old 165
            · simpa [chosen, hlt] using hcurrent
            · obtain ⟨m, hm, hnon⟩ := hnonempty.resolve_left (by simp)
              have : old = m := Option.some.inj hm
              subst m
              simpa [chosen, hlt] using hnon
      by_cases hstop : popCount chosen 165 ≤ 1
      · rw [hdef, ite_eq_left hstop]
        exact hchosen
      · rw [hdef, ite_eq_right hstop]
        have hrest : ((some chosen = none ∧ es ≠ []) ∨
            ∃ m, some chosen = some m ∧
            ∃ i, i ∈ bitIndices m 165) := by
          cases es with
          | nil => exact Or.inr ⟨chosen, rfl, hchosen⟩
          | cons e' es' => exact Or.inr ⟨chosen, rfl, hchosen⟩
        exact ih (best := some chosen)
          hrest
          (fun e' he' => hall e' (by simp [he']))

theorem chooseAux_pred
    (available : ℕ) (P : ℕ → Prop) :
    ∀ (es : List ℕ) (best : Option ℕ),
      ((best = none ∧ es ≠ []) ∨ ∃ m, best = some m ∧
        ∃ i, i ∈ bitIndices m 165 ∧ P i) →
      (∀ e ∈ es, ∃ i, i ∈ bitIndices
        (Nat.land available ((edgeFaceMasks[e]?).getD 0)) 165 ∧ P i) →
      ∃ i, i ∈ bitIndices (chooseAux available es best) 165 ∧ P i := by
  intro es
  induction es with
  | nil =>
      intro best hnonempty hall
      cases best with
      | none =>
          rcases hnonempty with ⟨_, hne⟩ | ⟨m, hm, hnon⟩
          · exact (hne rfl).elim
          · cases hm
      | some m =>
          obtain ⟨m', hm', hnon⟩ := hnonempty.resolve_left (by simp)
          have hmval : m = m' := Option.some.inj hm'
          subst m'
          simpa [chooseAux] using hnon
  | cons e es ih =>
      intro best hnonempty hall
      let current := Nat.land available ((edgeFaceMasks[e]?).getD 0)
      let chosen := match best with
        | none => current
        | some old => if popCount current 165 < popCount old 165 then current else old
      have hdef : chooseAux available (e :: es) best =
          if popCount chosen 165 ≤ 1 then chosen
          else chooseAux available es (some chosen) := by
        rfl
      have hcurrent : ∃ i, i ∈ bitIndices current 165 ∧ P i :=
        hall e (by simp)
      have hchosen : ∃ i, i ∈ bitIndices chosen 165 ∧ P i := by
        cases best with
        | none => simpa [chosen] using hcurrent
        | some old =>
            by_cases hlt : popCount current 165 < popCount old 165
            · simpa [chosen, hlt] using hcurrent
            · obtain ⟨m, hm, hnon⟩ := hnonempty.resolve_left (by simp)
              have : old = m := Option.some.inj hm
              subst m
              simpa [chosen, hlt] using hnon
      by_cases hstop : popCount chosen 165 ≤ 1
      · rw [hdef, ite_eq_left hstop]
        exact hchosen
      · rw [hdef, ite_eq_right hstop]
        have hrest : ((some chosen = none ∧ es ≠ []) ∨
            ∃ m, some chosen = some m ∧
            ∃ i, i ∈ bitIndices m 165 ∧ P i) := by
          cases es with
          | nil => exact Or.inr ⟨chosen, rfl, hchosen⟩
          | cons e' es' => exact Or.inr ⟨chosen, rfl, hchosen⟩
        exact ih (best := some chosen)
          hrest
          (fun e' he' => hall e' (by simp [he']))

theorem currentMask_has_extension11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hB : B = input.data.boundaryCount)
    (hSQ : S ⊆ input.data.faces.toFinset)
    (havailable : ∀ g ∈ input.data.faces.toFinset, g ∉ S →
      faceIndex g ∈ bitIndices s.available faceUniverse.size)
    {i : ℕ} {e : Edge} (hi : i < edgeUniverse.size)
    (he : edgeUniverse[i]? = some e)
    (hneed : Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B) S e) :
    ∃ j, j ∈ bitIndices
        (Nat.land s.available ((edgeFaceMasks[i]?).getD 0)) 165 ∧
      ∃ f ∈ input.data.faces.toFinset, f ∉ S ∧ j = faceIndex f := by
  subst B
  obtain ⟨f, hfQ, hfS, hef⟩ := required_extension11 hSQ
    input.boundary_counts input.other_counts hneed
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hfUniverse := weak_faces_subset_universe input f hfList
  have hfaces : DiskCovering.N11.Lower.Classification.faceEdges f = DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    simp [DiskCovering.N11.Lower.Classification.faceEdges, DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges,
      DiskCovering.N11.Lower.Classification.canonEdge, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge]
  have hfaceMask : faceIndex f ∈ bitIndices
      ((edgeFaceMasks[i]?).getD 0) 165 := by
    exact faceIndex_mem_edgeFaceMask ⟨i, hi⟩ e he f hfUniverse
      (by simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet, hfaces] using hef)
  have havail := havailable f hfQ hfS
  refine ⟨faceIndex f, ?_, f, hfQ, hfS, rfl⟩
  exact (mem_bitIndices_land _ _ _ _).2 ⟨havail, hfaceMask⟩

theorem bitIndices_nonempty_of_ne_zero_lt
    {m width : ℕ} (hm : m ≠ 0) (hwidth : m < 2 ^ width) :
    ∃ i, i ∈ bitIndices m width := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hm
  have hlt : i < width := by
    by_contra hnot
    have hge : width ≤ i := Nat.le_of_not_gt hnot
    have hpow : 2 ^ i ≤ m := Nat.ge_two_pow_of_testBit hi
    have hpow' : 2 ^ width ≤ 2 ^ i :=
      Nat.pow_le_pow_right Nat.zero_lt_two hge
    omega
  refine ⟨i, ?_⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hi⟩

theorem candidates_progress11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hB : B = input.data.boundaryCount)
    (hfrontier : frontierNeeded11 B S s)
    (hfrontierBound : s.frontier < 2 ^ 55)
    (hfrontierNe : s.frontier ≠ 0)
    (hSQ : S ⊆ input.data.faces.toFinset)
    (havailable : ∀ g ∈ input.data.faces.toFinset, g ∉ S →
      faceIndex g ∈ bitIndices s.available faceUniverse.size) :
    ∃ j, j ∈ bitIndices (candidates s) 165 ∧
      ∃ f ∈ input.data.faces.toFinset, f ∉ S ∧ j = faceIndex f := by
  let P : ℕ → Prop := fun j =>
    ∃ f ∈ input.data.faces.toFinset, f ∉ S ∧ j = faceIndex f
  have hes : (bitIndices s.frontier 55) ≠ [] := by
    obtain ⟨i, hi⟩ := bitIndices_nonempty_of_ne_zero_lt
      hfrontierNe hfrontierBound
    intro hz
    rw [hz] at hi
    simp at hi
  have hall : ∀ i ∈ bitIndices s.frontier 55,
      ∃ j, j ∈ bitIndices
        (Nat.land s.available ((edgeFaceMasks[i]?).getD 0)) 165 ∧ P j := by
    intro i hi
    have hi' : i < edgeUniverse.size := by
      have := List.mem_filter.mp hi
      simpa [edgeUniverse_size] using this.1
    obtain ⟨e, he, hneed⟩ := (hfrontier i hi').mp (by
      simpa [edgeUniverse_size] using hi)
    exact currentMask_has_extension11 input s hB hSQ havailable hi' he hneed
  obtain ⟨j, hj, hP⟩ := chooseAux_pred s.available P
    (bitIndices s.frontier 55) none (Or.inl ⟨rfl, hes⟩) hall
  exact ⟨j, by simpa [candidates] using hj, hP⟩

theorem frontierNeeded11_advance
    {B : ℕ} {S Q : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face}
    (s : MaskState) (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (chosen : ℕ)
    (hfrontier : frontierNeeded11 B S s)
    (hchosen : chosen = faceIndex f)
    (hfmem : f ∈ faceUniverse.toList)
    (hSQ : S ⊆ Q) (hfQ : f ∈ Q) (hfS : f ∉ S)
    (hb : ∀ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B,
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 1)
    (hi : ∀ e, e ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges B →
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 0 ∨
      DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet Q e = 2) :
    frontierNeeded11 B (insert f S) (advance s chosen) := by
  subst chosen
  intro i hilt
  have hfront := hfrontier i hilt
  have hxor : i ∈ bitIndices (advance s (faceIndex f)).frontier edgeUniverse.size ↔
      ((i ∈ bitIndices s.frontier edgeUniverse.size) ∧
        i ∉ bitIndices ((faceEdgeMasks[faceIndex f]?).getD 0) edgeUniverse.size) ∨
      (i ∉ bitIndices s.frontier edgeUniverse.size ∧
        i ∈ bitIndices ((faceEdgeMasks[faceIndex f]?).getD 0) edgeUniverse.size) := by
    rw [edgeUniverse_size]
    exact advance_frontier_mem s (faceIndex f) i
  rw [hxor, hfront]
  have hget : edgeUniverse[i]? ≠ none := by
    simp [hilt]
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hget
  have hfaces : DiskCovering.N11.Lower.Classification.faceEdges f = DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    simp [DiskCovering.N11.Lower.Classification.faceEdges, DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges,
      DiskCovering.N11.Lower.Classification.canonEdge, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge]
  have hface : i ∈ bitIndices ((faceEdgeMasks[faceIndex f]?).getD 0)
        edgeUniverse.size ↔ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    have hspec := bitIndices_faceEdgeMasks_spec
      ⟨faceIndex f, faceIndex_lt_size f hfmem⟩ f
      (faceUniverse_get?_faceIndex f hfmem)
    rw [hspec]
    unfold edgeIndicesOfFace
    have hmem : i < edgeUniverse.size := hilt
    have heq : edgeUniverse[i]'hmem = e := by
      simpa using (getElem?_eq_some_iff.mp he).choose_spec
    simpa [List.mem_filter, hmem, he, heq, decide_eq_true_eq] using
      (show e ∈ DiskCovering.N11.Lower.Classification.faceEdges f ↔ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f from by
        rw [hfaces])
  have hneeded := needed_insert11 (e := e) hSQ hfQ hfS hb hi
  have hface' : i ∈ bitIndices ((faceEdgeMasks[faceIndex f]?).getD 0)
        edgeUniverse.size ↔ e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f := by
    rw [hface]
    simp [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet]
  simpa [he, hface'] using hneeded.symm

theorem candidates_progress_frontier11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hB : B = input.data.boundaryCount)
    (hfrontier : frontierNeeded11 B S s)
    (hfrontierBound : s.frontier < 2 ^ 55)
    (hfrontierNe : s.frontier ≠ 0)
    (hSQ : S ⊆ input.data.faces.toFinset)
    (havailable : ∀ g ∈ input.data.faces.toFinset, g ∉ S →
      faceIndex g ∈ bitIndices s.available faceUniverse.size) :
    ∃ j, j ∈ bitIndices (candidates s) 165 ∧
      ∃ f ∈ input.data.faces.toFinset, f ∉ S ∧ j = faceIndex f ∧
        frontierNeeded11 B (insert f S) (advance s j) := by
  subst B
  obtain ⟨j, hj, f, hfQ, hfS, hjf⟩ := candidates_progress11 input s rfl
    hfrontier hfrontierBound hfrontierNe hSQ havailable
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hfU := weak_faces_subset_universe input f hfList
  have hfront' := frontierNeeded11_advance s f j hfrontier hjf hfU
    hSQ hfQ hfS input.boundary_counts input.other_counts
  exact ⟨j, hj, f, hfQ, hfS, hjf, hfront'⟩

theorem initialState_frontier_lt (B : ℕ)
    (hB : B = 9 ∨ B = 10) : (initialState B).frontier < 2 ^ 55 := by
  change boundaryMask B < 2 ^ 55
  rcases hB with rfl | rfl <;> native_decide

theorem initial_available_targets11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    ∀ g ∈ input.data.faces.toFinset,
      g ∉ selectedTargetFaces input (initialState input.data.boundaryCount) →
      faceIndex g ∈ bitIndices (initialState input.data.boundaryCount).available
        faceUniverse.size := by
  intro g hg hnot
  have hgl : g ∈ input.data.faces := by simpa using hg
  exact initialState_available_faceIndex input.data.boundaryCount g
    (weak_faces_subset_universe input g hgl)

theorem weak_realization_transport_candidate {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (hdata : input.data = Residual.ResidualGeometry.candidateCase) :
    ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization Residual.ResidualGeometry.candidateCase θ z ρ := by
  refine ⟨input.angles, input.nodePoint, ?_⟩
  simpa [hdata] using input.realization

theorem weak_realization_transport_actual {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (k : Fin 54)
    (hdata : input.data = Residual.ResidualGeometry.actualCases k) :
    ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization (Residual.ResidualGeometry.actualCases k) θ z ρ := by
  refine ⟨input.angles, input.nodePoint, ?_⟩
  simpa [hdata] using input.realization

theorem acceptMask_true_unpack
    (B I : ℕ) (rows : Array CensusState11)
    (buckets : Array (List (ℕ × ℕ))) (selected : ℕ)
    (hcheck : acceptMask B I rows buckets selected = true) :
    ∃ code, code ∈ (buckets[selected % 4093]?).getD [] ∧
      code.1 = selected ∧ boundCodeCheck B I rows selected code.2 = true := by
  classical
  unfold acceptMask at hcheck
  have hany := (List.any_eq_true.mp hcheck)
  obtain ⟨code, hcode, hcodecheck⟩ := hany
  have hand := Bool.and_eq_true_iff.mp hcodecheck
  exact ⟨code, hcode, of_decide_eq_true hand.1, hand.2⟩

theorem boundCodeCheck_true_unpack
    (B I : ℕ) (rows : Array CensusState11) (selected code : ℕ)
    (hcheck : boundCodeCheck B I rows selected code = true) :
    ∃ row, rows[code / 64]? = some row ∧ row.boundaryCount = B ∧
      row.interiorCount = I ∧ (code % 64) / 4 < B ∧
      (transformState row ((code % 64) / 4) ((code / 2) % 2 == 1)
        (code % 2 == 1)).faces = decodeFaces selected := by
  classical
  unfold boundCodeCheck at hcheck
  split at hcheck
  · simp at hcheck
  · rename_i row hrow
    have hparts := Bool.and_eq_true_iff.mp hcheck
    have hleft := Bool.and_eq_true_iff.mp hparts.1
    have hdec := of_decide_eq_true hleft.1
    have hface := of_decide_eq_true hparts.2
    exact ⟨row, hrow, hdec.1, hdec.2.1, hdec.2.2, hface⟩

theorem advance_available_mem (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (advance s f).available 165 ↔
      i ∈ bitIndices s.available 165 ∧
        i ∈ bitIndices (Nat.xor (2 ^ 165 - 1) (forbiddenFaceMask s f)) 165 := by
  change i ∈ bitIndices
      (Nat.land s.available
        (Nat.xor (2 ^ 165 - 1) (forbiddenFaceMask s f))) 165 ↔ _
  rw [mem_bitIndices_land]

theorem advance_available_exclusion (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (advance s f).available 165 ↔
      i ∈ bitIndices s.available 165 ∧ i < 165 ∧
        i ∉ bitIndices (forbiddenFaceMask s f) 165 := by
  change i ∈ bitIndices
      (Nat.land s.available
        (Nat.xor (2 ^ 165 - 1) (forbiddenFaceMask s f))) 165 ↔ _
  rw [mem_bitIndices_land, mem_bitIndices_fullMask_xor]

theorem closedEdgeMask_mem (s : MaskState) (f e : ℕ) :
    e ∈ bitIndices (closedEdgeMask s f) 55 ↔
      e ∈ bitIndices s.frontier 55 ∧
        e ∈ bitIndices ((faceEdgeMasks[f]?).getD 0) 55 := by
  exact mem_bitIndices_land _ _ _ _

theorem remaining_face_not_forbidden11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (f g : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (hB : B = input.data.boundaryCount)
    (hfrontier : frontierNeeded11 B S s)
    (hSQ : S ⊆ input.data.faces.toFinset)
    (hfQ : f ∈ input.data.faces.toFinset) (hfS : f ∉ S)
    (hgQ : g ∈ input.data.faces.toFinset) (hgS : g ∉ S)
    (hgf : g ≠ f)
    (hforbidden : faceIndex g ∈
      bitIndices (forbiddenFaceMask s (faceIndex f)) 165) : False := by
  subst B
  obtain ⟨i, hiClosed, hfaceG⟩ :=
    (mem_forbiddenFaceMask s (faceIndex f) (faceIndex g)).mp hforbidden
  have hclosed := (closedEdgeMask_mem s (faceIndex f) i).mp hiClosed
  have hiSize : i < edgeUniverse.size := by
    have hi' := List.mem_filter.mp hclosed.1
    simpa [edgeUniverse_size] using hi'.1
  obtain ⟨e, he, hneed⟩ := (hfrontier i hiSize).mp (by
    simpa [edgeUniverse_size] using hclosed.1)
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hgList : g ∈ input.data.faces := by simpa using hgQ
  have hfU := weak_faces_subset_universe input f hfList
  have hgU := weak_faces_subset_universe input g hgList
  have hfaceG' : faceIndex g ∈ bitIndices
      ((edgeFaceMasks[i]?).getD 0) faceUniverse.size := by
    simpa [faceUniverse_size] using hfaceG
  have hincG : e ∈ DiskCovering.N11.Lower.Classification.faceEdges g :=
    (faceIndex_mem_edgeFaceMask_iff ⟨i, hiSize⟩ e he g hgU).mp hfaceG'
  have hfaceF' : i ∈ bitIndices
      ((faceEdgeMasks[faceIndex f]?).getD 0) edgeUniverse.size := by
    simpa [edgeUniverse_size] using hclosed.2
  have hincF : e ∈ DiskCovering.N11.Lower.Classification.faceEdges f :=
    (edge_mem_faceEdgeMask_iff ⟨faceIndex f, faceIndex_lt_size f hfU⟩ f
      (faceUniverse_get?_faceIndex f hfU) ⟨i, hiSize⟩ e he).mp hfaceF'
  have hfaces : DiskCovering.N11.Lower.Classification.faceEdges f = DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    simp [DiskCovering.N11.Lower.Classification.faceEdges, DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges,
      DiskCovering.N11.Lower.Classification.canonEdge, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge]
  have hfacesG : DiskCovering.N11.Lower.Classification.faceEdges g = DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges g := by
    simp [DiskCovering.N11.Lower.Classification.faceEdges, DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges,
      DiskCovering.N11.Lower.Classification.canonEdge, DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge]
  have hincF' : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f := by
    simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet, hfaces] using hincF
  have hincG' : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet g := by
    simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet, hfacesG] using hincG
  have hfIncQ : f ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
      input.data.faces.toFinset e := Finset.mem_filter.mpr ⟨hfQ, hincF'⟩
  have hgIncQ : g ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
      input.data.faces.toFinset e := Finset.mem_filter.mpr ⟨hgQ, hincG'⟩
  by_cases heb : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges input.data.boundaryCount
  · have hq := input.boundary_counts e heb
    simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] at hq
    have hsub : insert f (insert g (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)) ⊆
        DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
          input.data.faces.toFinset e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hfIncQ
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hgIncQ
        · have hfalse : False := by simp at hx
          exact hfalse.elim
    have hcard := Finset.card_le_card hsub
    have hfg : f ≠ g := Ne.symm hgf
    have hcardfg : (insert f (insert g (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face))).card = 2 := by
      simp [hfg]
    rw [hcardfg] at hcard
    omega
  · have hq := input.other_counts e heb
    rcases hq with hzero | htwo
    · have hsub : insert f (insert g (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)) ⊆
          DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
            input.data.faces.toFinset e := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hfIncQ
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hgIncQ
          · have hfalse : False := by simp at hx
            exact hfalse.elim
      have hcard := Finset.card_le_card hsub
      have hfg : f ≠ g := Ne.symm hgf
      have hcardfg : (insert f (insert g (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face))).card = 2 := by
        simp [hfg]
      rw [hcardfg] at hcard
      simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] at hzero
      omega
    · have hcs : DiskCovering.N11.Lower.Classification.WeakCensus11.countAt DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e = 1 := by
        rcases hneed with hneed | hneed
        · exact False.elim (heb hneed.1)
        · exact hneed.2
      have hsub : insert f (insert g
          (DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e)) ⊆
          DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet
            input.data.faces.toFinset e := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hfIncQ
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hgIncQ
          · exact incident_mono11 hSQ e hx
      have hfnot : f ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
        intro h
        exact hfS (Finset.mem_filter.mp h).1
      have hgnot : g ∉ DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e := by
        intro h
        exact hgS (Finset.mem_filter.mp h).1
      have hcard := Finset.card_le_card hsub
      have hgnot' : g ∉ insert f
          (DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e) := by
        simp [hgf, hgnot]
      have hfnot' : f ∉ insert g
          (DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e) := by
        intro h
        rcases Finset.mem_insert.mp h with hfg | hS
        · exact (Ne.symm hgf) hfg
        · exact hfnot hS
      have hcard3 : (insert f (insert g
          (DiskCovering.N11.Lower.Classification.WeakCensus11.incident DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet S e))).card = 3 := by
        rw [Finset.card_insert_of_notMem hfnot']
        rw [Finset.card_insert_of_notMem hgnot]
        simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] using hcs
      rw [hcard3] at hcard
      simp only [DiskCovering.N11.Lower.Classification.WeakCensus11.countAt] at htwo
      omega

theorem remaining_face_available_advance11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {B : ℕ} {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (hB : B = input.data.boundaryCount)
    (hfrontier : frontierNeeded11 B S s)
    (hSQ : S ⊆ input.data.faces.toFinset)
    (hfQ : f ∈ input.data.faces.toFinset) (hfS : f ∉ S)
    (havailable : ∀ g ∈ input.data.faces.toFinset, g ∉ S →
      faceIndex g ∈ bitIndices s.available faceUniverse.size) :
    ∀ g ∈ input.data.faces.toFinset, g ∉ insert f S →
      faceIndex g ∈ bitIndices (advance s (faceIndex f)).available 165 := by
  intro g hgQ hgnot
  have hgS : g ∉ S := by
    intro hgs
    exact hgnot (Finset.mem_insert.mpr (Or.inr hgs))
  have hgu : g ∈ faceUniverse.toList := by
    have hgl : g ∈ input.data.faces := by simpa using hgQ
    exact weak_faces_subset_universe input g hgl
  have hidx : faceIndex g < 165 := by
    simpa [faceUniverse_size] using faceIndex_lt_size g hgu
  have hold := havailable g hgQ hgS
  have hnotforbidden : faceIndex g ∉
      bitIndices (forbiddenFaceMask s (faceIndex f)) 165 := by
    intro hforbidden
    exact remaining_face_not_forbidden11 input s f g hB hfrontier hSQ
      hfQ hfS hgQ hgS (by
        intro hfg
        exact hgnot (Finset.mem_insert.mpr (Or.inl hfg))) hforbidden
  rw [advance_available_exclusion]
  exact ⟨hold, hidx, hnotforbidden⟩

theorem faceIndex_mem_forbiddenFaceMask_of_incident
    (s : MaskState) (chosen e : ℕ) (edge : Edge)
    (heget : edgeUniverse[e]? = some edge)
    (g : Face) (hgmem : g ∈ faceUniverse.toList)
    (hinc : edge ∈ faceEdges g)
    (hclosed : e ∈ bitIndices (closedEdgeMask s chosen) 55) :
    faceIndex g ∈ bitIndices (forbiddenFaceMask s chosen) 165 := by
  rw [mem_forbiddenFaceMask]
  refine ⟨e, hclosed, ?_⟩
  have helt : e < edgeUniverse.size :=
    List.mem_range.mp (List.mem_filter.mp hclosed).1
  exact faceIndex_mem_edgeFaceMask ⟨e, helt⟩ edge heget g hgmem hinc

theorem advance_vertices_mem (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (advance s f).vertices 11 ↔
      i ∈ bitIndices s.vertices 11 ∨
        i ∈ bitIndices ((faceVertexMasks[f]?).getD 0) 11 := by
  change i ∈ bitIndices
      (Nat.lor s.vertices ((faceVertexMasks[f]?).getD 0)) 11 ↔ _
  exact mem_bitIndices_lor _ _ _ _

theorem mem_bitIndices_oneBit (f width i : ℕ) :
    i ∈ bitIndices (oneBit f) width ↔ i = f ∧ f < width := by
  simp [bitIndices, testBit_oneBit, and_comm]
  intro h
  subst i
  rfl

theorem popCount_le_width (m width : ℕ) : popCount m width ≤ width := by
  unfold popCount bitIndices
  simpa using (List.length_filter_le (Nat.testBit m) (List.range width))

theorem mem_decodeFaces_lor_oneBit (m f : ℕ) (g : Face)
    (hf : f < faceUniverse.size)
    (hget : faceUniverse[f]? = some g) :
    g ∈ decodeFaces (Nat.lor m (oneBit f)) ↔
      g ∈ decodeFaces m ∨ g = faceUniverse[f]?.getD g := by
  unfold decodeFaces
  simp only [List.mem_filterMap, mem_bitIndices_lor,
    mem_bitIndices_oneBit, hget, Option.getD_some]
  constructor
  · rintro ⟨i, hi, hgi⟩
    rcases hi with hi | ⟨rfl, _⟩
    · exact Or.inl ⟨i, hi, hgi⟩
    · exact Or.inr trivial
  · intro h
    rcases h with ⟨i, hi, hgi⟩ | _
    · exact ⟨i, Or.inl hi, hgi⟩
    · exact ⟨f, Or.inr ⟨rfl, hf⟩, hget⟩

theorem advance_selected_mem (s : MaskState) (f i : ℕ) :
    i ∈ bitIndices (advance s f).selected 165 ↔
      i ∈ bitIndices s.selected 165 ∨ (i = f ∧ f < 165) := by
  change i ∈ bitIndices (Nat.lor s.selected (oneBit f)) 165 ↔ _
  rw [mem_bitIndices_lor, mem_bitIndices_oneBit]

theorem mem_selectedFacesByMask_advance_iff
    (s : MaskState) (chosen : ℕ) (fs : List Face) (f : Face)
    (hf : f ∈ fs) :
    f ∈ selectedFacesByMask (advance s chosen).selected fs ↔
      f ∈ selectedFacesByMask s.selected fs ∨
        (faceIndex f = chosen ∧ chosen < 165) := by
  rw [mem_selectedFacesByMask_iff, mem_selectedFacesByMask_iff]
  rw [faceUniverse_size]
  rw [advance_selected_mem]
  constructor
  · rintro ⟨_, ha | hb⟩
    · exact Or.inl ⟨hf, ha⟩
    · exact Or.inr hb
  · rintro (⟨_, ha⟩ | hb)
    · exact ⟨hf, Or.inl ha⟩
    · exact ⟨hf, Or.inr hb⟩

theorem faceIndex_injective {f g : Face}
    (hf : f ∈ faceUniverse.toList) (hg : g ∈ faceUniverse.toList)
    (hidx : faceIndex f = faceIndex g) : f = g := by
  have hgetf := faceUniverse_get?_faceIndex f hf
  have hgetg := faceUniverse_get?_faceIndex g hg
  exact Option.some.inj (hgetf.symm.trans (hidx ▸ hgetg))

theorem selectedTargetFaces_advance_eq_insert {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (f : Face) (hf : f ∈ input.data.faces)
    (hnot : f ∉ selectedTargetFaces input s) :
    selectedTargetFaces input (advance s (faceIndex f)) =
      insert f (selectedTargetFaces input s) := by
  have hfU := weak_faces_subset_universe input f hf
  have hfidx : faceIndex f < 165 := by
    simpa [faceUniverse_size] using faceIndex_lt_size f hfU
  ext g
  by_cases hgl : g ∈ input.data.faces
  · have hmem := mem_selectedFacesByMask_advance_iff s (faceIndex f)
      input.data.faces g hgl
    have hgU := weak_faces_subset_universe input g hgl
    change g ∈ selectedFacesByMask (advance s (faceIndex f)).selected
        input.data.faces ↔
      g ∈ insert f (selectedFacesByMask s.selected input.data.faces)
    rw [hmem]
    constructor
    · rintro (hsel | ⟨hidx, _⟩)
      · exact Finset.mem_insert.mpr (Or.inr hsel)
      · have hEq : g = f := faceIndex_injective hgU hfU hidx
        exact Finset.mem_insert.mpr (Or.inl hEq)
    · intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hsel
      · exact Or.inr ⟨rfl, hfidx⟩
      · exact Or.inl hsel
  · have hgf : g ≠ f := by
      intro hgf
      subst g
      exact hgl hf
    simp [selectedTargetFaces, selectedFacesByMask, hgl, hgf]

theorem vertices_cover_advance11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hcover : ∀ g ∈ S, ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices s.vertices 11)
    (hfQ : f ∈ input.data.faces.toFinset) (_hfS : f ∉ S) :
    ∀ g ∈ insert f S, ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices (advance s (faceIndex f)).vertices 11 := by
  intro g hg v hvg
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hfU := weak_faces_subset_universe input f hfList
  have hfvalid := input.faces_valid f hfList
  have hstep : v ∈ bitIndices (advance s (faceIndex f)).vertices 11 ↔
      v ∈ bitIndices s.vertices 11 ∨ v ∈
        bitIndices ((faceVertexMasks[faceIndex f]?).getD 0) 11 := by
    exact advance_vertices_mem s (faceIndex f) v
  rcases Finset.mem_insert.mp hg with hgf | hgS
  · have hfmask : v ∈ bitIndices
        ((faceVertexMasks[faceIndex f]?).getD 0) 11 := by
      rw [bitIndices_faceVertexMasks_spec
        ⟨faceIndex f, faceIndex_lt_size f hfU⟩ f
        (faceUniverse_get?_faceIndex f hfU)
        (lt_trans hfvalid.1 (lt_trans hfvalid.2.1 hfvalid.2.2))
        (lt_trans hfvalid.2.1 hfvalid.2.2) hfvalid.2.2 hfvalid.1 hfvalid.2.1]
      have hvgf : v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices f := by simpa [hgf] using hvg
      simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices, DiskCovering.N11.Lower.Classification.faceVertices] using hvgf
    exact hstep.mpr (Or.inr hfmask)
  · exact hstep.mpr (Or.inl (hcover g hgS v hvg))

def missingVertexIndices (s : MaskState) : List ℕ :=
  (List.range 11).filter (fun v => !Nat.testBit s.vertices v)

theorem missingVertexIndices_partition (s : MaskState) :
    11 = popCount s.vertices 11 + (missingVertexIndices s).length := by
  have h := List.length_eq_length_filter_add (l := List.range 11)
    (Nat.testBit s.vertices)
  simpa [missingVertexIndices, popCount, bitIndices, Nat.add_comm] using h

theorem missingVertexIndices_nodup (s : MaskState) :
    (missingVertexIndices s).Nodup := by
  exact (List.nodup_range.filter _)

theorem missingVertexIndices_card_le_remaining11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (Q S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (_hSQ : S ⊆ Q) (hQ : Q = input.data.faces.toFinset)
    (hcover : ∀ g ∈ S, ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices s.vertices 11) :
    (missingVertexIndices s).length ≤ 3 * (Q \ S).card := by
  classical
  let R : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face := Q \ S
  let V : DiskCovering.N11.Lower.Classification.WeakCensus11.Face → Finset ℕ :=
    fun f => (DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices f).toFinset
  have hsub : (missingVertexIndices s).toFinset ⊆ R.biUnion V := by
    intro v hv
    have hvlist : v ∈ missingVertexIndices s := by simpa using hv
    have hvlt : v < 11 := by
      exact List.mem_range.mp (List.mem_filter.mp hvlist).1
    obtain ⟨f, hfQ, hvface⟩ := input.all_sites v hvlt
    have hfS : f ∉ S := by
      intro hfs
      have hbit := hcover f hfs v hvface
      have hnot : v ∉ bitIndices s.vertices 11 := by
        intro hbit'
        have htest : Nat.testBit s.vertices v = true :=
          (List.mem_filter.mp hbit').2
        have hmissing := (List.mem_filter.mp hvlist).2
        simp [htest] at hmissing
      exact hnot hbit
    have hfR : f ∈ R := by
      exact Finset.mem_sdiff.mpr ⟨by simpa [hQ] using hfQ, hfS⟩
    exact Finset.mem_biUnion.mpr ⟨f, hfR,
      by simpa [V, DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices] using hvface⟩
  have hcard := Finset.card_le_card hsub
  have hVcard : ∀ f, (V f).card ≤ 3 := by
    intro f
    exact (List.toFinset_card_le _).trans (by simp [DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices])
  have hunion := Finset.card_biUnion_le_card_mul R V 3 (by
    intro f hf
    exact hVcard f)
  have hlen : (missingVertexIndices s).toFinset.card =
      (missingVertexIndices s).length :=
    List.toFinset_card_of_nodup (missingVertexIndices_nodup s)
  rw [hlen] at hcard
  exact hcard.trans (by simpa [R, Nat.mul_comm] using hunion)

theorem vertices_budget11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (Q S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hSQ : S ⊆ Q) (hQ : Q = input.data.faces.toFinset)
    (hcover : ∀ g ∈ S, ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices s.vertices 11) :
    11 - popCount s.vertices 11 ≤ 3 * (Q \ S).card := by
  have hpart := missingVertexIndices_partition s
  have hmiss := missingVertexIndices_card_le_remaining11 input s Q S hSQ hQ hcover
  omega

theorem remainingTargetFaces_advance_subset {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (chosen : ℕ) :
    remainingTargetFaces input (advance s chosen) ⊆
      remainingTargetFaces input s := by
  intro g hg
  have hg' := Finset.mem_sdiff.mp hg
  refine Finset.mem_sdiff.mpr ⟨hg'.1, ?_⟩
  intro hselected
  have hglist : g ∈ input.data.faces := by simpa using hg'.1
  have hnew := (mem_selectedFacesByMask_advance_iff s chosen
    input.data.faces g hglist).mpr (Or.inl hselected)
  exact hg'.2 hnew

theorem mem_decodeFaces_lor_oneBit' (m f : ℕ) (g : Face)
    (hf : f < faceUniverse.size) :
    g ∈ decodeFaces (Nat.lor m (oneBit f)) ↔
      g ∈ decodeFaces m ∨ faceUniverse[f]? = some g := by
  unfold decodeFaces
  simp only [List.mem_filterMap, mem_bitIndices_lor,
    mem_bitIndices_oneBit]
  constructor
  · intro h
    rcases h with ⟨i, hi, hgi⟩
    rcases hi with hi | ⟨rfl, _⟩
    · exact Or.inl ⟨i, hi, hgi⟩
    · exact Or.inr hgi
  · rintro (⟨i, hi, hgi⟩ | hget)
    · exact ⟨i, Or.inl hi, hgi⟩
    · exact ⟨f, Or.inr ⟨rfl, hf⟩, hget⟩

theorem edgeUniverse_mem_of_faceEdge11
    (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hvalid : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 11)
    {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge} (he : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) :
    e ∈ edgeUniverse.toList := by
  have heList : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges f := by
    simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet] using he
  have he' : e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.1 f.2.1 ∨
      e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.1 f.2.2 ∨
      e = DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge f.2.1 f.2.2 := by
    simpa [DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdges] using heList
  rcases he' with he' | he' | he'
  · have h := edgeUniverse_mem_of_valid (f.1, f.2.1)
      (lt_trans hvalid.1 (lt_trans hvalid.2.1 hvalid.2.2))
      (lt_trans hvalid.2.1 hvalid.2.2) hvalid.1
    simpa [he', DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hvalid.1.le] using h
  · have h := edgeUniverse_mem_of_valid (f.1, f.2.2)
      (lt_trans hvalid.1 (lt_trans hvalid.2.1 hvalid.2.2))
      hvalid.2.2 (lt_trans hvalid.1 hvalid.2.1)
    simpa [he', DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge,
      (lt_trans hvalid.1 hvalid.2.1).le] using h
  · have h := edgeUniverse_mem_of_valid (f.2.1, f.2.2)
      (lt_trans hvalid.2.1 hvalid.2.2) hvalid.2.2 hvalid.2.1
    simpa [he', DiskCovering.N11.Lower.Classification.WeakCensus11.canonEdge, hvalid.2.1.le] using h

theorem frontier_zero_not_needed_on_face11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hfrontier : frontierNeeded11 input.data.boundaryCount S s)
    (hzero : s.frontier = 0)
    {f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face} {e : DiskCovering.N11.Lower.Classification.WeakCensus11.Edge}
    (hfQ : f ∈ input.data.faces.toFinset)
    (hef : e ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceEdgeSet f) :
    ¬ Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges input.data.boundaryCount) S e := by
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hfvalid := input.faces_valid f hfList
  have heU := edgeUniverse_mem_of_faceEdge11 f hfvalid hef
  have hi : edgeIndex e < edgeUniverse.size := edgeIndex_lt_size e heU
  have heget := edgeUniverse_get?_edgeIndex e heU
  intro hneed
  have hfront := (hfrontier (edgeIndex e) hi).mpr ⟨e, heget, hneed⟩
  have hzero' : edgeIndex e ∈ bitIndices 0 edgeUniverse.size := by
    simpa [hzero] using hfront
  have hfalse : False := by simp [bitIndices] at hzero'
  exact hfalse.elim

theorem frontier_zero_not_needed11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hfrontier : frontierNeeded11 input.data.boundaryCount S s)
    (hzero : s.frontier = 0)
    (hSQ : S ⊆ input.data.faces.toFinset) :
    ∀ e, ¬ Needed11 (DiskCovering.N11.Lower.Classification.WeakCensus11.boundaryEdges input.data.boundaryCount) S e := by
  intro e hneed
  obtain ⟨f, hfQ, _, hef⟩ := required_extension11 hSQ
    input.boundary_counts input.other_counts hneed
  exact frontier_zero_not_needed_on_face11 input s hfrontier hzero hfQ hef hneed

theorem selected_eq_of_frontier_zero11
    {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face} (s : MaskState)
    (hfrontier : frontierNeeded11 input.data.boundaryCount S s)
    (hzero : s.frontier = 0)
    (hSQ : S ⊆ input.data.faces.toFinset) :
    S = input.data.faces.toFinset := by
  exact no_frontier_eq11 hSQ input.boundary_counts input.other_counts
    input.height input.upward_exit
    (frontier_zero_not_needed11 input s hfrontier hzero hSQ)

structure Compatible11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (fuel : ℕ) (s : MaskState) : Prop where
  selected_subset : selectedTargetFaces input s ⊆ input.data.faces.toFinset
  selected_lt : s.selected < 2 ^ 165
  frontier : frontierNeeded11 input.data.boundaryCount
    (selectedTargetFaces input s) s
  available : ∀ g ∈ input.data.faces.toFinset,
    g ∉ selectedTargetFaces input s →
      faceIndex g ∈ bitIndices s.available faceUniverse.size
  remaining_bound :
    (input.data.faces.toFinset \ selectedTargetFaces input s).card ≤ fuel
  frontier_bound : popCount s.frontier 55 ≤ 3 * fuel
  vertices_bound : 11 - popCount s.vertices 11 ≤ 3 * fuel
  vertex_cover : ∀ g ∈ selectedTargetFaces input s,
    ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices s.vertices 11
  vertices_lt : s.vertices < 2 ^ 11
  frontier_lt : s.frontier < 2 ^ 55

theorem initial_compatible11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    Compatible11 input
      (if input.data.boundaryCount = 9 then 11 else 10)
      (initialState input.data.boundaryCount) := by
  have hfamily : input.data.boundaryCount = 9 ∨
      input.data.boundaryCount = 10 := by
    rcases input.families with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hsel : selectedTargetFaces input
      (initialState input.data.boundaryCount) = ∅ :=
    initial_selectedTargetFaces_empty input input.data.boundaryCount
  have hSQ : (∅ : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face) ⊆
      input.data.faces.toFinset := by simp
  have hremain := initial_remainingTargetFaces_card_le_fuel input
  have hfront := initial_frontierNeeded11 input.data.boundaryCount hfamily
  have havail := initial_available_targets11 input
  have hfrontlt := initialState_frontier_lt input.data.boundaryCount hfamily
  have hfrontcard := frontier_card_le_three_remaining input
    (initialState input.data.boundaryCount) rfl hfront hSQ
  have hvertexcard := vertices_budget11 input
    (initialState input.data.boundaryCount) input.data.faces.toFinset ∅ hSQ rfl
    (by simp)
  refine {
    selected_subset := selectedTargetFaces_subset input
      (initialState input.data.boundaryCount),
    selected_lt := by simp [initialState],
    frontier := ?_, available := ?_, remaining_bound := ?_,
    frontier_bound := ?_, vertices_bound := ?_, vertex_cover := ?_,
    vertices_lt := by simp [initialState],
    frontier_lt := hfrontlt }
  · simpa [hsel] using hfront
  · intro g hg hgnot
    exact havail g hg (by simp [hsel])
  · have hremain' :
        (input.data.faces.toFinset \ selectedTargetFaces input
          (initialState input.data.boundaryCount)).card ≤
          (if input.data.boundaryCount = 9 then 11 else 10) := by
      simpa [remainingTargetFaces] using hremain
    exact hremain'
  · have hqcard : input.data.faces.toFinset.card ≤
        (if input.data.boundaryCount = 9 then 11 else 10) := by
      simpa [remainingTargetFaces, hsel] using hremain
    have hfc : popCount (initialState input.data.boundaryCount).frontier 55 ≤
        3 * input.data.faces.toFinset.card := by
      simpa [hsel] using hfrontcard
    omega
  · have hqcard : input.data.faces.toFinset.card ≤
        (if input.data.boundaryCount = 9 then 11 else 10) := by
      simpa [remainingTargetFaces, hsel] using hremain
    have hvc : 11 - popCount (initialState input.data.boundaryCount).vertices 11 ≤
        3 * input.data.faces.toFinset.card := by
      simpa [hsel] using hvertexcard
    omega
  · intro g hg
    rw [hsel] at hg
    have hfalse : False := by simp at hg
    exact hfalse.elim

theorem compatible_advance11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {fuel : ℕ} {s : MaskState} (hc : Compatible11 input (fuel + 1) s)
    (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hfQ : f ∈ input.data.faces.toFinset)
    (hfS : f ∉ selectedTargetFaces input s) :
    Compatible11 input fuel (advance s (faceIndex f)) := by
  have hfList : f ∈ input.data.faces := by simpa using hfQ
  have hfU := weak_faces_subset_universe input f hfList
  have hfidx : faceIndex f < 165 := by
    simpa [faceUniverse_size] using faceIndex_lt_size f hfU
  have hfront' := frontierNeeded11_advance s f (faceIndex f) hc.frontier
    rfl hfU hc.selected_subset hfQ hfS input.boundary_counts input.other_counts
  have hsel := selectedTargetFaces_advance_eq_insert input s f hfList hfS
  have hsubset' : insert f (selectedTargetFaces input s) ⊆
      input.data.faces.toFinset := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgS
    · exact hfQ
    · exact hc.selected_subset hgS
  have havail' := remaining_face_available_advance11 input s f rfl hc.frontier
    hc.selected_subset hfQ hfS hc.available
  have hcover' := vertices_cover_advance11 input s
    (selectedTargetFaces input s) f hc.vertex_cover hfQ hfS
  have hremcard := remainingTargetFaces_card input
    (advance s (faceIndex f))
  have holdcard := remainingTargetFaces_card input s
  rw [hsel, Finset.card_insert_of_notMem hfS] at hremcard
  simp only [remainingTargetFaces] at hremcard holdcard
  have hcardinsert :
      (insert f (selectedTargetFaces input s)).card =
        (selectedTargetFaces input s).card + 1 :=
    Finset.card_insert_of_notMem hfS
  have hrem' :
      (input.data.faces.toFinset \ selectedTargetFaces input
        (advance s (faceIndex f))).card ≤ fuel := by
    have hdecr :
        (input.data.faces.toFinset \ selectedTargetFaces input
          (advance s (faceIndex f))).card =
          (input.data.faces.toFinset \ selectedTargetFaces input s).card - 1 := by
      calc
        _ = input.data.faces.toFinset.card -
            ((selectedTargetFaces input s).card + 1) := hremcard
        _ = input.data.faces.toFinset.card -
            (insert f (selectedTargetFaces input s)).card := by
              rw [hcardinsert]
        _ = (input.data.faces.toFinset \ selectedTargetFaces input s).card - 1 := by
              rw [hcardinsert]
              omega
    have holdle :
        (input.data.faces.toFinset \ selectedTargetFaces input s).card ≤ fuel + 1 :=
      hc.remaining_bound
    rw [hdecr]
    omega
  have hfrontcard := frontier_card_le_three_remaining input
    (advance s (faceIndex f)) rfl hfront' hsubset'
  have hvertexcard := vertices_budget11 input
    (advance s (faceIndex f)) input.data.faces.toFinset
    (insert f (selectedTargetFaces input s)) hsubset' rfl hcover'
  have hfrontcard' :
      popCount (advance s (faceIndex f)).frontier 55 ≤
        3 * (input.data.faces.toFinset \ selectedTargetFaces input
          (advance s (faceIndex f))).card := by
    simpa [hsel] using hfrontcard
  have hvertexcard' :
      11 - popCount (advance s (faceIndex f)).vertices 11 ≤
        3 * (input.data.faces.toFinset \ selectedTargetFaces input
          (advance s (faceIndex f))).card := by
    simpa [hsel] using hvertexcard
  have hmasklt := faceEdgeMasks_lt_two_pow ⟨faceIndex f, hfidx⟩
  have hfrontlt : (advance s (faceIndex f)).frontier < 2 ^ 55 := by
    change Nat.xor s.frontier ((faceEdgeMasks[faceIndex f]?).getD 0) < 2 ^ 55
    simpa [edgeUniverse_size] using
      (Nat.xor_lt_two_pow hc.frontier_lt (by simpa [edgeUniverse_size] using hmasklt))
  refine {
    selected_subset := selectedTargetFaces_subset input (advance s (faceIndex f)),
    selected_lt := ?_,
    frontier := ?_, available := ?_, remaining_bound := hrem',
    frontier_bound := ?_, vertices_bound := ?_, vertex_cover := ?_,
    vertices_lt := ?_,
    frontier_lt := hfrontlt }
  · change Nat.lor s.selected (oneBit (faceIndex f)) < 2 ^ 165
    apply Nat.or_lt_two_pow hc.selected_lt
    have hfidx' : faceIndex f < faceUniverse.size := by
      simpa [faceUniverse_size] using hfidx
    have hpow : 2 ^ faceIndex f < 2 ^ 165 := by
      exact Nat.pow_lt_pow_right (by decide) hfidx'
    simpa [oneBit, Nat.shiftLeft_eq] using hpow
  · simpa [hsel] using hfront'
  · intro g hg hgnot
    exact havail' g hg (by simpa [hsel] using hgnot)
  · omega
  · omega
  · intro g hg v hvg
    have hg' : g ∈ insert f (selectedTargetFaces input s) := by
      simpa [hsel] using hg
    exact hcover' g hg' v hvg
  · change Nat.lor s.vertices ((faceVertexMasks[faceIndex f]?).getD 0) < 2 ^ 11
    exact Nat.or_lt_two_pow hc.vertices_lt
      (by simpa using (faceVertexMasks_lt_two_pow ⟨faceIndex f, hfidx⟩))

theorem vertices_full_of_all_sites11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (S : Finset DiskCovering.N11.Lower.Classification.WeakCensus11.Face)
    (hQsubset : input.data.faces.toFinset ⊆ S)
    (hcover : ∀ g ∈ S, ∀ v ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.faceVertices g,
      v ∈ bitIndices s.vertices 11)
    (hvertices_lt : s.vertices < 2 ^ 11) :
    s.vertices = 2 ^ 11 - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · obtain ⟨f, hf, hv⟩ := input.all_sites i hi
    have hfS : f ∈ S := hQsubset (by simpa using hf)
    have hbit := hcover f hfS i hv
    have htest : Nat.testBit s.vertices i = true :=
      (List.mem_filter.mp hbit).2
    have hright : Nat.testBit (2 ^ 11 - 1) i = true := by
      have hright' := Nat.testBit_two_pow_sub_one (n := 11) (i := i)
      simpa [hi] using hright'
    exact htest.trans hright.symm
  · have hi' : 11 ≤ i := Nat.le_of_not_gt hi
    have hpow : 2 ^ 11 ≤ 2 ^ i :=
      Nat.pow_le_pow_right Nat.zero_lt_two hi'
    have hlt : s.vertices < 2 ^ i := lt_of_lt_of_le hvertices_lt hpow
    have hfalse : Nat.testBit s.vertices i = false :=
      Nat.testBit_eq_false_of_lt hlt
    have hright : Nat.testBit (2 ^ 11 - 1) i = false := by
      have hright' := Nat.testBit_two_pow_sub_one (n := 11) (i := i)
      simpa [hi] using hright'
    exact hfalse.trans hright.symm

theorem compatible_progress11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {fuel : ℕ} {s : MaskState} (hc : Compatible11 input (fuel + 1) s)
    (hfrontierNe : s.frontier ≠ 0) :
    ∃ f, f ∈ bitIndices (candidates s) 165 ∧
      Compatible11 input fuel (advance s f) := by
  obtain ⟨j, hj, f, hfQ, hfS, hjf, _⟩ :=
    candidates_progress_frontier11 input s rfl hc.frontier
      hc.frontier_lt hfrontierNe hc.selected_subset hc.available
  have hnext := compatible_advance11 input hc f hfQ hfS
  exact ⟨j, hj, by simpa [hjf] using hnext⟩

theorem searchFuel_sound_budget
    {Goal : Prop} (accept : ℕ → Bool)
    (Compatible : ℕ → MaskState → Prop)
    (cut_sound : ∀ fuel s, Compatible (fuel + 1) s →
      (popCount s.frontier 55 > 3 * (fuel + 1) ∨
        11 - popCount s.vertices 11 > 3 * (fuel + 1)) → Goal)
    (leaf_sound : ∀ s, Compatible 0 s →
      (s.frontier ≠ 0 ∨ s.vertices ≠ 2 ^ 11 - 1) → Goal)
    (early_leaf_sound : ∀ fuel s, Compatible (fuel + 1) s →
      s.frontier = 0 → s.vertices ≠ 2 ^ 11 - 1 → Goal)
    (terminal_sound : ∀ fuel s, Compatible fuel s →
      s.frontier = 0 → s.vertices = 2 ^ 11 - 1 →
      accept s.selected = true → Goal)
    (progress : ∀ fuel s, Compatible (fuel + 1) s →
      popCount s.frontier 55 ≤ 3 * (fuel + 1) →
      11 - popCount s.vertices 11 ≤ 3 * (fuel + 1) →
      s.frontier ≠ 0 →
      ∃ f, f ∈ bitIndices (candidates s) 165 ∧
        Compatible fuel (advance s f)) :
    ∀ fuel s, Compatible fuel s → searchFuel accept fuel s = true → Goal := by
  intro fuel
  induction fuel with
  | zero =>
      intro s hs hcheck
      by_cases hterminal : s.frontier = 0 ∧ s.vertices = 2 ^ 11 - 1
      · have haccept : accept s.selected = true := by
          simpa [searchFuel, hterminal.1, hterminal.2] using hcheck
        exact terminal_sound 0 s hs hterminal.1 hterminal.2 haccept
      · exact leaf_sound s hs (by
          simp only [not_and_or] at hterminal
          exact hterminal)
  | succ fuel ih =>
      intro s hs hcheck
      by_cases hcut :
          popCount s.frontier 55 > 3 * (fuel + 1) ∨
            11 - popCount s.vertices 11 > 3 * (fuel + 1)
      · exact cut_sound fuel s hs hcut
      · have hcut' : ¬ (popCount s.frontier 55 > 3 * (fuel + 1) ∨
            11 - popCount s.vertices 11 > 3 * (fuel + 1)) := hcut
        by_cases hfrontier : s.frontier = 0
        · by_cases hvertices : s.vertices = 2 ^ 11 - 1
          · have haccept : accept s.selected = true := by
              have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
                intro h
                exact hcut (Or.inl h)
              have hcut₂ : ¬ 3 * (fuel + 1) <
                  11 - popCount s.vertices 11 := by
                intro h
                exact hcut (Or.inr h)
              have hcut₁' : ¬ 3 * (fuel + 1) < popCount 0 55 := by
                simpa [hfrontier] using hcut₁
              have hcut₂' : ¬ 3 * (fuel + 1) <
                  11 - popCount (2 ^ 11 - 1) 11 := by
                simpa [hvertices] using hcut₂
              have hcut₂'' : ¬ 3 * (fuel + 1) <
                  11 - popCount 2047 11 := by
                simpa using hcut₂'
              simpa [searchFuel, hcut₁', hcut₂'', hfrontier, hvertices]
                using hcheck
            exact terminal_sound (fuel + 1) s hs hfrontier hvertices haccept
          · exact early_leaf_sound fuel s hs hfrontier hvertices
        · have hbounds :
              popCount s.frontier 55 ≤ 3 * (fuel + 1) ∧
                11 - popCount s.vertices 11 ≤ 3 * (fuel + 1) := by
            omega
          obtain ⟨f, hf, hsf⟩ := progress fuel s hs
            hbounds.1 hbounds.2 hfrontier
          have hall :
              (bitIndices (candidates s) 165).all
                (fun f => searchFuel accept fuel (advance s f)) = true := by
            have hcut₁ : ¬ 3 * (fuel + 1) < popCount s.frontier 55 := by
              intro h
              exact hcut (Or.inl h)
            have hcut₂ : ¬ 3 * (fuel + 1) <
                11 - popCount s.vertices 11 := by
              intro h
              exact hcut (Or.inr h)
            simpa [searchFuel, hcut₁, hcut₂, hfrontier] using hcheck
          exact ih (advance s f) hsf
            ((List.all_eq_true.mp hall) f hf)

theorem searchFuel_compatible11 {ρ : ℝ} {Goal : Prop}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (accept : ℕ → Bool)
    (fuel : ℕ)
    (terminal_sound : ∀ fuel s, Compatible11 input fuel s →
      s.frontier = 0 → s.vertices = 2 ^ 11 - 1 →
      accept s.selected = true → Goal)
    (hcheck : searchFuel accept fuel
      (initialState input.data.boundaryCount) = true)
    (hfuel : fuel = if input.data.boundaryCount = 9 then 11 else 10) :
    Goal := by
  subst fuel
  have hsound := searchFuel_sound_budget (Goal := Goal) accept (Compatible11 input)
    (fun fuel s hc hcut => by
      have hf := hc.frontier_bound
      have hv := hc.vertices_bound
      omega)
    (fun s hc hleaf => by
      by_cases hfrontier : s.frontier = 0
      · have hQsubset : input.data.faces.toFinset ⊆
            selectedTargetFaces input s := by
          have hcard :
              (input.data.faces.toFinset \ selectedTargetFaces input s).card = 0 := by
            have h := hc.remaining_bound
            omega
          exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
        have hfull := vertices_full_of_all_sites11 input s
          (selectedTargetFaces input s) hQsubset hc.vertex_cover hc.vertices_lt
        rcases hleaf with hne | hv
        · exact (hne hfrontier).elim
        · exact (hv hfull).elim
      · have hbits := bitIndices_nonempty_of_ne_zero_lt
            hfrontier hc.frontier_lt
        have hpop : 0 < popCount s.frontier 55 := by
          have hne : bitIndices s.frontier 55 ≠ [] := by
            intro hz
            rw [hz] at hbits
            simp at hbits
          unfold popCount
          exact List.length_pos_of_ne_nil hne
        have hbound := hc.frontier_bound
        omega)
    (fun fuel s hc hfrontier hvertices => by
      have hsel := selected_eq_of_frontier_zero11 input s hc.frontier
        hfrontier hc.selected_subset
      have hQsubset : input.data.faces.toFinset ⊆
          selectedTargetFaces input s := by
        rw [hsel]
      have hfull := vertices_full_of_all_sites11 input s
        (selectedTargetFaces input s) hQsubset hc.vertex_cover hc.vertices_lt
      exact (hvertices hfull).elim)
    terminal_sound
    (fun fuel s hc _ _ hfrontierNe => compatible_progress11 input hc hfrontierNe)
  exact hsound _ _ (initial_compatible11 input) hcheck




end DiskCovering.N11.Lower.Classification.Frontier11
