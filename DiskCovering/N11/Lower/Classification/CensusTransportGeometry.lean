module

public import DiskCovering.N11.Lower.Classification.CensusTransport
public import DiskCovering.N11.Lower.Classification.CensusSemantics
public import DiskCovering.N11.Lower.Residual.Semantics

@[expose] public section

-- Folded from CensusTransportLemmas.lean
namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101

theorem rowTransportCheck11_of_get
    (rows : Array CensusState11)
    (hall : rowsTransportCheck11 rows = true)
    (i : ℕ) (row : CensusState11)
    (hrow : rows[i]? = some row) :
    rowTransportCheck11 row = true := by
  have hmemArr : row ∈ rows := Array.mem_of_getElem? hrow
  have hmemList : row ∈ rows.toList := Array.mem_toList_iff.mpr hmemArr
  exact (List.all_eq_true.mp hall) row hmemList

theorem row92TransportCheck11_of_get
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows92[i]? = some row) :
    rowTransportCheck11 row = true := by
  exact rowTransportCheck11_of_get actualCensus11.rows92
    rows92_transportCheck11 i row hrow

theorem row101TransportCheck11_of_get
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows101[i]? = some row) :
    rowTransportCheck11 row = true := by
  exact rowTransportCheck11_of_get actualCensus11.rows101
    rows101_transportCheck11 i row hrow

end DiskCovering.N11.Lower.Classification.ProofTasks

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Geometry.Basic (length sqNorm vsub)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rawAngle11 (θ : Angle) (B shift : ℕ) (reflect : Bool) (i : ℕ) : ℝ :=
  if reflect then
    -angleAt θ (anchorMap11 ⟨B, 0, 0, []⟩ shift true i)
  else angleAt θ (anchorMap11 ⟨B, 0, 0, []⟩ shift false i)

def liftBit11 (B shift : ℕ) (reflect : Bool) (i : ℕ) : ℕ :=
  if reflect then
    if anchorMap11 ⟨B, 0, 0, []⟩ shift true i >
        anchorMap11 ⟨B, 0, 0, []⟩ shift true 0 then 1 else 0
  else if anchorMap11 ⟨B, 0, 0, []⟩ shift false i <
      anchorMap11 ⟨B, 0, 0, []⟩ shift false 0 then 1 else 0

def transportAngle11 (θ : Angle) (B shift : ℕ) (reflect : Bool) : Angle :=
  fun i => rawAngle11 θ B shift reflect i.val -
    rawAngle11 θ B shift reflect 0 +
    (2 * Real.pi) * liftBit11 B shift reflect i.val

def mirror11 (p : Point) : Point := (p.1, -p.2)

def rotate11 (φ : ℝ) (p : Point) : Point :=
  (Real.cos φ * p.1 - Real.sin φ * p.2,
    Real.sin φ * p.1 + Real.cos φ * p.2)

def iso11 (θ : Angle) (B shift : ℕ) (reflect : Bool) (p : Point) : Point :=
  rotate11 (-rawAngle11 θ B shift reflect 0)
    (if reflect then mirror11 p else p)

lemma rotate11_circle (φ t : ℝ) :
    rotate11 φ (Real.cos t, Real.sin t) =
      (Real.cos (t + φ), Real.sin (t + φ)) := by
  ext <;> simp [rotate11, Real.cos_add, Real.sin_add] <;> ring

lemma iso11_circle (θ : Angle) (B shift : ℕ) (reflect : Bool) (t : ℝ) :
    iso11 θ B shift reflect (Real.cos t, Real.sin t) =
      (if reflect then
        (Real.cos (-t - rawAngle11 θ B shift reflect 0),
          Real.sin (-t - rawAngle11 θ B shift reflect 0))
       else
        (Real.cos (t - rawAngle11 θ B shift reflect 0),
          Real.sin (t - rawAngle11 θ B shift reflect 0))) := by
  by_cases h : reflect
  · simp [iso11, h, mirror11]
    have hc : Real.cos t = Real.cos (-t) := by rw [Real.cos_neg]
    have hs : -Real.sin t = Real.sin (-t) := by rw [Real.sin_neg]
    rw [hc, hs, rotate11_circle]
    congr 1
  · simp [iso11, h, rotate11_circle]
    constructor <;> congr 1

lemma iso11_vsub (θ : Angle) (B shift : ℕ) (reflect : Bool)
    (p q : Point) :
    vsub (iso11 θ B shift reflect p) (iso11 θ B shift reflect q) =
      iso11 θ B shift reflect (vsub p q) := by
  by_cases h : reflect <;>
    ext <;> simp [iso11, rotate11, mirror11, vsub, h] <;> ring

lemma rotate11_sqNorm (φ : ℝ) (p : Point) :
    sqNorm (rotate11 φ p) = sqNorm p := by
  dsimp [rotate11, sqNorm]
  calc
    (Real.cos φ * p.1 - Real.sin φ * p.2) ^ 2 +
        (Real.sin φ * p.1 + Real.cos φ * p.2) ^ 2 =
      (Real.cos φ ^ 2 + Real.sin φ ^ 2) *
        (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Real.cos_sq_add_sin_sq]
      ring

lemma mirror11_sqNorm (p : Point) : sqNorm (mirror11 p) = sqNorm p := by
  simp [mirror11, sqNorm]

lemma iso11_length (θ : Angle) (B shift : ℕ) (reflect : Bool)
    (p q : Point) :
    length (vsub (iso11 θ B shift reflect p)
      (iso11 θ B shift reflect q)) = length (vsub p q) := by
  unfold length
  rw [iso11_vsub]
  by_cases h : reflect
  · simp [iso11, h, mirror11_sqNorm, rotate11_sqNorm]
  · simp [iso11, h, rotate11_sqNorm]

lemma transportAngle11_ordered {c : CaseData} (θ : Angle)
    (hB : c.boundaryCount = 9 ∨ c.boundaryCount = 10)
    (shift : ℕ) (hshift : shift < c.boundaryCount) (reflect : Bool)
    (hθ : OrderedDomain c θ) :
    OrderedDomain c (transportAngle11 θ c.boundaryCount shift reflect) := by
  rcases c with ⟨B, I, o, fs⟩
  simp only at hB hshift hθ ⊢
  rcases hB with rfl | rfl
  · unfold OrderedDomain at hθ ⊢
    have hs : shift ≤ 8 := by omega
    interval_cases shift <;> cases reflect
    all_goals
      constructor
      · simp [transportAngle11, rawAngle11, liftBit11]
      · intro i hi
        fin_cases i <;>
          simp [gap, transportAngle11, rawAngle11, liftBit11, mapBoundary, anchorMap11,
            angleAt]
        all_goals first
        | have hg := hθ.2 ⟨0, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨1, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨2, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨3, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨4, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨5, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨6, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨7, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨8, by norm_num⟩ (by norm_num); simp [gap] at hg; constructor <;> linarith [hg.1, hg.2]
  · unfold OrderedDomain at hθ ⊢
    have hs : shift ≤ 9 := by omega
    interval_cases shift <;> cases reflect
    all_goals
      constructor
      · simp [transportAngle11, rawAngle11, liftBit11]
      · intro i hi
        fin_cases i <;>
          simp [gap, transportAngle11, rawAngle11, liftBit11, mapBoundary, anchorMap11,
            angleAt]
        all_goals first
        | have hg := hθ.2 ⟨0, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨1, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨2, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨3, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨4, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨5, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨6, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨7, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨8, by norm_num⟩ (by norm_num); simp [gap, angleAt] at hg; constructor <;> linarith [hg.1, hg.2]
        | have hg := hθ.2 ⟨9, by norm_num⟩ (by norm_num); simp [gap] at hg; constructor <;> linarith [hg.1, hg.2]

def transportedNode11 {ρ : ℝ} (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (row : CensusState11) (shift : ℕ) (reflect swap : Bool) : ℕ → Point :=
  fun v => iso11 input.angles row.boundaryCount shift reflect
    (input.nodePoint (nodeMap11 row shift reflect swap v))

lemma anchorMap11_lt_nat {B shift i : ℕ} (hB : B = 9 ∨ B = 10)
    (hshift : shift < B) (reflect : Bool) (hi : i < B) :
    anchorMap11 ⟨B, 0, 0, []⟩ shift reflect i < B := by
  rcases hB with rfl | rfl <;>
    interval_cases shift <;>
      cases reflect <;> simp [anchorMap11, mapBoundary] at * <;> omega

lemma transport_anchor_angle11_nat {θ : Angle} {B shift : ℕ}
    (hB : B = 9 ∨ B = 10) (hshift : shift < B)
    (reflect : Bool) (i : Fin 10) (hi : i.val < B) :
    iso11 θ B shift reflect
        (Real.cos (angleAt θ (anchorMap11 ⟨B, 0, 0, []⟩
          shift reflect i.val)),
         Real.sin (angleAt θ (anchorMap11 ⟨B, 0, 0, []⟩
          shift reflect i.val))) =
      (Real.cos (transportAngle11 θ B shift reflect i),
       Real.sin (transportAngle11 θ B shift reflect i)) := by
  rcases hB with rfl | rfl
  · interval_cases shift <;> cases reflect <;> fin_cases i <;>
      simp [iso11_circle, transportAngle11, rawAngle11, liftBit11,
        anchorMap11, mapBoundary, angleAt, Real.cos_add_two_pi,
        Real.sin_add_two_pi] at *
  · interval_cases shift <;> cases reflect <;> fin_cases i <;>
      simp [iso11_circle, transportAngle11, rawAngle11, liftBit11,
        anchorMap11, mapBoundary, angleAt, Real.cos_add_two_pi,
        Real.sin_add_two_pi] at *

theorem edgeTransportCheck11_sound (s : CensusState11) (shift : ℕ)
    (reflect swap : Bool)
    (hcheck : edgeTransportCheck11 s shift reflect swap = true) :
    ∀ e ∈ completeEdges (rowCaseData11 s),
      edgeMap11 s shift reflect swap e ∈
        completeEdges (transformedCaseData11 s shift reflect swap) := by
  intro e he
  have hall := List.all_eq_true.mp hcheck
  exact of_decide_eq_true (hall e he)

theorem realization_transport11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (row : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (hB : input.data.boundaryCount = row.boundaryCount)
    (hI : input.data.interiorCount = row.interiorCount)
    (hfaces : input.data.faces = transformedFaces11 row shift reflect swap)
    (hshape : row.boundaryCount = 9 ∨ row.boundaryCount = 10)
    (hshift : shift < row.boundaryCount)
    (hcheck : edgeTransportCheck11 row shift reflect swap = true) :
    ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization (rowCaseData11 row) θ z ρ := by
  have hshape' : input.data.boundaryCount = 9 ∨
      input.data.boundaryCount = 10 := by
    simpa [hB] using hshape
  have hshift' : shift < input.data.boundaryCount := by
    simpa [hB] using hshift
  have hordered := transportAngle11_ordered input.angles hshape' shift
    hshift' reflect input.realization.2.1
  have hrows : completeEdges (transformedCaseData11 row shift reflect swap) =
      completeEdges input.data := by
    simp [Residual.ResidualGeometry.completeEdges, transformedCaseData11,
      hB, hI, hfaces]
  let θ' := transportAngle11 input.angles row.boundaryCount shift reflect
  let z' := transportedNode11 input row shift reflect swap
  refine ⟨θ', z', ?_⟩
  have hρ : 0 ≤ ρ := input.realization.1
  have hanchor : ∀ i : Fin 10, i.val < row.boundaryCount →
      z' i.val = (Real.cos (θ' i), Real.sin (θ' i)) := by
    intro i hi
    have hi' : i.val < input.data.boundaryCount := by
      simpa [hB] using hi
    have hlt : anchorMap11 row shift reflect i.val < row.boundaryCount := by
      exact anchorMap11_lt_nat hshape hshift reflect hi
    have hlt' : anchorMap11 row shift reflect i.val < 10 := by
      have hfamily : row.boundaryCount ≤ 10 := by omega
      exact lt_of_lt_of_le hlt hfamily
    let j : Fin 10 := ⟨anchorMap11 row shift reflect i.val, hlt'⟩
    have hjlt : j.val < input.data.boundaryCount := by
      simpa [j, hB] using hlt
    have hj := input.realization.2.2.1 j hjlt
    have hangle := transport_anchor_angle11_nat (θ := input.angles)
      hshape hshift reflect i hi
    have hj' : j.val = anchorMap11 row shift reflect i.val := rfl
    have hnode : nodeMap11 row shift reflect swap i.val = j.val := by
      simp [nodeMap11, hi, j]
    dsimp [z', θ', transportedNode11]
    rw [hnode, hj]
    have hangle' := hangle
    change iso11 input.angles row.boundaryCount shift reflect
        (Real.cos (angleAt input.angles
          (anchorMap11 row shift reflect i.val)),
         Real.sin (angleAt input.angles
          (anchorMap11 row shift reflect i.val))) = _ at hangle'
    have hang : angleAt input.angles
        (anchorMap11 row shift reflect i.val) = input.angles j := by
      simp [angleAt, j, hlt']
    rw [hang] at hangle'
    exact hangle'
  have hrod : ∀ e ∈ completeEdges (rowCaseData11 row),
      length (vsub (z' e.1) (z' e.2)) ≤ ρ := by
    intro e he
    have hmap := edgeTransportCheck11_sound row shift reflect swap hcheck e he
    have hmap' : edgeMap11 row shift reflect swap e ∈
        completeEdges input.data := by
      rw [← hrows]
      exact hmap
    have hbound := input.realization.2.2.2 _ hmap'
    simpa [z', transportedNode11, edgeMap11, iso11_length] using hbound
  refine ⟨hρ, ?_, hanchor, hrod⟩
  dsimp [θ', rowCaseData11] at ⊢
  unfold Residual.ResidualGeometry.OrderedDomain at hordered ⊢
  constructor
  · simpa [hB] using hordered.1
  · intro i hi
    have hi' : i.val < input.data.boundaryCount := by
      simpa [hB] using hi
    have hh := hordered.2 i hi'
    simpa [Residual.ResidualGeometry.gap, hB] using hh


end
end DiskCovering.N11.Lower.Classification.ProofTasks
