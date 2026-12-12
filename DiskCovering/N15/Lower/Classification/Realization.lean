module

public import DiskCovering.N15.Lower.Classification.StrictCover
public import DiskCovering.N15.Lower.Classification.Census.AngleTransport
public import DiskCovering.N15.Lower.Classification.Census.ParameterDomain
public import DiskCovering.N15.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.N15.Lower.Classification.StrictCover
meta import DiskCovering.N15.Lower.Classification.Census.AngleTransport
meta import DiskCovering.N15.Lower.Classification.Census.ParameterDomain
meta import DiskCovering.N15.Lower.Geometry.RadialBoundarySwitches
meta import DiskCovering.Geometry.Basic.Rotation

@[expose] public section

/-!
Geometric realization of a purely combinatorial normal form.  Boundary
anchors are actual switches: anchor i is after owner i, and reflection
therefore uses the predecessor source switch.  One common rotation and
reflection transports all centers, anchors, and actual face witnesses.
-/
namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Geometry.Basic (Rotation length unitDisk_iff)
open scoped BigOperators
open DiskCovering.N15.Lower.Classification.Census DiskCovering.Geometry.UnitDiskVoronoi

/-- The fallback is outside the valid fifteen-center model domain. -/
def extendLabels {m : ℕ} (labels : Fin 15 ≃ Fin m) (i : ℕ) : Fin m :=
  if hi : i < 15 then labels ⟨i, hi⟩ else labels 0

def labelFace {m : ℕ} (labels : Fin 15 ≃ Fin m) (f : Face) : Finset (Fin m) :=
  f.vertexSet.image (extendLabels labels)

def dihedralIndex (B : ℕ) (shift : Fin B) (reflected : Bool) (i : Fin B) : Fin B :=
  ⟨Census.dihedral B shift.val reflected i.val, by
    have hB : 0 < B := by have := shift.isLt; omega
    cases reflected <;> simp only [Census.dihedral, Bool.false_eq_true, ite_false, ite_true] <;>
      exact Nat.mod_lt _ hB⟩

/-- Only the actual finite labels and the complete face identity are inputs.
No angle, point placement, radius inequality, rod bound, or matrix field
is part of this record. -/
structure CombinatorialNormalForm {ρ : ℝ} (D : ActualBoundaryData ρ) where
  B : ℕ
  boundary_count : B = D.boundaryCount
  parameters : Parameters
  parameters_valid : ParametersValid B parameters
  labels : Fin 15 ≃ Fin D.prepared.m
  shift : Fin B
  reflected : Bool
  outer_labels : ∀ i : Fin B,
    extendLabels labels i.val =
      D.cycle.owner (Fin.cast boundary_count (dihedralIndex B shift reflected i))
  actual_faces :
    (((Census.model B parameters).faces.map (labelFace labels)).toFinset) =
      D.prepared.toPreparedCover.faces

/-- Source switch index corresponding to a target anchor.  Under a
reflection the target right endpoint is the source owner's left endpoint. -/
def anchorBackward (B shift : ℕ) (reflected : Bool) (i : ℕ) : ℕ :=
  if reflected then (Census.dihedral B shift reflected i + B - 1) % B
  else Census.dihedral B shift reflected i

/-- Only anchor entries are needed by the exact turn-expression checker.
The geometric center/witness maps below are the explicit actual labels. -/
def angleData (B shift : ℕ) (reflected : Bool) : TransportData :=
  ⟨[], [], (List.range B).map (anchorBackward B shift reflected), shift, reflected⟩

/-- Entirely finite specification of the cyclic indexing convention. -/
def AngleDataSpec (B : ℕ) (shift : Fin B) (reflected : Bool) : Prop :=
  angleTransportCheck B (angleData B shift.val reflected) = true ∧
  ∀ i : Fin B,
    (angleData B shift.val reflected).backward i.val < B ∧
    (if reflected then
      Census.dihedral B shift.val reflected i.val =
        ((angleData B shift.val reflected).backward i.val + 1) % B ∧
      Census.dihedral B shift.val reflected ((i.val + 1) % B) =
        (angleData B shift.val reflected).backward i.val
    else
      Census.dihedral B shift.val reflected i.val =
        (angleData B shift.val reflected).backward i.val ∧
      Census.dihedral B shift.val reflected ((i.val + 1) % B) =
        ((angleData B shift.val reflected).backward i.val + 1) % B)

instance (B : ℕ) (shift : Fin B) (reflected : Bool) :
    Decidable (AngleDataSpec B shift reflected) := by
  unfold AngleDataSpec
  infer_instance

private theorem angleData10_gate : ∀ (shift : Fin 10) (reflected : Bool),
    AngleDataSpec 10 shift reflected := by native_decide

private theorem angleData11_gate : ∀ (shift : Fin 11) (reflected : Bool),
    AngleDataSpec 11 shift reflected := by native_decide

theorem angleData_spec (B : ℕ) (hB : B = 10 ∨ B = 11)
    (shift : Fin B) (reflected : Bool) : AngleDataSpec B shift reflected := by
  rcases hB with rfl | rfl
  · exact angleData10_gate shift reflected
  · exact angleData11_gate shift reflected

noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (unitDisk_iff)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- Unwrapped right endpoints of the actual owner arcs. -/
def switchTurns (i : ℕ) : ℝ :=
  if hi : i < D.boundaryCount then
    D.cycle.turns ⟨i + 1, by exact Nat.add_lt_add_right hi 1⟩
  else 0

theorem switchTurns_point (i : Fin D.boundaryCount) :
    boundaryPoint (D.switchTurns i.val) = D.cycle.switch i := by
  simp only [switchTurns, dite_eq_left i.isLt, DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch]
  rfl

/-- Each actual switch belongs to both consecutive actual owners, and the
cover supplies both squared-distance bounds at the same physical point. -/
theorem switch_rods (i : Fin D.boundaryCount) :
    sqDist (D.cycle.switch i) (D.prepared.center (D.cycle.owner i)) ≤ ρ ^ 2 ∧
    sqDist (D.cycle.switch i) (D.prepared.center (D.cycle.owner (D.cycle.next i))) ≤ ρ ^ 2 := by
  have hs := D.cycle.switch_cells i
  have hdisk : inUnitDisk (D.cycle.switch i) :=
    (unitDisk_iff _).2 (D.cycle.switch_unit i).le
  obtain ⟨j, hj⟩ := D.prepared.cover.2 (D.cycle.switch i) hdisk
  exact ⟨(hs.1.2 j).trans hj, (hs.2.2 j).trans hj⟩

/-- A gap between successive switches is the following owner's real
responsibility arc; the last gap uses the same period equation. -/
theorem switchTurns_gap (i : Fin D.boundaryCount) :
    cyclicGap D.boundaryCount D.switchTurns i.val = D.responsibility (D.cycle.next i) := by
  have hB : 0 < D.cycle.count := D.cycle.count_pos
  by_cases hi : i.val + 1 < D.boundaryCount
  · have hmod : (i.val + 1) % D.boundaryCount = i.val + 1 := Nat.mod_eq_of_lt hi
    have hn : (D.cycle.next i).val = i.val + 1 := hmod
    have hne : i.val + 1 ≠ D.boundaryCount := by omega
    have hstart : (D.cycle.next i).castSucc =
        (⟨i.val + 1, by omega⟩ : Fin (D.cycle.count + 1)) := Fin.ext hn
    have hend : (D.cycle.next i).succ =
        (⟨i.val + 1 + 1, by omega⟩ : Fin (D.cycle.count + 1)) := by
      apply Fin.ext
      simpa using congrArg Nat.succ hn
    simp only [cyclicGap, hmod, hne, ite_false, add_zero, switchTurns,
      dite_eq_left i.isLt, dite_eq_left hi, responsibility, hstart, hend]
  · have hlast : i.val + 1 = D.boundaryCount := by have := i.isLt; omega
    have hmod : (i.val + 1) % D.boundaryCount = 0 := by rw [hlast, Nat.mod_self]
    have hn : (D.cycle.next i).val = 0 := hmod
    have hstart : (D.cycle.next i).castSucc = (⟨0, by omega⟩ : Fin (D.cycle.count + 1)) :=
      Fin.ext hn
    have hend : (D.cycle.next i).succ = (⟨1, by omega⟩ : Fin (D.cycle.count + 1)) := by
      apply Fin.ext; simpa using congrArg Nat.succ hn
    have htop : (⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ : Fin (D.cycle.count + 1)) =
        Fin.last D.cycle.count := Fin.ext hlast
    simp only [cyclicGap, hmod, ite_eq_left hlast, switchTurns, dite_eq_left hB,
      dite_eq_left i.isLt, responsibility, hstart, hend, htop, D.cycle.period]
    change D.cycle.turns (⟨1, Nat.succ_lt_succ hB⟩ : Fin (D.cycle.count + 1)) -
      (D.cycle.turns 0 + 1) + 1 =
      D.cycle.turns (⟨1, Nat.succ_lt_succ hB⟩ : Fin (D.cycle.count + 1)) - D.cycle.turns 0
    ring

end ActualBoundaryData

namespace CombinatorialNormalForm
open DiskCovering.Geometry.Basic (Rotation length)
variable {ρ : ℝ} {D : ActualBoundaryData ρ} (N : CombinatorialNormalForm D)

def model : Model := DiskCovering.N15.Lower.Classification.Census.model N.B N.parameters

theorem model_valid : N.model.Valid := generated_model_valid N.B N.parameters N.parameters_valid

theorem B_pos : 0 < N.B := by rcases N.parameters_valid.1 with h | h <;> omega

theorem B_le_fifteen : N.B ≤ 15 := by rcases N.parameters_valid.1 with h | h <;> omega

include N in
theorem actual_count : D.prepared.m = 15 := by
  have h := Fintype.card_congr N.labels
  simpa only [Fintype.card_fin] using h.symm

def transport : TransportData := angleData N.B N.shift.val N.reflected

theorem transport_spec : AngleDataSpec N.B N.shift N.reflected :=
  angleData_spec _ N.parameters_valid.1 N.shift N.reflected

theorem back_lt (i : ℕ) (hi : i < N.B) : N.transport.backward i < N.B :=
  (N.transport_spec.2 ⟨i, hi⟩).1

/-- The face witness is the canonical witness of this same actual face. -/
def faceSource (j : Fin N.model.faces.length) : D.prepared.toPreparedCover.Face := by
  let f := N.model.faces.get j
  have hf : f ∈ N.model.faces := List.get_mem _ _
  have hmem : labelFace N.labels f ∈
      ((N.model.faces.map (labelFace N.labels)).toFinset) := by
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have hactual : labelFace N.labels f ∈ D.prepared.toPreparedCover.faces := by
    simpa only [model, N.actual_faces] using hmem
  exact ⟨labelFace N.labels f, hactual⟩

@[simp] theorem faceSource_val (j : Fin N.model.faces.length) :
    (N.faceSource j).val = labelFace N.labels (N.model.faces.get j) := rfl

/-- All 43 point slots are bound before one common isometry is applied. -/
def sourcePoint (i : ℕ) : Point :=
  if hi : i < N.B then boundaryPoint (D.switchTurns (N.transport.backward i))
  else if hc : i < N.B + 15 then D.prepared.center (extendLabels N.labels (i - N.B))
  else if hf : i < N.B + 15 + N.model.faces.length then
    D.prepared.toPreparedCover.faceWitness (N.faceSource
      ⟨i - N.B - 15, by omega⟩)
  else (0, 0)

/-- One exact rotation, represented without choosing a numerical angle. -/
def turnRotation (u : ℝ) : Rotation :=
  ⟨Real.cos (2 * Real.pi * u), Real.sin (2 * Real.pi * u), Real.cos_sq_add_sin_sq _⟩

def rotation : Rotation :=
  turnRotation (commonPhase N.transport D.switchTurns)

def points (i : ℕ) : Point :=
  N.rotation.apply (reflectPoint N.reflected (N.sourcePoint i))

def turns : ℕ → ℝ := reindexedTurns N.B N.transport D.switchTurns

@[simp] theorem turnRotation_apply (u : ℝ) (p : Point) :
    (turnRotation u).apply p = rotatePoint u p := rfl

theorem points_sqDist (i j : ℕ) :
    sqDist (N.points i) (N.points j) = sqDist (N.sourcePoint i) (N.sourcePoint j) := by
  unfold points
  rw [DiskCovering.Geometry.Basic.Rotation.sqDist_apply, reflectPoint_sqDist]

theorem turns_zero : N.turns 0 = 0 :=
  reindexed_zero N.B N.transport D.switchTurns (N.back_lt 0 N.B_pos)

theorem turns_gaps (hρ : ρ < radiusMajorant) (i : ℕ) (hi : i < N.B) :
    0 ≤ cyclicGap N.B N.turns i ∧ cyclicGap N.B N.turns i ≤ (arcCap : ℝ) := by
  have hr := reindexed_gap N.B N.transport D.switchTurns N.transport_spec.1 i hi
  let j : Fin D.boundaryCount := ⟨gapSourceIndex N.B N.transport i, by
    rw [← N.boundary_count]
    exact hr.1⟩
  have hs : cyclicGap N.B D.switchTurns (gapSourceIndex N.B N.transport i) =
      D.responsibility (D.cycle.next j) := by
    exact (congrArg (fun b => cyclicGap b D.switchTurns
      (gapSourceIndex N.B N.transport i)) N.boundary_count).trans (D.switchTurns_gap j)
  change 0 ≤ cyclicGap N.B (reindexedTurns N.B N.transport D.switchTurns) i ∧
    cyclicGap N.B (reindexedTurns N.B N.transport D.switchTurns) i ≤ (arcCap : ℝ)
  rw [hr.2, hs]
  refine ⟨(D.responsibility_pos _).le, ?_⟩
  simpa [responsibilityCap, responsibilityCapRat, arcCap] using
    (D.responsibility_lt_cap hρ (D.cycle.next j)).le

theorem turns_monotone (hρ : ρ < radiusMajorant) :
    ∀ i j, i ≤ j → j < N.B → N.turns i ≤ N.turns j :=
  monotone_of_nonnegative_gaps N.B N.turns (fun j hj => (N.turns_gaps hρ j hj).1)

theorem turns_range (hρ : ρ < radiusMajorant) (i : ℕ) (hi : i < N.B) :
    0 ≤ N.turns i ∧ N.turns i ≤ 1 := by
  have hlo := N.turns_monotone hρ 0 i (Nat.zero_le i) hi
  rw [N.turns_zero] at hlo
  have hlast : N.B - 1 < N.B := by have := N.B_pos; omega
  have heq : N.B - 1 + 1 = N.B := by have := N.B_pos; omega
  have hgap := (N.turns_gaps hρ (N.B - 1) hlast).1
  simp only [cyclicGap, heq, Nat.mod_self, ite_eq_left, N.turns_zero] at hgap
  have hupper := N.turns_monotone hρ i (N.B - 1) (by omega) hlast
  exact ⟨hlo, by linarith⟩

theorem points_anchor (i : ℕ) (hi : i < N.B) :
    N.points i = boundaryPoint (N.turns i) := by
  have h := reindexed_anchor N.B N.transport D.switchTurns
    (fun j => boundaryPoint (D.switchTurns j)) (N.back_lt 0 N.B_pos) i
    (N.back_lt i hi) (fun _ _ => rfl)
  change rotatePoint (commonPhase N.transport D.switchTurns)
    (reflectPoint N.reflected (N.sourcePoint i)) = _
  simpa only [sourcePoint, dite_eq_left hi, turns, reindexedPoints, transport, angleData] using h

@[simp] theorem sourcePoint_center (i : Fin 15) :
    N.sourcePoint (N.B + i.val) = D.prepared.center (N.labels i) := by
  have hA : ¬ N.B + i.val < N.B := by omega
  have hC : N.B + i.val < N.B + 15 := by have := i.isLt; omega
  simp [sourcePoint, hA, hC, extendLabels, i.isLt]

@[simp] theorem sourcePoint_witness (j : Fin N.model.faces.length) :
    N.sourcePoint (N.B + 15 + j.val) =
      D.prepared.toPreparedCover.faceWitness (N.faceSource j) := by
  have hA : ¬ N.B + 15 + j.val < N.B := by omega
  have hC : ¬ N.B + 15 + j.val < N.B + 15 := by omega
  have hF : N.B + 15 + j.val < N.B + 15 + N.model.faces.length := by
    have := j.isLt; omega
  simp only [sourcePoint, dite_eq_right hA, dite_eq_right hC, dite_eq_left hF]
  congr 2
  apply Fin.ext
  change N.B + 15 + j.val - N.B - 15 = j.val
  omega

/-- Identity of every actual center under one fixed isometry. -/
theorem center_points (i : Fin 15) :
    N.points (N.B + i.val) =
      N.rotation.apply (reflectPoint N.reflected (D.prepared.center (N.labels i))) := by
  rw [points, N.sourcePoint_center]

/-- Identity of every actual face witness under that same isometry. -/
theorem witness_points (j : Fin N.model.faces.length) :
    N.points (N.B + 15 + j.val) = N.rotation.apply
      (reflectPoint N.reflected (D.prepared.toPreparedCover.faceWitness (N.faceSource j))) := by
  rw [points, N.sourcePoint_witness]

theorem sourcePoint_center_nat (i : ℕ) (hi : i < 15) :
    N.sourcePoint (N.B + i) = D.prepared.center (extendLabels N.labels i) := by
  simpa [extendLabels, hi] using N.sourcePoint_center (⟨i, hi⟩ : Fin 15)

/-- Both rods from each target anchor are original switch-owner rods.
The reflected case swaps the two owner roles, using the predecessor switch. -/
theorem source_boundary_rods (i : ℕ) (hi : i < N.B) :
    sqDist (N.sourcePoint i) (N.sourcePoint (N.B + i)) ≤ ρ ^ 2 ∧
    sqDist (N.sourcePoint i) (N.sourcePoint (N.B + (i + 1) % N.B)) ≤ ρ ^ 2 := by
  let a : Fin N.B := ⟨i, hi⟩
  let b : Fin N.B := ⟨(i + 1) % N.B, Nat.mod_lt _ N.B_pos⟩
  let k : Fin D.boundaryCount := ⟨N.transport.backward i, by
    rw [← N.boundary_count]
    exact N.back_lt i hi⟩
  have hp : N.sourcePoint i = D.cycle.switch k := by
    simpa only [sourcePoint, dite_eq_left hi] using D.switchTurns_point k
  have hlt : i < 15 := lt_of_lt_of_le hi N.B_le_fifteen
  have hnlt : (i + 1) % N.B < 15 :=
    lt_of_lt_of_le (Nat.mod_lt _ N.B_pos) N.B_le_fifteen
  rw [hp, N.sourcePoint_center_nat i hlt, N.sourcePoint_center_nat _ hnlt]
  have hout₁ := N.outer_labels a
  have hout₂ := N.outer_labels b
  have hspec := (N.transport_spec.2 a).2
  have hrods := D.switch_rods k
  cases href : N.reflected with
  | false =>
    have hs : DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected i = N.transport.backward i ∧
        DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected ((i + 1) % N.B) =
          (N.transport.backward i + 1) % N.B := by
      simpa only [href, Bool.false_eq_true, ite_false, a, transport] using hspec
    have hidx₁ : Fin.cast N.boundary_count (dihedralIndex N.B N.shift N.reflected a) = k := by
      apply Fin.ext
      exact hs.1
    have hidx₂ : Fin.cast N.boundary_count (dihedralIndex N.B N.shift N.reflected b) =
        D.cycle.next k := by
      apply Fin.ext
      change DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected ((i + 1) % N.B) =
        (N.transport.backward i + 1) % D.boundaryCount
      rw [← N.boundary_count]
      exact hs.2
    rw [hidx₁] at hout₁
    rw [hidx₂] at hout₂
    simpa only [a, b, hout₁, hout₂] using hrods
  | true =>
    have hs : DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected i =
          (N.transport.backward i + 1) % N.B ∧
        DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected ((i + 1) % N.B) = N.transport.backward i := by
      simpa only [href, ite_true, a, transport] using hspec
    have hidx₁ : Fin.cast N.boundary_count (dihedralIndex N.B N.shift N.reflected a) =
        D.cycle.next k := by
      apply Fin.ext
      change DiskCovering.N15.Lower.Classification.Census.dihedral N.B N.shift.val N.reflected i =
        (N.transport.backward i + 1) % D.boundaryCount
      rw [← N.boundary_count]
      exact hs.1
    have hidx₂ : Fin.cast N.boundary_count (dihedralIndex N.B N.shift N.reflected b) = k := by
      apply Fin.ext
      exact hs.2
    rw [hidx₁] at hout₁
    rw [hidx₂] at hout₂
    simpa only [a, b, hout₁, hout₂] using And.intro hrods.2 hrods.1

/-- Each center face uses its own single actual Voronoi witness for all
three rods.  Membership follows from the full actual-face identity. -/
theorem source_face_rods (j : Fin N.model.faces.length) (v : ℕ)
    (hv : v ∈ (N.model.faces.get j).vertices) :
    sqDist (N.sourcePoint (N.B + 15 + j.val))
      (N.sourcePoint (N.B + v)) ≤ ρ ^ 2 := by
  have hf := List.get_mem N.model.faces j
  have hvlt : v < 15 := (N.model_valid.2.2.2 _ hf).2 v hv
  have hset : v ∈ (N.model.faces.get j).vertexSet := by
    simpa [DiskCovering.N15.Lower.Classification.Face.vertexSet, DiskCovering.N15.Lower.Classification.Face.vertices] using hv
  have hactual : extendLabels N.labels v ∈ (N.faceSource j).val := by
    rw [N.faceSource_val]
    exact Finset.mem_image.mpr ⟨v, hset, rfl⟩
  rw [N.sourcePoint_witness, N.sourcePoint_center_nat v hvlt]
  exact D.actual_face_rods (N.faceSource j) hactual

/-- The append/zipIdx interpretation of every literal model rod. -/
theorem source_rods : RodBounds N.model N.sourcePoint ρ := by
  intro e he
  simp only [DiskCovering.N15.Lower.Classification.Model.rods, List.mem_append] at he
  rcases he with (h | h) | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (N.source_boundary_rods i (List.mem_range.mp hi)).1
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (N.source_boundary_rods i (List.mem_range.mp hi)).2
  · obtain ⟨⟨f, j⟩, hfj, he⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨idx, hidx⟩ := (List.exists_mem_iff_get
      (p := fun x : Face × ℕ => x = (f, j))).mp ⟨(f, j), hfj, rfl⟩
    have hlen : idx.val < N.model.faces.length := by simpa using idx.isLt
    let jj : Fin N.model.faces.length := ⟨idx.val, hlen⟩
    have hget : N.model.faces.get jj = f ∧ jj.val = j := by
      simpa [jj] using hidx
    have hv' : v ∈ (N.model.faces.get jj).vertices := by rw [hget.1]; exact hv
    simpa only [hget.2, model, DiskCovering.N15.Lower.Classification.Census.model] using N.source_face_rods jj v hv'

theorem points_rods : RodBounds N.model N.points ρ := by
  intro e he
  rw [N.points_sqDist]
  exact N.source_rods e he

/-- All angle, anchor and rod fields are consequences of the original
cover and the finite label/face identities. -/
def angularRealization (hρ : ρ < radiusMajorant) : AngularRealization N.model ρ :=
  ⟨N.points, N.turns, N.turns_zero,
   N.turns_range hρ, N.turns_monotone hρ, N.turns_gaps hρ,
   N.points_anchor, N.points_rods, D.prepared.cover.1⟩

theorem realization_centers (hρ : ρ < radiusMajorant) (i : Fin 15) :
    (N.angularRealization hρ).points (N.B + i.val) =
      N.rotation.apply (reflectPoint N.reflected (D.prepared.center (N.labels i))) :=
  N.center_points i

theorem realization_face_witnesses (hρ : ρ < radiusMajorant)
    (j : Fin N.model.faces.length) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f.val = labelFace N.labels (N.model.faces.get j) ∧
      (N.angularRealization hρ).points (N.B + 15 + j.val) =
        N.rotation.apply (reflectPoint N.reflected (D.prepared.toPreparedCover.faceWitness f)) :=
  ⟨N.faceSource j, N.faceSource_val j, N.witness_points j⟩

end CombinatorialNormalForm
end
end DiskCovering.N15.Lower.Classification
