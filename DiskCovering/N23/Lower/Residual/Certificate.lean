module

public import DiskCovering.N23.Lower.Residual.Area
public import DiskCovering.N23.Lower.Residual.DBM
public import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N23.Lower.Residual
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length sqNorm)

open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi

def check (record : Record) : Bool :=
  if record.isArea then Area.check record.source record.area
  else DBM.check record.source record.windows

def checkPayload (count : ℕ) (payload : Exact.Certificate.CompactData.Payload) : Bool :=
  match Decode.rows payload with
  | none => false
  | some rows => (rows.length == count) && rows.all check

theorem checkPayload_sound (count : ℕ) (payload : Exact.Certificate.CompactData.Payload)
    (checked : checkPayload count payload = true) :
    ∃ rows, Decode.rows payload = some rows ∧ rows.length = count ∧ rows.all check = true := by
  cases h : Decode.rows payload with
  | none => simp only [checkPayload, h, Bool.false_eq_true] at checked
  | some rows =>
    refine ⟨rows, rfl, ?_⟩
    simpa only [checkPayload, h, Bool.and_eq_true, beq_iff_eq] using checked

noncomputable section

def Geometry.angle {s : Source} {r : ℝ} (G : DBM.Geometry s r) (i : Fin s.boundary) : ℝ :=
  2 * Real.pi * G.lift (i.val : ℤ)

def Geometry.gap {s : Source} {r : ℝ} (G : DBM.Geometry s r) (i : Fin s.boundary) : ℝ :=
  G.lift ((i.val + 1 : ℕ) : ℤ) - G.lift (i.val : ℤ)

theorem Geometry.gap_mem {s : Source} {r : ℝ} (G : DBM.Geometry s r)
    (i : Fin s.boundary) :
    0 ≤ DiskCovering.N23.Lower.Residual.Geometry.gap G i ∧ DiskCovering.N23.Lower.Residual.Geometry.gap G i ≤ (gapCap : ℝ) := by
  simpa only [DiskCovering.N23.Lower.Residual.Geometry.gap, Nat.cast_add, Nat.cast_one] using G.gaps (i.val : ℤ)

theorem Geometry.gap_sum {s : Source} {r : ℝ} (G : DBM.Geometry s r) :
    (∑ i, DiskCovering.N23.Lower.Residual.Geometry.gap G i) = 1 := by
  have hp : G.lift (s.boundary : ℤ) = G.lift 0 + 1 := by
    simpa only [zero_add] using G.period 0
  exact DiskCovering.Geometry.Radial.BoundaryPhase.sum_gap_of_period (turn := fun i => G.lift (i : ℤ)) hp

theorem Geometry.anchor_binding {s : Source} {r : ℝ} (G : DBM.Geometry s r)
    (i : Fin s.boundary) :
    G.point i.val = (Real.cos (DiskCovering.N23.Lower.Residual.Geometry.angle G i), Real.sin (DiskCovering.N23.Lower.Residual.Geometry.angle G i)) := by
  have h := G.anchors (i.val : ℤ)
  rw [G.anchor_base i] at h
  exact h

theorem Geometry.anchor_unit {s : Source} {r : ℝ} (G : DBM.Geometry s r)
    (i : Fin s.boundary) : sqNorm (G.point i.val) = 1 := by
  have h := G.anchors (i.val : ℤ)
  rw [G.anchor_base i] at h
  rw [h]
  exact boundaryPoint_sqNorm _

theorem Geometry.angle_gap {s : Source} {r : ℝ} (G : DBM.Geometry s r)
    (i : Fin s.boundary) :
    Real.sin (DiskCovering.N23.Lower.Residual.Geometry.angle G (Area.next i) - DiskCovering.N23.Lower.Residual.Geometry.angle G i) =
      Real.sin (2 * Real.pi * DiskCovering.N23.Lower.Residual.Geometry.gap G i) := by
  have hi := i.isLt
  by_cases h : i.val + 1 < s.boundary
  · have hn : (Area.next i).val = i.val + 1 := Nat.mod_eq_of_lt h
    simp only [DiskCovering.N23.Lower.Residual.Geometry.angle, DiskCovering.N23.Lower.Residual.Geometry.gap, hn]
    congr 1
    ring
  · have he : i.val + 1 = s.boundary := by omega
    have hn : (Area.next i).val = 0 := by simp only [Area.next, he, Nat.mod_self]
    have hp : G.lift (s.boundary : ℤ) = G.lift 0 + 1 := by
      simpa only [zero_add] using G.period 0
    simp only [DiskCovering.N23.Lower.Residual.Geometry.angle, DiskCovering.N23.Lower.Residual.Geometry.gap, hn, Nat.cast_zero, he, hp]
    rw [show 2 * Real.pi * (G.lift 0 + 1 - G.lift (i.val : ℤ)) =
      (2 * Real.pi * G.lift 0 - 2 * Real.pi * G.lift (i.val : ℤ)) + 2 * Real.pi by ring]
    rw [Real.sin_add_two_pi]

/-- Shared terminal theorem.  Both types of witness use the same physical
points and the same once-around lifted angles. -/
theorem excludes (record : Record) (checked : check record = true) {r : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (G : DBM.Geometry record.source r) : False := by
  cases h : record.isArea with
  | false =>
    have hc : DBM.check record.source record.windows = true := by
      simpa only [check, h, Bool.false_eq_true, ite_false] using checked
    exact DBM.excludes record.source record.windows hc hr hrU G
  | true =>
    have hc : Area.check record.source record.area = true := by
      simpa only [check, h, ite_true] using checked
    exact Area.excludes record.source record.area hc G.point hr hrU G.rods
      (DiskCovering.N23.Lower.Residual.Geometry.anchor_unit G) (DiskCovering.N23.Lower.Residual.Geometry.angle G) (DiskCovering.N23.Lower.Residual.Geometry.gap G)
      (DiskCovering.N23.Lower.Residual.Geometry.anchor_binding G) (DiskCovering.N23.Lower.Residual.Geometry.angle_gap G) (DiskCovering.N23.Lower.Residual.Geometry.gap_mem G)
      (DiskCovering.N23.Lower.Residual.Geometry.gap_sum G)

end
end DiskCovering.N23.Lower.Residual
