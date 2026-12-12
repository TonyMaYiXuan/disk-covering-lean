module

public import DiskCovering.N12.Lower.Classification.Relabel
public import DiskCovering.Exact.Interval.GapAngleBox

@[expose] public section

/-!
# The angle coordinates for the contract's anchor convention

In the source boundary cycle, owner `i` occupies the interval from cut `i`
to cut `i+1`.  The contract attaches anchor `i` to owners `i` and `i+1`,
so its anchor is the *right* endpoint of the source interval.  Accordingly
its gap `i` is source gap `next i`.

The first right endpoint is rotated to angle zero, and exactly that same
rotation is applied to every site and every face witness.  This resolves
the indexing and gauge choices before any metric or energy certificate is
applied.
-/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (Rotation)

open Geometry.UnitDiskVoronoi
open Geometry.Wheel.RelativeBoundaryAngle
open Exact.Interval.GapAngleBox
open scoped BigOperators

noncomputable section

private theorem prefix_sum {n : ℕ} (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ n) :
    (∑ k : Fin n, if k.val < j then f k.val else 0) = ∑ k ∈ Finset.range j, f k := by
  have hfilter : (Finset.range n).filter (fun k => k < j) = Finset.range j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ k ∈ Finset.range n, if k < j then f k else 0 :=
      Fin.sum_univ_eq_sum_range (fun k => if k < j then f k else 0) n
    _ = ∑ k ∈ (Finset.range n).filter (fun k => k < j), f k :=
      (Finset.sum_filter _ _).symm
    _ = _ := by rw [hfilter]

/-- A finite exact telescope on a half-open segment of the angle vector. -/
theorem segmentSum_of_differences {n : ℕ} (a : Fin (n+1) → ℝ)
    (i j : Fin (n+1)) (hij : i ≤ j) :
    segmentSumR (fun k : Fin n => a k.succ-a k.castSucc) i.val j.val = a j-a i := by
  let f : ℕ → ℝ := fun k => if hk : k < n+1 then a ⟨k,hk⟩ else 0
  have hterm (k : Fin n) : a k.succ-a k.castSucc = f (k.val+1)-f k.val := by
    have hk0 : k.val < n+1 := by omega
    have hk1 : k.val+1 < n+1 := by omega
    simp only [f, dite_eq_left hk0, dite_eq_left hk1]
    rfl
  have hsum : segmentSumR (fun k : Fin n => a k.succ-a k.castSucc) i.val j.val =
      (∑ k : Fin n, if k.val < j.val then f (k.val+1)-f k.val else 0) -
      (∑ k : Fin n, if k.val < i.val then f (k.val+1)-f k.val else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change (if i.val ≤ k.val ∧ k.val < j.val then a k.succ-a k.castSucc else 0) = _
    rw [hterm]
    have hij' : i.val ≤ j.val := hij
    by_cases hki : k.val < i.val
    · have hkj : k.val < j.val := by omega
      simp [hki, hkj, show ¬ i.val ≤ k.val by omega]
    · have hik : i.val ≤ k.val := by omega
      simp [hki, hik]
  rw [hsum, prefix_sum (n := n) (fun k => f (k+1)-f k) j.val (by omega),
    prefix_sum (n := n) (fun k => f (k+1)-f k) i.val (by omega),
    Finset.sum_range_sub, Finset.sum_range_sub]
  have hi : f i.val = a i := by simp only [f,dite_eq_left i.isLt]
  have hj : f j.val = a j := by simp only [f,dite_eq_left j.isLt]
  rw [hi,hj]
  ring

namespace ActualCoverData
open Geometry.Basic (Rotation)

variable {target arcCap : ℝ} (D : ActualCoverData target arcCap)

def firstSwitchAngle : ℝ := D.θ ⟨1, by have h : 9 ≤ D.B := D.boundary_ge_nine; omega⟩

def metricAngle (i : Fin (D.B+1)) : ℝ :=
  if hi : i.val < D.B then
    D.θ ⟨i.val+1, by omega⟩ - D.firstSwitchAngle
  else 2*Real.pi

theorem metricAngle_start (i : Fin D.B) :
    D.metricAngle i.castSucc = D.θ i.succ-D.firstSwitchAngle := by
  simp only [metricAngle, Fin.val_castSucc, dite_eq_left i.isLt]
  rfl

theorem metricAngle_zero : D.metricAngle ⟨0, by omega⟩ = 0 := by
  have hB : 0 < D.B := D.cycle.count_pos
  simp [metricAngle, hB, firstSwitchAngle]

theorem metricAngle_last : D.metricAngle (Fin.last D.B) = 2*Real.pi := by
  simp [metricAngle]

def metricGap (i : Fin D.B) : ℝ :=
  D.metricAngle i.succ-D.metricAngle i.castSucc

theorem metricGap_eq_next (i : Fin D.B) : D.metricGap i = D.gap (D.cycle.next i) := by
  have hi := i.isLt
  rw [metricGap, D.metricAngle_start]
  by_cases hnext : i.val+1 < D.B
  · have hval := D.cycle.next_val_of_lt i hnext
    have hcast : (D.cycle.next i).castSucc = i.succ := Fin.ext hval
    have hsucc : (D.cycle.next i).succ =
        (⟨i.val+2, by omega⟩ : Fin (D.B+1)) := by
      apply Fin.ext
      simp only [Fin.val_succ, hval]
    simp only [metricAngle, Fin.val_succ, dite_eq_left hnext, gap, hcast, hsucc]
    ring
  · have hlast : i.val+1 = D.B := by omega
    have hsucc : i.succ = Fin.last D.B := Fin.ext hlast
    have hzero : D.cycle.next i = (⟨0, D.cycle.count_pos⟩ : Fin D.B) :=
      Fin.ext (D.cycle.next_val_of_last i hlast)
    rw [hsucc, D.metricAngle_last, D.theta_last, hzero]
    change 2*Real.pi-(2*Real.pi-D.firstSwitchAngle) =
      D.firstSwitchAngle-D.θ ⟨0, by omega⟩
    rw [D.theta_zero]
    ring

theorem metricGap_pos (i : Fin D.B) : 0 < D.metricGap i := by
  rw [D.metricGap_eq_next]
  exact D.gap_pos _

theorem metricGap_lt_cap (i : Fin D.B) : D.metricGap i < arcCap := by
  rw [D.metricGap_eq_next]
  exact D.gap_lt_cap _

theorem metric_segment (i j : Fin (D.B+1)) (hij : i ≤ j) :
    segmentSumR D.metricGap i.val j.val = D.metricAngle j-D.metricAngle i :=
  segmentSum_of_differences D.metricAngle i j hij

theorem metricGap_sum : (∑ i : Fin D.B, D.metricGap i) = 2*Real.pi := by
  have h := D.metric_segment ⟨0, by omega⟩ (Fin.last D.B) (by exact Fin.zero_le _)
  change (∑ i : Fin D.B, if 0 ≤ i.val ∧ i.val < D.B then D.metricGap i else 0) = _ at h
  simpa only [Nat.zero_le, Fin.is_lt, and_self, ite_true,
    D.metricAngle_last, D.metricAngle_zero, sub_zero] using h

def metricRotation : Rotation := {
  c := Real.cos D.firstSwitchAngle
  s := -Real.sin D.firstSwitchAngle
  unit := by nlinarith [Real.sin_sq_add_cos_sq D.firstSwitchAngle]
}

def metricAnchor (i : Fin D.B) : Point := D.metricRotation.apply (D.switchAnchor i)
def metricCenter (i : Fin (D.B+D.I)) : Point := D.metricRotation.apply (D.labeledCenter i)
def metricWitness (f : D.Face) : Point := D.metricRotation.apply (D.faceWitness f)

theorem metricAnchor_eq (i : Fin D.B) :
    D.metricAnchor i = unitPoint (D.metricAngle i.castSucc) := by
  rw [D.metricAngle_start]
  apply Prod.ext <;>
    simp only [metricAnchor, metricRotation, Geometry.Basic.Rotation.apply, switchAnchor, anchorLift,
      unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint, one_mul, Real.cos_sub, Real.sin_sub]
  · ring
  · ring

theorem metricAnchor_rods (i : Fin D.B) :
    sqDist (D.metricAnchor i) (D.metricCenter (D.boundaryLabel i)) ≤ D.ρ^2 ∧
    sqDist (D.metricAnchor i)
      (D.metricCenter (D.boundaryLabel (D.cycle.next i))) ≤ D.ρ^2 := by
  change sqDist (D.metricRotation.apply _) (D.metricRotation.apply _) ≤ D.ρ^2 ∧
    sqDist (D.metricRotation.apply _) (D.metricRotation.apply _) ≤ D.ρ^2
  simp only [Geometry.Basic.Rotation.sqDist_apply]
  exact D.switchAnchor_rods i

theorem metricWitness_rods (f : D.Face) {i : Fin (D.B+D.I)}
    (hi : i ∈ D.labeledFace f) :
    sqDist (D.metricWitness f) (D.metricCenter i) ≤ D.ρ^2 := by
  change sqDist (D.metricRotation.apply _) (D.metricRotation.apply _) ≤ D.ρ^2
  rw [Geometry.Basic.Rotation.sqDist_apply]
  exact D.labeled_face_rods f hi

theorem metric_cover : covers (D.B+D.I) D.metricCenter D.ρ :=
  (D.metricRotation.covers_apply D.labeledCenter D.ρ).2 D.labeled_cover

theorem metric_chord (i j : Fin D.B) (hij : i ≤ j) :
    sqDist (D.metricAnchor i) (D.metricAnchor j) =
      2*(1-Real.cos (segmentSumR D.metricGap i.val j.val)) := by
  have hseg := D.metric_segment i.castSucc j.castSucc hij
  change segmentSumR D.metricGap i.val j.val =
    D.metricAngle j.castSucc - D.metricAngle i.castSucc at hseg
  rw [hseg, D.metricAnchor_eq, D.metricAnchor_eq, Real.cos_sub]
  simp only [unitPoint, Geometry.Wheel.PolarChordDistance.polarPoint, one_mul, sqDist]
  nlinarith [Real.sin_sq_add_cos_sq (D.metricAngle i.castSucc),
    Real.sin_sq_add_cos_sq (D.metricAngle j.castSucc)]

theorem metric_closed_domain :
    D.metricAngle ⟨0, by omega⟩ = 0 ∧
    D.metricAngle (Fin.last D.B) = 2*Real.pi ∧
    (∀ i, 0 ≤ D.metricGap i ∧ D.metricGap i ≤ arcCap) ∧
    (∑ i, D.metricGap i) = 2*Real.pi :=
  ⟨D.metricAngle_zero, D.metricAngle_last,
    fun i => ⟨(D.metricGap_pos i).le, (D.metricGap_lt_cap i).le⟩, D.metricGap_sum⟩

end ActualCoverData


end
end DiskCovering.N12.Lower.Classification
