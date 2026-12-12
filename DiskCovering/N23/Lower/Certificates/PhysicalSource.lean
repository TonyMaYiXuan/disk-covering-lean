module

public import DiskCovering.N23.Lower.Classification.PhysicalFrame
public import DiskCovering.N23.Lower.Certificates.Geometry

@[expose] public section

/-! A pointwise physical source assignment. Certificate inequalities hold
for arbitrary node assignments, so injectivity is unnecessary here. Every
center is nevertheless an original cover center, each face witness is an
original face witness, and the same physical frame acts on all of them.
The R1 and R2 source providers construct these fields from original faces
and a finite checked map. This record only carries incidences; its metric
and winding conclusions are theorems below. -/
namespace DiskCovering.N23.Lower.Certificates.AreaCertificate
open Root (gapCap)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

structure PhysicalSourceBinding (D : StrictVoronoiCover) (s : Source) where
  boundary_eq : s.boundary = D.B
  boundary_le_centers : s.boundary ≤ s.centers
  frame : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B
  centerLabel : Fin s.centers → Fin D.m
  owner_label : ∀ i : Fin s.boundary,
    centerLabel ⟨i.val, lt_of_lt_of_le i.isLt boundary_le_centers⟩ =
      D.framedOwner frame (Fin.cast boundary_eq i)
  faceLabel : Fin s.faces.length → D.Face
  face_vertices : ∀ k : Fin s.faces.length, ∀ v : ℕ,
    v ∈ [s.faces[k].1, s.faces[k].2.1, s.faces[k].2.2] →
      ∃ hv : v < s.centers, centerLabel ⟨v, hv⟩ ∈ (faceLabel k).val

namespace PhysicalSourceBinding

variable {D : StrictVoronoiCover} {s : Source} (P : PhysicalSourceBinding D s)

def chart : Classification.CyclicLift.Chart s.boundary (gapCap : ℝ) :=
  (D.framedChart P.frame).cast P.boundary_eq.symm

theorem chart_point (i : Fin s.boundary) :
    P.chart.point i = D.framedAnchor P.frame (Fin.cast P.boundary_eq i) := by
  rw [chart, Classification.CyclicLift.Chart.cast_point]
  exact (D.framedAnchor_eq _ _).symm

/-- Exactly the source convention: circle anchors, then the original
centers, then one shared original witness for each face row. -/
def point (i : ℕ) : Point :=
  if h : i < s.boundary then P.chart.point ⟨i, h⟩
  else if h : i < s.boundary + s.centers then
    D.framedPoint P.frame (D.center (P.centerLabel ⟨i - s.boundary, by omega⟩))
  else if h : i - s.boundary - s.centers < s.faces.length then
    D.framedPoint P.frame (D.witness (P.faceLabel ⟨i - s.boundary - s.centers, h⟩))
  else (0, 0)

theorem point_anchor (i : Fin s.boundary) : P.point i.val = P.chart.point i := by
  simp only [point, dite_eq_left i.isLt]

theorem point_center (i : Fin s.centers) :
    P.point (s.boundary + i.val) = D.framedPoint P.frame (D.center (P.centerLabel i)) := by
  simp only [point, dite_eq_right (show ¬ s.boundary + i.val < s.boundary by omega),
    dite_eq_left (show s.boundary + i.val < s.boundary + s.centers by omega),
    Nat.add_sub_cancel_left]

theorem point_face (i : Fin s.faces.length) :
    P.point (s.boundary + s.centers + i.val) =
      D.framedPoint P.frame (D.witness (P.faceLabel i)) := by
  simp only [point,
    dite_eq_right (show ¬ s.boundary + s.centers + i.val < s.boundary by omega),
    dite_eq_right (show ¬ s.boundary + s.centers + i.val < s.boundary + s.centers by omega)]
  have he : s.boundary + s.centers + i.val - s.boundary - s.centers = i.val := by omega
  simp only [he, dite_eq_left i.isLt]

theorem anchor_rods (i : Fin s.boundary) :
    sqDist (P.point i.val) (P.point (s.boundary + i.val)) ≤ D.rho ^ 2 ∧
    sqDist (P.point i.val) (P.point (s.boundary + (i.val + 1) % s.boundary)) ≤ D.rho ^ 2 := by
  let j : Fin s.boundary :=
    ⟨(i.val + 1) % s.boundary, Nat.mod_lt _ P.chart.positive⟩
  let ci : Fin s.centers := ⟨i.val, lt_of_lt_of_le i.isLt P.boundary_le_centers⟩
  let cj : Fin s.centers := ⟨j.val, lt_of_lt_of_le j.isLt P.boundary_le_centers⟩
  have hn : Fin.cast P.boundary_eq j = finRotate D.B (Fin.cast P.boundary_eq i) := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (i.val + 1) % s.boundary = (i.val + 1) % D.B
    exact congrArg (fun n => (i.val + 1) % n) P.boundary_eq
  have hi : P.centerLabel ci = D.framedOwner P.frame (Fin.cast P.boundary_eq i) := P.owner_label i
  have hj : P.centerLabel cj = D.framedOwner P.frame (finRotate D.B (Fin.cast P.boundary_eq i)) := by
    rw [show P.centerLabel cj = D.framedOwner P.frame (Fin.cast P.boundary_eq j) from P.owner_label j, hn]
  have h := D.framed_anchor_rods P.frame (Fin.cast P.boundary_eq i)
  change sqDist (P.point i.val) (P.point (s.boundary + ci.val)) ≤ D.rho ^ 2 ∧
    sqDist (P.point i.val) (P.point (s.boundary + cj.val)) ≤ D.rho ^ 2
  rw [P.point_anchor, P.chart_point, P.point_center, P.point_center, hi, hj]
  exact h

theorem face_rod (k : Fin s.faces.length) (v : ℕ)
    (hv : v ∈ [s.faces[k].1, s.faces[k].2.1, s.faces[k].2.2]) :
    sqDist (P.point (s.boundary + s.centers + k.val))
      (P.point (s.boundary + v)) ≤ D.rho ^ 2 := by
  obtain ⟨hvlt, hmem⟩ := P.face_vertices k v hv
  rw [P.point_face]
  have hc := P.point_center ⟨v, hvlt⟩
  rw [hc]
  exact D.framed_face_rod P.frame _ hmem

theorem rods : ∀ e ∈ s.rods, sqDist (P.point e.1) (P.point e.2) ≤ D.rho ^ 2 := by
  intro e he
  rcases List.mem_append.mp he with ha | hf
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp ha
    have hi' : i < s.boundary := List.mem_range.mp hi
    have h := P.anchor_rods ⟨i, hi'⟩
    rcases List.mem_cons.mp he with he | hrest
    · rw [he]
      exact h.1
    · rw [List.mem_singleton.mp hrest]
      exact h.2
  · obtain ⟨⟨t, k⟩, hk, he⟩ := List.mem_flatMap.mp hf
    obtain ⟨hklt, ht⟩ := List.getElem?_eq_some_iff.mp
      (List.mk_mem_zipIdx_iff_getElem?.mp hk)
    have h (v : ℕ) (hv : v ∈ [t.1, t.2.1, t.2.2]) :
        sqDist (P.point (s.boundary + s.centers + k))
          (P.point (s.boundary + v)) ≤ D.rho ^ 2 := by
      apply P.face_rod ⟨k, hklt⟩ v
      change v ∈ [s.faces[k].1, s.faces[k].2.1, s.faces[k].2.2]
      rw [ht]
      exact hv
    rcases List.mem_cons.mp he with he | hrest
    · rw [he]
      exact h _ (by simp)
    · rcases List.mem_cons.mp hrest with he | hrest
      · rw [he]
        exact h _ (by simp)
      · rw [List.mem_singleton.mp hrest]
        exact h _ (by simp)

/-- The full metric/angle input to the residual checker is now a theorem
of this actual incidence binding. No numerical conclusion is a field. -/
def geometry : Geometry s D.rho where
  point := P.point
  lift := P.chart.lift
  anchorNode := fun i => (P.chart.index i).val
  anchor_base := by
    intro i
    exact congrArg Fin.val (P.chart.index_fin i)
  anchor_period := by
    intro i
    exact congrArg Fin.val (P.chart.index_add_period i)
  period := P.chart.period
  first_period := P.chart.first_period_range
  anchors := by
    intro i
    rw [P.point_anchor]
    exact P.chart.anchors i
  gaps := P.chart.gaps
  rods := P.rods

theorem source_anchor_zero : P.point 0 = (1, 0) := by
  have h := P.point_anchor ⟨0, P.chart.positive⟩
  have hzero : (⟨0, P.chart.positive⟩ : Fin s.boundary).castSucc = 0 := Fin.ext rfl
  rw [Classification.CyclicLift.Chart.point, hzero, P.chart.initial] at h
  simpa only [boundaryPoint, mul_zero, Real.cos_zero, Real.sin_zero] using h

end PhysicalSourceBinding

end
end DiskCovering.N23.Lower.Certificates.AreaCertificate
