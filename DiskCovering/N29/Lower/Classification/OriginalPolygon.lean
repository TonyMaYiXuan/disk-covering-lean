module

public import DiskCovering.N29.Lower.Classification.OriginalOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAngularCancellation
public import DiskCovering.Geometry.Basic.PlanePointAvoidance

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (InTriangle cross)
open Geometry.Rod (orient triangle_of_halfplanes)
open Set Geometry.Basic.PlaneTriangleTopology Geometry.Rod.AngularHolonomy Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

/-- Transversality is only required before taking the closure. It is a
condition on the original sites, independent of the chosen triangulation. -/
def OffSiteLines {n : ℕ} (d : Fin n → Point) (p : Point) : Prop :=
  ∀ i j, i ≠ j → orient (d i) (d j) p ≠ 0

def edgeTurn {n : ℕ} (d : Fin n → Point) (p : Point) (e : Fin n × Fin n) :=
  signedAngle (Geometry.Basic.vsub (d e.1) p) (Geometry.Basic.vsub (d e.2) p)

def polygonDomain {n : ℕ} (d : Fin n → Point) (boundary : Finset (Fin n × Fin n)) : Set Point :=
  closure {p | OffSiteLines d p ∧ 0 < ∑ e ∈ boundary,edgeTurn d p e}

def physicalTriangle {n : ℕ} (d : Fin n → Point) (t : LabelTriple n) :=
  triangle (d t.1) (d t.2.1) (d t.2.2)

theorem translated_edge_cross (a b p : Point) :
    cross (Geometry.Basic.vsub a p) (Geometry.Basic.vsub b p) = orient a b p := by dsimp [orient,cross,Geometry.Basic.vsub]; ring

private theorem turn_lt_pi {u v : Point} (huv : cross u v ≠ 0) :
    signedAngle u v < Real.pi := by
  obtain h | h := lt_or_gt_of_ne huv
  · rw [signedAngle_of_neg h]; linarith [(angle_mem_Icc u v).1,Real.pi_pos]
  · rw [signedAngle_of_pos h]; exact (angle_pos_lt_pi_of_cross_pos h).2

private theorem cross_of_turn {u v : Point} (hn : cross u v ≠ 0) (hp : 0 < signedAngle u v) :
    0 < cross u v := by
  obtain h | h := lt_or_gt_of_ne hn
  · rw [signedAngle_of_neg h] at hp; linarith [(angle_mem_Icc u v).1]
  · exact h

theorem Orientation.triangle_turn {n : ℕ} {K : DiagramLabels n} {d : Fin n → Point}
    (a : Orientation K) (hpos : ∀ f,0 < tripleArea d (a.val f))
    {p : Point} (off : OffSiteLines d p) (f : ↥K.1) :
    (∑ e ∈ tripleEdges (a.val f),edgeTurn d p e) =
      if p ∈ physicalTriangle d (a.val f) then 2*Real.pi else 0 := by
  obtain ⟨_,hij,hik,hjk⟩ := a.property.1 f
  let i := (a.val f).1
  let j := (a.val f).2.1
  let k := (a.val f).2.2
  let z := fun m => Geometry.Basic.vsub (d m) p
  have ij : cross (z i) (z j) ≠ 0 := by simpa only [z,translated_edge_cross] using off i j hij
  have jk : cross (z j) (z k) ≠ 0 := by simpa only [z,translated_edge_cross] using off j k hjk
  have ki : cross (z k) (z i) ≠ 0 := by simpa only [z,translated_edge_cross] using off k i hik.symm
  have tr : (∑ e ∈ tripleEdges (a.val f),edgeTurn d p e) =
      signedAngle (z i) (z j)+signedAngle (z j) (z k)+signedAngle (z k) (z i) := by
    change (∑ e ∈ ({(i,j), (j,k), (k,i)} : Finset (Fin n × Fin n)), edgeTurn d p e) = _
    have left : (i,j) ∉ ({(j,k), (k,i)} : Finset (Fin n × Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => h.elim (fun e => hij e.1) (fun e => hik e.1)
    have right : (j,k) ∉ ({(k,i)} : Finset (Fin n × Fin n)) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact fun h => hjk h.1
    simp only [Finset.sum_insert left, Finset.sum_insert right, Finset.sum_singleton, edgeTurn, z, add_assoc]
  rw [tr]
  have ho : 0 < orient (d i) (d j) (d k) := hpos f
  by_cases hp : p ∈ physicalTriangle d (a.val f)
  · rw [ite_eq_left hp]
    obtain ⟨hu,hv,hw⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := (show InTriangle (d i) (d j) (d k) p from hp))) ho
    have A : 0 < cross (z i) (z j) := lt_of_le_of_ne (by simpa only [z,translated_edge_cross] using hu) ij.symm
    have B : 0 < cross (z j) (z k) := lt_of_le_of_ne (by simpa only [z,translated_edge_cross] using hv) jk.symm
    have C : 0 < cross (z k) (z i) := lt_of_le_of_ne (by simpa only [z,translated_edge_cross] using hw) ki.symm
    rw [signedAngle_of_pos A,signedAngle_of_pos B,signedAngle_of_pos C]
    exact three_angles_eq_two_pi A B C
  · rw [ite_eq_right hp]
    have ha : 0 < cross (Geometry.Basic.vsub (z j) (z i)) (Geometry.Basic.vsub (z k) (z i)) := by
      convert ho using 1; dsimp [orient,z,cross,Geometry.Basic.vsub]; ring
    rcases Geometry.UnitDiskVoronoi.VoronoiAngularCancellation.signed_triangle_turn ha ij jk ki with h | h
    · exact h
    exfalso
    apply hp
    have h1 := turn_lt_pi ij
    have h2 := turn_lt_pi jk
    have h3 := turn_lt_pi ki
    have A := cross_of_turn ij (by linarith)
    have B := cross_of_turn jk (by linarith)
    have C := cross_of_turn ki (by linarith)
    exact triangle_of_halfplanes ho (by simpa [z,translated_edge_cross] using A.le)
      (by simpa [z,translated_edge_cross] using B.le) (by simpa [z,translated_edge_cross] using C.le)

theorem choose_off_lines {n : ℕ} {d : Fin n → Point} (hinj : Function.Injective d)
    {U : Set Point} (hU : IsOpen U) (hu : U.Nonempty) : ∃ z ∈ U, OffSiteLines d z := by
  let I := {e : Fin n × Fin n // e.1 ≠ e.2}
  let line := fun e : I => lineThrough (d e.val.1) (d e.val.2) (hinj.ne e.property)
  obtain ⟨z,hz,avoid⟩ := exists_avoiding_curves_in_open (Finset.univ.image line) hU hu
  refine ⟨z,hz,fun i j hij hcol => ?_⟩
  let e : I := ⟨(i,j),hij⟩
  exact avoid (line e) (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)
    ((lineThrough_contains_iff _ _ z (hinj.ne hij)).mpr hcol)

theorem Orientation.positive_iff_mem {n : ℕ} {K : DiagramLabels n} {d : Fin n → Point}
    (a : Orientation K) (hpos : ∀ f,0 < tripleArea d (a.val f))
    {p : Point} (off : OffSiteLines d p) :
    (0 < ∑ e ∈ K.2,edgeTurn d p e) ↔ p ∈ ⋃ f,physicalTriangle d (a.val f) := by
  rw [← a.integral (edgeTurn d p) (fun e => by dsimp [edgeTurn]; rw [signedAngle_swap]; ring)]
  simp_rw [a.triangle_turn hpos off]
  rw [mem_iUnion]
  constructor
  · contrapose!
    intro hnone
    simp [hnone]
  · rintro ⟨f,hf⟩
    have hn (j : ↥K.1) (_ : j ∈ (Finset.univ : Finset ↥K.1)) :
        0 ≤ (if p ∈ physicalTriangle d (a.val j) then 2*Real.pi else 0) := by split <;> positivity
    have hle := Finset.single_le_sum hn (Finset.mem_univ f)
    rw [ite_eq_left hf] at hle
    linarith only [hle,Real.pi_pos]

/-- The entire union of original weak faces, including vertices and closed
edges, fills the closed region determined by the actual ordered owner rim. -/
theorem Orientation.fills_polygon {n : ℕ} {K : DiagramLabels n} {d : Fin n → Point}
    (a : Orientation K) (hpos : ∀ f,0 < tripleArea d (a.val f)) (hi : Function.Injective d) :
    (⋃ f,physicalTriangle d (a.val f)) = polygonDomain d K.2 := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨f,hf⟩ := mem_iUnion.mp hp
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let A := d (a.val f).1
    let B := d (a.val f).2.1
    let C := d (a.val f).2.2
    have H : 0 < orient A B C := hpos f
    have hu := strictTriangle_meets_open H Metric.isOpen_ball (Metric.mem_ball_self hε) hf
    obtain ⟨z,hz,off⟩ := choose_off_lines hi ((strictTriangle_isOpen A B C).inter Metric.isOpen_ball) hu
    have hm : z ∈ physicalTriangle d (a.val f) :=
      triangle_of_halfplanes H hz.1.1.le hz.1.2.1.le hz.1.2.2.le
    exact ⟨z,⟨off,(a.positive_iff_mem hpos off).mpr (mem_iUnion.mpr ⟨f,hm⟩)⟩,
      by simpa only [Metric.mem_ball,dist_comm] using hz.2⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun f => triangle_isClosed (hpos f))
    rintro p ⟨off,hw⟩
    exact (a.positive_iff_mem hpos off).mp hw

theorem Recurs.polygon_filling {M n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (R : Recurs d mark r K) (hm : CappedMinimum M n r d) :
    ∃ a : Orientation K, (∀ f,0 < tripleArea d (a.val f)) ∧
      (⋃ f,physicalTriangle d (a.val f))=polygonDomain d K.2 := by
  obtain ⟨a,h⟩ := R.original_orientation hm
  exact ⟨a,h,a.fills_polygon h hm.distinct⟩

end
end DiskCovering.N29.Lower.Classification
