module

public import DiskCovering.N22.Lower.Classification.ActualFaceCones
public import DiskCovering.N22.Lower.Classification.MarkedCapacity
public import DiskCovering.N22.Lower.Classification.InnerEar
public import DiskCovering.N22.Lower.Geometry.CircleChordBudget

@[expose] public section

/-! The complete inner-wheel resource comes from the actual face set.
The central star uses the same origin-covering site as the physical parent
classification. Its face witnesses are the actual equidistant Voronoi
vertices; angle packing is derived from their empty-circle inequalities. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.N22.Lower.Geometry.CircleChordBudget DiskCovering.Geometry.Circle.ThreeNeighborDisks DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem actual_face_chord_budget {q : ℕ} (hq : 0<q)
    (x : Fin D.m) (face : Fin q → D.Face) (a b : Fin q → Fin D.m)
    (hface : ∀ i, (face i).val={x,a i,b i}) (hinj : Function.Injective face) :
    (∑ i : Fin q, chordTurn DiskCovering.N22.Lower.Residual.U (D.center (a i)) (D.center (b i)))≤2 := by
  have hu : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hterm (i : Fin q) : chordTurn DiskCovering.N22.Lower.Residual.U (D.center (a i)) (D.center (b i))≤
      angle (vsub (D.center (a i)) (D.center x))
        (vsub (D.center (b i)) (D.center x))/Real.pi := by
    have hd := D.actual_triangle_distinct (face i) (hface i)
    have hc := D.prepared.general_position.no_three x (a i) (b i)
      hd.1 hd.2.2 hd.2.1
    apply chordTurn_le_angle hu hc
    have hx : x∈(face i).val := by rw [hface i]; simp
    have ha : a i∈(face i).val := by rw [hface i]; simp
    have hb : b i∈(face i).val := by rw [hface i]; simp
    exact ⟨D.witness (face i),D.witness_equal_distance (face i) hx ha,
      D.witness_equal_distance (face i) hx hb,D.witness_rod_U (face i) hx⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hangle := D.actual_face_angles_sum_le_two_pi hq x face a b hface hinj
  rw [← Finset.sum_div] at hsum
  have hdiv := div_le_div_of_nonneg_right hangle Real.pi_pos.le
  have htwo : (2*Real.pi)/Real.pi=(2:ℝ) := by field_simp [Real.pi_ne_zero]
  exact hsum.trans (hdiv.trans_eq htwo)

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

def fullWheelFace (h : C.FullWheel) (i : Fin C.cycle.length) : D.Face :=
  Classical.choose (h i)

theorem fullWheelFace_eq (h : C.FullWheel) (i : Fin C.cycle.length) :
    (C.fullWheelFace h i).val=
      {D.originSite,C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i)} :=
  Classical.choose_spec (h i)

theorem fullWheelFace_injective (h : C.FullWheel)
    (hoff : D.originSite∉C.cycleVertices) : Function.Injective (C.fullWheelFace h) := by
  intro i j hij
  have hne (k : Fin C.cycle.length) : C.cycle.vertex k≠D.originSite := by
    intro he
    exact hoff ((C.mem_cycleVertices _).mpr ⟨k,he⟩)
  have hsets := congrArg Subtype.val hij
  rw [C.fullWheelFace_eq,C.fullWheelFace_eq] at hsets
  have hi : C.cycle.vertex i∈
      ({D.originSite,C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j)} :
        Finset (Fin D.m)) := by rw [← hsets]; simp
  have hnext : C.cycle.vertex (finRotate C.cycle.length i)∈
      ({D.originSite,C.cycle.vertex j,C.cycle.vertex (finRotate C.cycle.length j)} :
        Finset (Fin D.m)) := by rw [← hsets]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,hne,false_or] at hi hnext
  rcases hi with he | he
  · exact C.cycle.vertex_injective he
  · rcases hnext with hn | hn
    · have hreverse :
          (C.cycle.vertex (finRotate C.cycle.length i),C.cycle.vertex i)∈(DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D) := by
        simpa only [he,hn] using C.cycle.edge_mem j
      exact False.elim ((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_simple D).2 _ (C.cycle.edge_mem i) hreverse)
    · exact (finRotate C.cycle.length).injective (C.cycle.vertex_injective hn)

/-- The complete-star curvature resource at the fixed exact upper radius.
The hypothesis is only presence of the corresponding true Voronoi faces.
-/
theorem full_wheel_chord_budget (h : C.FullWheel)
    (hoff : D.originSite∉C.cycleVertices) :
    (∑ i : Fin C.cycle.length, chordTurn DiskCovering.N22.Lower.Residual.U (C.edgeStart i) (C.edgeEnd i))≤2 :=
  D.actual_face_chord_budget C.cycle.length_pos D.originSite (C.fullWheelFace h)
    C.cycle.vertex (fun i => C.cycle.vertex (finRotate C.cycle.length i))
    (C.fullWheelFace_eq h) (C.fullWheelFace_injective h hoff)

theorem d1_full_wheel_chord_budget (hB : D.B=13) (hk : C.cycle.length=8)
    (h : C.FullWheel) :
    (∑ i : Fin C.cycle.length, chordTurn DiskCovering.N22.Lower.Residual.U (C.edgeStart i) (C.edgeEnd i))≤2 :=
  C.full_wheel_chord_budget h (C.thirteen_eight_origin_off hB hk)

theorem d3_full_wheel_chord_budget (hB : D.B=14) (hk : C.cycle.length=7)
    (h : C.FullWheel) :
    (∑ i : Fin C.cycle.length, chordTurn DiskCovering.N22.Lower.Residual.U (C.edgeStart i) (C.edgeEnd i))≤2 :=
  C.full_wheel_chord_budget h (C.fourteen_seven_origin_off hB hk)

end ActualAngularCycle
end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
