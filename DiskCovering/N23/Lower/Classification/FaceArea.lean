module

public import DiskCovering.N23.Lower.Classification.DegreeCensus
public import DiskCovering.N23.Lower.Geometry.B13RingPrice

@[expose] public section

/-! Original positive face areas cancel to the original owner polygon.
The B13 analytic ring is constructed from the same centers and switches,
with its winding derived from the shared boundary-center theorem. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def faceArea (f : D.Face) : ℝ := triangleArea
  (D.center (f.labels 0)) (D.center (f.labels 1)) (D.center (f.labels 2))

def faceRadius (f : D.Face) : ℝ := length (vsub (D.witness f) (D.center (f.labels 0)))

theorem faceRadius_nonneg (f : D.Face) : 0 ≤ D.faceRadius f := length_nonneg _

theorem faceRadius_le_U (f : D.Face) : D.faceRadius f ≤ U :=
  (D.witness_rod_length f (f.labels_mem 0)).trans D.rho_lt.le

theorem faceRadius_equidistant (f : D.Face) {a : Fin D.m} (ha : a ∈ f.val) :
    sqDist (D.center a) (D.witness f) = (D.faceRadius f)^2 := by
  have h0 := D.witness_nearest f (f.labels_mem 0)
  have h1 := D.witness_nearest f ha
  rw [sqDist_swap]
  have he := le_antisymm (h1.2 (f.labels 0)) (h0.2 a)
  rw [he]
  exact (length_sq (vsub (D.witness f) (D.center (f.labels 0)))).symm

private theorem area_swap_last (a b c : Point) : triangleArea a c b = triangleArea a b c := by
  have he : cross (vsub c a) (vsub b a) = -cross (vsub b a) (vsub c a) := by
    unfold cross; ring
  simp only [triangleArea, he, abs_neg]

private theorem area_cycle (a b c : Point) : triangleArea b c a = triangleArea a b c := by
  have he : cross (vsub c b) (vsub a b) = cross (vsub b a) (vsub c a) := by
    unfold cross vsub; ring
  simp only [triangleArea, he]

theorem faceArea_eq (f : D.Face) {a b c : Fin D.m}
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    D.faceArea f = triangleArea (D.center a) (D.center b) (D.center c) := by
  rcases (f.mem_iff_labels a).mp ha with rfl | rfl | rfl <;>
    rcases (f.mem_iff_labels b).mp hb with rfl | rfl | rfl <;>
    rcases (f.mem_iff_labels c).mp hc with rfl | rfl | rfl
  all_goals try (first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hac rfl).elim)
  all_goals dsimp only [faceArea]
  all_goals first
    | (rw [area_swap_last]; done)
    | (rw [area_cycle]; done)
    | (rw [area_cycle, area_cycle]; done)
    | (rw [area_cycle, area_swap_last]; done)
    | rw [area_swap_last, area_cycle]

theorem faceArea_positive_triangle (f : D.Face) :
    D.faceArea f = triangleArea
      (D.center (positiveTriangle f).a) (D.center (positiveTriangle f).b)
      (D.center (positiveTriangle f).c) := by
  unfold positiveTriangle
  split_ifs
  · rfl
  · exact (area_swap_last _ _ _).symm

theorem faceArea_pos (f : D.Face) : 0 < D.faceArea f := by
  rw [D.faceArea_positive_triangle]
  have hp := positiveTriangle_positive D.normalizedCover f
  change 0 < |orient (D.center (positiveTriangle f).a)
    (D.center (positiveTriangle f).b) (D.center (positiveTriangle f).c)| / 2
  rw [abs_of_pos hp]
  positivity

theorem faceArea_integral (f : D.Face) :
    D.faceArea f = ∑ e ∈ directedEdges (positiveTriangle f),
      cross (D.center e.1) (D.center e.2) / 2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hp := positiveTriangle_positive D.normalizedCover f
  have hab : t.a ≠ t.b := ht.1.1
  have hbc : t.b ≠ t.c := ht.2.1.1
  have hca : t.c ≠ t.a := ht.2.2.1
  rw [D.faceArea_positive_triangle]
  change triangleArea (D.center t.a) (D.center t.b) (D.center t.c) =
    ∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2) / 2
  have he : cross (vsub (D.center t.b) (D.center t.a))
      (vsub (D.center t.c) (D.center t.a)) =
      cross (D.center t.a) (D.center t.b) + cross (D.center t.b) (D.center t.c) +
        cross (D.center t.c) (D.center t.a) := by unfold cross vsub; ring
  have hp' : 0 < cross (vsub (D.center t.b) (D.center t.a))
      (vsub (D.center t.c) (D.center t.a)) := hp
  have h1 : (t.a, t.b) ∉ ({(t.b, t.c), (t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact fun h => h.elim (fun h' => hab h'.1) (fun h' => hca h'.1.symm)
  have h2 : (t.b, t.c) ∉ ({(t.c, t.a)} : Finset (Fin D.m × Fin D.m)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    exact fun h => hbc h.1
  unfold triangleArea
  rw [abs_of_pos hp', he]
  dsimp only [directedEdges]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

theorem area_sum_eq_owner_shoelace :
    (∑ f, D.faceArea f) = ∑ i : Fin D.B,
      cross (D.center (D.boundary.owner i))
        (D.center (D.boundary.owner (D.boundary.next i))) / 2 := by
  have h := sum_faces_eq_boundary (Finset.univ : Finset D.Face)
    (fun f => directedEdges (positiveTriangle f))
    (fun e => cross (D.center e.1) (D.center e.2) / 2)
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (by rintro ⟨u, v⟩ _; dsimp only [Prod.swap, cross]; ring)
  simp_rw [← D.faceArea_integral] at h
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer
    D.boundary D.normalizedCover D.rho_half] at h
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges, Finset.sum_image] at h
  · exact h
  · intro i _ j _ he
    exact D.owner_injective (congrArg Prod.fst he)

def owner13 (hB : D.B = 13) (i : Fin 13) : Fin D.m :=
  D.boundary.owner (Fin.cast hB.symm i)

theorem owner13_next (hB : D.B = 13) (i : Fin 13) :
    D.owner13 hB (finRotate 13 i) =
      D.boundary.owner (D.boundary.next (Fin.cast hB.symm i)) := by
  apply congrArg D.boundary.owner
  apply Fin.ext
  simp only [Fin.val_cast, DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hB]

def b13Ring (hB : D.B = 13) : DiskCovering.N23.Lower.Geometry.B13RingPrice.Ring where
  center := fun i => D.center (D.owner13 hB i)
  next := finRotate 13
  witness := fun i => D.boundary.switch (Fin.cast hB.symm i)
  center_disk := by
    intro i
    have h := D.radial_wall (D.owner13 hB i)
    nlinarith [sq_nonneg D.rho]
  witness_unit := fun i => D.boundary.switch_unit (Fin.cast hB.symm i)
  left_rod := by
    intro i
    have h := cell_distance_le D.covering (D.boundary.switch_cells (Fin.cast hB.symm i)).1
    have hsq : D.rho^2 ≤ U^2 := by nlinarith [D.radius_nonneg, D.rho_lt, U_pos]
    exact h.trans hsq
  right_rod := by
    intro i
    rw [D.owner13_next]
    have h := cell_distance_le D.covering (D.boundary.switch_cells (Fin.cast hB.symm i)).2
    have hsq : D.rho^2 ≤ U^2 := by nlinarith [D.radius_nonneg, D.rho_lt, U_pos]
    exact h.trans hsq
  winding := by
    have h := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one
      D.boundary D.normalizedCover D.rho_half
    simp only [DiskCovering.Geometry.Basic.SignedAngle.turn, ← Finset.sum_div] at h
    have he := Equiv.sum_comp (finCongr hB.symm)
      (fun i => DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner i))
        (D.center (D.boundary.owner (D.boundary.next i))))
    have hv : (∑ i : Fin D.B, DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner i))
        (D.center (D.boundary.owner (D.boundary.next i)))) = 2*Real.pi := by
      have hh := (div_eq_iff (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp h
      simpa only [one_mul] using hh
    rw [← he] at hv
    simp_rw [D.owner13_next]
    exact hv

theorem b13Ring_area_eq (hB : D.B = 13) :
    (D.b13Ring hB).area = ∑ f, D.faceArea f := by
  rw [D.area_sum_eq_owner_shoelace]
  have he := Equiv.sum_comp (finCongr hB.symm)
    (fun i => cross (D.center (D.boundary.owner i))
      (D.center (D.boundary.owner (D.boundary.next i))) / 2)
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  have hp := (D.b13Ring hB).cross_pos i
  have hp' : 0 < cross (D.center (D.owner13 hB i))
      (D.center (D.owner13 hB (finRotate 13 i))) := hp
  change |cross (vsub (D.center (D.owner13 hB i)) (0,0))
      (vsub (D.center (D.owner13 hB (finRotate 13 i))) (0,0))| / 2 = _
  have hv (p : Point) : vsub p (0,0) = p := by ext <;> simp [vsub]
  rw [hv, hv, abs_of_pos hp', D.owner13_next]
  rfl

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
