module

public import DiskCovering.N15.Lower.Classification.StrictCover
public import DiskCovering.Geometry.Basic.TriangleCoverage
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle

@[expose] public section

/-!
Strict affine support for actual Voronoi faces, and the exclusion of an
outer vertex from any actual face whose triangle contains the origin.
The barycentric coordinates here refer to the three real center labels of
the actual face; no supplied mesh or independently chosen rods occur.
-/

namespace DiskCovering.N15.Lower.Classification
open Geometry.Basic (InTriangle PreparedCover length length_le_of_sq_le length_vsub_triangle sqNorm sqNorm_nonneg vsub weighted_sqDist_identity)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

noncomputable section

structure FaceCombination {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) (p : Point) where
  weight : Fin 3 → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  sum_one : (∑ i, weight i) = 1
  x_coordinate : (∑ i, weight i * (C.center (f.labels i)).1) = p.1
  y_coordinate : (∑ i, weight i * (C.center (f.labels i)).2) = p.2

theorem faceCombination_of_inTriangle {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) {p : Point}
    (hp : InTriangle (C.center (f.labels 0)) (C.center (f.labels 1))
      (C.center (f.labels 2)) p) : Nonempty (FaceCombination C f p) := by
  obtain ⟨w, hw, hs, hx, hy⟩ := hp
  have he : ![C.center (f.labels 0), C.center (f.labels 1), C.center (f.labels 2)] =
      (fun i : Fin 3 => C.center (f.labels i)) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at hx hy
  exact ⟨⟨w, hw, hs, hx, hy⟩⟩

def faceSquareRadius {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) : ℝ :=
  sqDist (C.faceWitness f) (C.center (f.labels 0))

theorem faceSquareRadius_le {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) : faceSquareRadius C f ≤ ρ ^ 2 :=
  C.faceWitness_rods f (f.labels_mem 0)

theorem faceSquareRadius_eq {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) (i : Fin 3) :
    sqDist (C.faceWitness f) (C.center (f.labels i)) = faceSquareRadius C f :=
  C.faceWitness_equal_distance f (f.labels_mem i) (f.labels_mem 0)

theorem faceSquareRadius_le_other {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) (i : Fin C.m) :
    faceSquareRadius C f ≤ sqDist (C.faceWitness f) (C.center i) :=
  (C.faceWitness_nearest f (f.labels_mem 0)).2 i

/-- All three face owners, and only those three, lie on its nearest-point
circle.  Thus every other physical center has a strict support gap. -/
theorem faceSquareRadius_lt_other {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) {i : Fin C.m}
    (hi : i ∉ f.val) :
    faceSquareRadius C f < sqDist (C.faceWitness f) (C.center i) := by
  have howner := C.faceWitness_nearest f (f.labels_mem 0)
  have hle := faceSquareRadius_le_other C f i
  apply lt_of_le_of_ne hle
  intro he
  have hcell : VoronoiCell C.center i (C.faceWitness f) := by
    refine ⟨howner.1, ?_⟩
    intro j
    rw [← he]
    exact howner.2 j
  exact hi ((f.owners_iff C.general_position.no_three
    C.general_position.no_four C.general_position.no_boundary_three i).mp hcell)

namespace FaceCombination
open Geometry.Basic (PreparedCover sqNorm_nonneg vsub weighted_sqDist_identity)

variable {budget : ℕ} {ρ : ℝ} {C : PreparedCover budget ρ}
  {f g : C.Face} {p : Point}

def energy (H : FaceCombination C f p) : ℝ :=
  ∑ i, H.weight i * sqDist p (C.center (f.labels i))

theorem weighted_distance_identity (H : FaceCombination C f p) (q : Point) :
    H.energy = (∑ i, H.weight i * sqDist q (C.center (f.labels i))) - sqDist p q :=
  weighted_sqDist_identity Finset.univ H.weight (fun i => C.center (f.labels i)) q p
    H.sum_one H.x_coordinate H.y_coordinate

theorem own_witness_energy (H : FaceCombination C f p) :
    H.energy = faceSquareRadius C f - sqDist p (C.faceWitness f) := by
  rw [H.weighted_distance_identity (C.faceWitness f)]
  have he : (∑ i, H.weight i * sqDist (C.faceWitness f) (C.center (f.labels i))) =
      faceSquareRadius C f := by
    simp_rw [faceSquareRadius_eq C f]
    rw [← Finset.sum_mul, H.sum_one, one_mul]
  rw [he]

theorem energy_nonneg (H : FaceCombination C f p) : 0 ≤ H.energy :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (H.nonnegative i)
    (sqNorm_nonneg (vsub p (C.center (f.labels i)))))

/-- A common point cannot be strictly above the lifted support of one
face and at the same time below the support of the other face. -/
theorem energy_le (F : FaceCombination C f p) (G : FaceCombination C g p) :
    F.energy ≤ G.energy := by
  rw [F.own_witness_energy, G.weighted_distance_identity (C.faceWitness f)]
  have he : faceSquareRadius C f = ∑ i, G.weight i * faceSquareRadius C f := by
    rw [← Finset.sum_mul, G.sum_one, one_mul]
  have hl : faceSquareRadius C f ≤
      ∑ i, G.weight i * sqDist (C.faceWitness f) (C.center (g.labels i)) := by
    rw [he]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (faceSquareRadius_le_other C f (g.labels i)) (G.nonnegative i)
  linarith

/-- Positive barycentric mass at an intersection is carried only by
labels common to both actual faces.  This is the strict affine-support
intersection theorem needed by the real straight-line mesh. -/
theorem positive_weight_in_common_face
    (F : FaceCombination C f p) (G : FaceCombination C g p)
    (j : Fin 3) (hj : 0 < G.weight j) : g.labels j ∈ f.val := by
  by_contra hnot
  have hstrict := faceSquareRadius_lt_other C f hnot
  have hsum : (∑ i, G.weight i * faceSquareRadius C f) <
      ∑ i, G.weight i * sqDist (C.faceWitness f) (C.center (g.labels i)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left
        (faceSquareRadius_le_other C f (g.labels i)) (G.nonnegative i)
    · exact ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hstrict hj⟩
  rw [← Finset.sum_mul, G.sum_one, one_mul] at hsum
  have hF := F.own_witness_energy
  have hG := G.weighted_distance_identity (C.faceWitness f)
  have hreverse := G.energy_le F
  linarith

theorem zero_weight_outside_common_face
    (F : FaceCombination C f p) (G : FaceCombination C g p)
    (j : Fin 3) (hj : g.labels j ∉ f.val) : G.weight j = 0 := by
  apply le_antisymm
  · by_contra! hp
    exact hj (F.positive_weight_in_common_face G j hp)
  · exact G.nonnegative j

theorem faces_equal_of_positive_intersection
    (F : FaceCombination C f p) (G : FaceCombination C g p)
    (hG : ∀ j, 0 < G.weight j) : f = g := by
  have hsub : g.val ⊆ f.val := by
    intro i hi
    rcases (g.mem_iff_labels i).mp hi with rfl | rfl | rfl
    · exact F.positive_weight_in_common_face G 0 (hG 0)
    · exact F.positive_weight_in_common_face G 1 (hG 1)
    · exact F.positive_weight_in_common_face G 2 (hG 2)
  have he : g.val = f.val := Finset.eq_of_subset_of_card_le hsub
    (by rw [f.card, g.card])
  exact Subtype.ext he.symm

theorem no_intersection_of_disjoint_labels
    (F : FaceCombination C f p) (G : FaceCombination C g p)
    (hfg : Disjoint f.val g.val) : False := by
  have hsum : 0 < ∑ i, G.weight i := by rw [G.sum_one]; norm_num
  obtain ⟨j, _, hj⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => G.nonnegative i)).mp hsum
  exact Finset.disjoint_left.mp hfg
    (F.positive_weight_in_common_face G j hj) (g.labels_mem j)

theorem point_within_face_witness (H : FaceCombination C f p) :
    sqDist p (C.faceWitness f) ≤ ρ ^ 2 := by
  have he := H.own_witness_energy
  have hn := H.energy_nonneg
  have hb := faceSquareRadius_le C f
  linarith

end FaceCombination

/-- If an actual face contains the origin, its three actual center labels
are all nonowners.  The result uses the same face witness and the real
boundary contact of an owner; no global triangulation is assumed. -/
theorem origin_face_has_no_boundary_owner {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (hρ : ρ < 1 / 3)
    (f : C.Face) (H : FaceCombination C f (0, 0))
    {i : Fin C.m} (hi : i ∈ f.val) : i ∉ C.boundaryOwners := by
  intro hboundary
  have hbase := H.point_within_face_witness
  have hrod := C.faceWitness_rods f hi
  have hrod' : sqDist (C.center i) (C.faceWitness f) ≤ ρ ^ 2 := by
    have he : sqDist (C.center i) (C.faceWitness f) =
        sqDist (C.faceWitness f) (C.center i) := by unfold sqDist; ring
    rw [he]
    exact hrod
  have hcenter : sqDist (0, 0) (C.center i) ≤ 4 * ρ ^ 2 :=
    Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hbase hrod'
  obtain ⟨q, hq, hcell⟩ : ∃ q, sqNorm q = 1 ∧ VoronoiCell C.center i q := by
    simpa only [Geometry.Basic.PreparedCover.boundaryOwners, unitBoundaryCells,
      Finset.mem_filter, Finset.mem_univ, true_and] using hboundary
  have hqrod := cell_distance_le C.cover hcell
  have hρ0 := C.cover.1
  have hlen1 : length (vsub q (C.center i)) ≤ ρ :=
    length_le_of_sq_le hρ0 hqrod
  have hlen2 : length (vsub (C.center i) (0, 0)) ≤ 2 * ρ := by
    apply length_le_of_sq_le (by positivity)
    change sqDist (C.center i) (0, 0) ≤ (2 * ρ) ^ 2
    have he : sqDist (C.center i) (0, 0) = sqDist (0, 0) (C.center i) := by
      unfold sqDist
      ring
    rw [he]
    nlinarith
  have hlenq : length (vsub q (0, 0)) = 1 := by
    have he : vsub q (0, 0) = q := by ext <;> simp [vsub]
    rw [he, length, hq, Real.sqrt_one]
  have htriangle := length_vsub_triangle q (C.center i) (0, 0)
  rw [hlenq] at htriangle
  linarith

end
end DiskCovering.N15.Lower.Classification
