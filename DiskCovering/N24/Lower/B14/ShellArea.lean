module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Geometry.CentralPatch.EightShellCore
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
noncomputable section
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralBarrier
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators Classical

/-- A universal area cap proved from the actual faces' witnesses and the
supporting-angle inequality at π/3, where the supporting slope vanishes. -/
theorem original_face_area_le {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) : area f ≤ A*r^2 := by
  let g : IncidentFace c (f.labels 0) := ⟨f,f.labels_mem 0⟩
  have hangle : faceAngle g ∈ Set.Icc (0 : ℝ) Real.pi :=
    angle_mem_Icc (ray₀ g) (ray₁ g)
  have hsupport := supporting (a := Real.pi/3) ⟨by positivity,le_rfl⟩ hangle
  have hslope : Geometry.UnitDiskVoronoi.VoronoiStarArea.slope (Real.pi/3) = 0 := by
    rw [Geometry.UnitDiskVoronoi.VoronoiStarArea.slope, Real.cos_pi_div_three]; norm_num
  have hheight : height (Real.pi/3) = A := by
    rw [height,Real.sin_pi_div_three,Real.cos_pi_div_three,A]; ring
  rw [hslope,hheight,zero_mul,add_zero] at hsupport
  calc
    area f ≤ |cross (ray₀ g) (ray₁ g)|/2 := area_at_site h g
    _ ≤ r^2 * height (faceAngle g) := one_triangle h g
    _ ≤ r^2 * A := mul_le_mul_of_nonneg_left hsupport (sq_nonneg r)
    _ = _ := mul_comm _ _

theorem coarse_A : A ≤ (1299038106 : ℝ)/1000000000 := by
  unfold A
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith only [hs, Real.sqrt_nonneg 3,
    sq_nonneg (Real.sqrt 3 - 1732050808/1000000000)]

/-- The signed boundary of the actual central patch counts each inside
triangle exactly once. All common oriented edges cancel. -/
theorem shell_area_eq_sum {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} (S : Data c Q) :
    (∑ i : Fin S.size, cross (c (S.vertex i)) (c (S.vertex (finRotate S.size i))))/2 =
      ∑ f ∈ faces c Q, area f := by
  let edgeWeight : Fin n×Fin n → ℝ := fun e => cross (c e.1) (c e.2)
  have hedge (e : Fin n×Fin n) : edgeWeight e + edgeWeight e.swap = 0 := by
    dsimp [edgeWeight,cross]
    ring
  have hsum := sum_faces_eq_boundary (faces c Q) (fun f => directedEdges (positiveTriangle f))
    edgeWeight (fun f _ g _ e hf hg => directed_edge_unique h f g e hf hg) (fun e _ => hedge e)
  change _ = ∑ e ∈ rim c Q, edgeWeight e at hsum
  rw [S.rim_complete,Finset.sum_image] at hsum
  · rw [← hsum]
    dsimp [area,edgeWeight]
    rw [Finset.sum_div]
  · intro i _ j _ he
    exact S.vertex.injective (congrArg Prod.fst he)

/-- The shell budget applies to a possibly nonconvex boundary. -/
theorem actual_shell_area {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} (S : Data c Q) :
    (∑ i : Fin S.size, cross (c (S.vertex i)) (c (S.vertex (finRotate S.size i))))/2 ≤
      ((faces c Q).card : ℝ)*A*r^2 := by
  rw [shell_area_eq_sum h S]
  calc
    _ ≤ ∑ _f ∈ faces c Q,A*r^2 := Finset.sum_le_sum (fun f _ => original_face_area_le h f)
    _ = _ := by simp [mul_assoc]

theorem central_face_card {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    (faces c Q).card = (Geometry.CentralPatch.CentralPatchEuler.faceSets c Q).card := by
  let e : ↥(faces c Q) ≃ Geometry.CentralPatch.CentralPatchEuler.PatchFace c Q :=
    { toFun := fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩
      invFun := fun f => ⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr e).trans (Geometry.CentralPatch.CentralPatchEuler.face_card c Q))

/-- In both B14 no-leaf layers all ten nonowners belong to this central
block. Euler's relation gives ten faces for an eight-shell and nine for a nine-shell. -/
theorem complete_shell_budget {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcount : (originalBlock root).card = 10) (S : Data c (originalBlock root)) :
    (∑ i : Fin S.size, cross (c (S.vertex i)) (c (S.vertex (finRotate S.size i))))/2 ≤
      ((18 - S.size : ℕ) : ℝ) * (1299038106/1000000000) * r^2 := by
  have h3 : 3 ≤ (originalBlock root).card := by omega
  have hc := Geometry.CentralPatch.CentralPatchEuler.face_count h root hroot hdeep h3 S
  rw [← central_face_card] at hc
  have hcard : (faces c (originalBlock root)).card = 18 - S.size := by omega
  have hb := actual_shell_area h S
  rw [hcard] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left coarse_A (Nat.cast_nonneg _)) (sq_nonneg r))

/-- The same prepared disk supplies an actual deep site covering the origin.
In a two-deep disk the finite certificate must handle both possible labels. -/
theorem deep_origin_rod {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (h : D.rho < 1/4) :
    ∃ i ∈ deepSites D.center, sqNorm (D.center i) ≤ D.rho^2 := by
  let : NeZero D.m := ⟨Nat.ne_of_gt D.positive⟩
  obtain ⟨i,hi,hcell⟩ := deep_contains_origin (L := 1/2) D.covering h
    (by norm_num) (by norm_num) (by linarith)
  refine ⟨i,hi,?_⟩
  simpa [sqNorm,sqDist] using cell_distance_le D.covering hcell

end
end DiskCovering.N24.Lower.B14
