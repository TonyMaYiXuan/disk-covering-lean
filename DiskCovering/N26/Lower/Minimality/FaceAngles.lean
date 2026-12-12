module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open Geometry.Basic (cross vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiPositiveStar
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped BigOperators Classical
noncomputable section

/-- Zero extension of the genuine corner angle of a Voronoi face. -/
def corner {n : ℕ} {c : Fin n → Point} (z : Fin n) (f : VoronoiFace c) : ℝ :=
  if hz : z ∈ f.val then faceAngle ⟨f,hz⟩ else 0

private theorem corner_sum_at_site {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z ∉ unitBoundaryCells c) :
    (∑ f : VoronoiFace c, corner z f) = 2 * Real.pi := by
  let P : VoronoiFace c → Prop := fun f => z ∈ f.val
  have hsub : (∑ f : IncidentFace c z, corner z f.val) =
      ∑ f ∈ Finset.univ.filter P, corner z f := by
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := P) (corner z))
  have hfull : (∑ f ∈ Finset.univ.filter P, corner z f) = ∑ f : VoronoiFace c, corner z f := by
    apply Finset.sum_subset (Finset.filter_subset P Finset.univ)
    intro f _ hf
    have hf' : z ∉ f.val := by simpa [P] using hf
    simp [corner,hf']
  rw [← hfull, ← hsub]
  calc
    _ = ∑ f : IncidentFace c z, faceAngle f := by
      apply Finset.sum_congr rfl
      intro f _
      simp [corner,f.property]
    _ = _ := angle_sum_eq_two_pi h hz

/-- The actual interior corners, counted by face on the left and by original site on the right. -/
theorem interior_corner_total {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) :
    (∑ f : VoronoiFace c, ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f) =
      ((Geometry.Rod.TwoLayerBoundaryCount.interiorSites c).card : ℝ) * (2 * Real.pi) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, 2 * Real.pi := by
      apply Finset.sum_congr rfl
      intro z hz
      exact corner_sum_at_site h (Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hz)
    _ = _ := by simp

/-- One named face of the original triangulation supplies its three genuine angles. -/
theorem corner_sum_on_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    (∑ z ∈ f.val, corner z f) = Real.pi := by
  let a := f.labels 0
  let b := f.labels 1
  let d := f.labels 2
  have hab : a ≠ b := f.labels.injective.ne (by decide)
  have had : a ≠ d := f.labels.injective.ne (by decide)
  have hbd : b ≠ d := f.labels.injective.ne (by decide)
  have hshape : f.val = {a,b,d} := by
    ext z
    simpa only [a,b,d,Finset.mem_insert,Finset.mem_singleton] using f.mem_iff_labels z
  have ang {u v w : Fin n} (hu : u ∈ f.val) (hvu : v ≠ u)
      (hwu : w ≠ u) (hvw : v ≠ w) (he : f.val = {u,v,w}) :
      corner u f = Geometry.Basic.VectorAngle.angle (vsub (c v) (c u)) (vsub (c w) (c u)) := by
    simp only [corner,dite_eq_left hu]
    exact faceAngle_eq_of_vertices ⟨f,hu⟩ hvu hwu hvw he
  have hA := ang (f.labels_mem 0) hab.symm had.symm hbd hshape
  have hB := ang (f.labels_mem 1) hbd.symm hab had.symm
    (show f.val = {b,d,a} by rw [hshape]; ext w; simp [or_comm,or_left_comm])
  have hD := ang (f.labels_mem 2) had hbd hab
    (show f.val = {d,a,b} by rw [hshape]; ext w; simp [or_comm,or_assoc])
  have hne : cross (vsub (c b) (c a)) (vsub (c d) (c a)) ≠ 0 :=
    h.no_three_collinear a b d hab hbd had
  rw [hshape]
  simpa [hab,had,hbd,hA,hB,hD,add_assoc] using
    (show corner a f + (corner b f + corner d f) = Real.pi by
      rw [hA,hB,hD,←add_assoc]
      exact Geometry.Basic.TriangleChordAngles.triangle_angle_sum hne)

/-- The angular excess is two pi whenever the chosen original faces number
exactly the genuine boundary owners. -/
theorem rim_angle_gap {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (rim : Finset (VoronoiFace c)) (hrim : rim.card = C.count) :
    (∑ f ∈ rim, ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f) -
      (∑ f ∈ (Finset.univ \ rim), (Real.pi -
        ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f)) = 2 * Real.pi := by
  let S := Geometry.Rod.TwoLayerBoundaryCount.interiorSites c
  let t := fun f : VoronoiFace c => ∑ z ∈ S, corner z f
  have ht : (∑ f, t f) = (S.card : ℝ) * (2 * Real.pi) := interior_corner_total h
  have hpart : (∑ f ∈ (Finset.univ \ rim), t f) + (∑ f ∈ rim, t f) = ∑ f, t f :=
    Finset.sum_sdiff (Finset.subset_univ rim)
  have hc := Geometry.Radial.BoundaryFaceOrientation.face_count C h hr
  have hb := C.count_eq_boundary_card
  have hi := Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card c
  have htype : Fintype.card (VoronoiFace c) = (voronoiFaces c).card := by
    change Fintype.card {f // f ∈ voronoiFaces c} = _
    simp
  have hcard : (Finset.univ \ rim).card + 2 = 2 * S.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ rim)
    rw [Finset.card_univ, htype, hrim] at hs
    change (Finset.univ \ rim).card + 2 = 2 * (Geometry.Rod.TwoLayerBoundaryCount.interiorSites c).card
    omega
  have hcast : (((Finset.univ \ rim).card : ℕ) : ℝ) + 2 = 2*(S.card : ℝ) := by
    exact_mod_cast hcard
  change (∑ f ∈ rim, t f) - (∑ f ∈ (Finset.univ \ rim), (Real.pi - t f)) = _
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linarith only [ht,hpart,congrArg (fun (x:ℝ) => x*Real.pi) hcast]

/-- Deleting the 15 distinct OOI faces from the genuine full face family yields the
signed excess of their interior angles over the outer angles of the other faces. -/
theorem fifteen_rim_angle_gap {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (hB : C.count = 15) (rim : Finset (VoronoiFace c)) (hrim : rim.card = 15) :
    (∑ f ∈ rim, ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f) -
      (∑ f ∈ (Finset.univ \ rim), (Real.pi -
        ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f)) = 2 * Real.pi :=
  rim_angle_gap C h hr rim (hrim.trans hB.symm)

/-- Signed shoelace area for all original faces, paired along their actual interior edges. -/
theorem owner_shoelace_eq_faces {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    (∑ e ∈ Geometry.Radial.BoundaryFaceOrientation.outerEdges C, cross (c e.1) (c e.2)/2) =
      ∑ f : VoronoiFace c, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  rw [← Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hr]
  have hsum := Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    (Finset.univ : Finset (VoronoiFace c))
    (fun f => Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f))
    (fun e => cross (c e.1) (c e.2)/2)
    (fun f _ g _ e hf hg => Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique h f g e hf hg)
    (by intro e _; dsimp [cross]; ring)
  simpa only [Geometry.UnitDiskVoronoi.VoronoiStarArea.area, Finset.sum_div] using hsum.symm

end
end DiskCovering.N26.Lower.Minimality
