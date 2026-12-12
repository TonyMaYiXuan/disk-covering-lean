module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.N28.Lower.Classification.FaceBudget
public import DiskCovering.N28.Lower.Classification.OwnerAreaSemantics
public import DiskCovering.N28.Lower.Classification.OwnerJensen
public import DiskCovering.N28.Root.ComparisonRadius
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
meta import DiskCovering.N28.Lower.Classification.OwnerAreaSemantics
meta import DiskCovering.N28.Lower.Classification.OwnerJensen
meta import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.FourStar15
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped BigOperators Classical

noncomputable section

private theorem link_bound (a b c d : Point) :
    2 * (cross a b + cross b c + cross c d + cross d a) ≤
      sqDist a b + sqDist b c + sqDist c d + sqDist d a := by
  unfold sqDist cross
  nlinarith only [sq_nonneg (a.1 - c.1 - (b.2 - d.2)),
    sq_nonneg (a.2 - c.2 + (b.1 - d.1)), sq_nonneg (a.1 + c.1 - b.1 - d.1),
    sq_nonneg (a.2 + c.2 - b.2 - d.2)]

private theorem star_area {n : ℕ} {c : Fin n → Point} {r : ℝ} (h : NormalizedCover c r)
    {z : Fin n} (hz : z ∉ unitBoundaryCells c) (hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = 4) :
    ∑ f : IncidentFace c z, area f.val ≤ 4 * r^2 := by
  obtain ⟨v, hd, ha⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area h hz hd
  have e (i : Fin 4) : finRotate 4 i = i+1 := finRotate_apply i
  have next₁ : (1 : Fin 4) + 1 = 2 := rfl
  have next₂ : (2 : Fin 4) + 1 = 3 := rfl
  have next₃ : (3 : Fin 4) + 1 = 0 := rfl
  simp only [e, Fin.sum_univ_four, zero_add, next₁, next₂, next₃] at ha
  rw [ha]
  have hquad := link_bound (c (v 0)) (c (v 1)) (c (v 2)) (c (v 3))
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  simp only [e, zero_add, next₁, next₂, next₃] at h0 h1 h2 h3
  linarith only [hquad, h0, h1, h2, h3]

private def witness : Classification.OwnerArea.Witness :=
  ⟨⟨20791169/100000000,2079117/10000000⟩, ⟨2445369/2500000,97814761/100000000⟩,
   ⟨317763/781250,8134733/20000000⟩, ⟨38936369/100000000,1946819/5000000⟩,
   ⟨4330127/2500000,173205081/100000000⟩⟩

private theorem cost :
    (15/2 : ℝ) * Classification.OwnerConvexity.areaTerm upperRadius (1/15) > 33 * A + 4 := by
  have hc : Classification.OwnerArea.check upperRadiusQ (1/15) (15/2) (99/4) 4 witness = true := by
    native_decide
  have hg := Classification.OwnerArea.sound hc
  rw [Classification.OwnerArea.gap_eq _ _ _ _ (by norm_num [upperRadiusQ])] at hg
  norm_num [upperRadius, A] at hg ⊢
  linarith only [hg]

/-- The 37-face budget excludes an actual four-face star. The actual
radius and private witnesses exclude lower degrees on the same sites. -/
theorem five_le {c : Fin 27 → Point} {r : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c upperRadius) (hr : NormalizedCover c r) (hp : PrivateWitnesses c r)
    (h15 : C.count = 15) (z : Fin 27) (hz : z ∉ unitBoundaryCells c) :
    5 ≤ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card := by
  by_contra! hdeg
  have hlo := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four hr hp z hz
  have hd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card = 4 := by omega
  have hstar := star_area h hz hd
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius, upperRadiusQ]
  have hpos : 0 < upperRadius := by norm_num [upperRadius, upperRadiusQ]
  have hF : (voronoiFaces c).card = 37 := by
    have := Geometry.Radial.BoundaryFaceOrientation.face_count C h hhalf
    omega
  have hc := incident_card_eq_neighbor_card h hz
  rw [hd] at hc
  have hrest_card : Fintype.card {f : VoronoiFace c // z ∉ f.val} = 33 := by
    have hparts := Fintype.card_subtype_compl (p := fun f : VoronoiFace c => z ∈ f.val)
    change Fintype.card {f : VoronoiFace c // z ∉ f.val} = _ at hparts
    rw [Fintype.card_coe, hF, hc] at hparts
    omega
  have hrest : ∑ f : {f : VoronoiFace c // z ∉ f.val}, area f.val ≤ 33 * A * upperRadius^2 := by
    calc
      _ ≤ ∑ _f : {f : VoronoiFace c // z ∉ f.val}, A * upperRadius^2 := by
        apply Finset.sum_le_sum
        intro f _
        have hh := Classification.FaceBudget.face_bound h f.val
        dsimp [A, area]
        linarith only [hh]
      _ = _ := by simp [hrest_card]; ring
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun f : VoronoiFace c => z ∈ f.val) area
  have hlo := Classification.OwnerJensen.lower_le_owner C h hpos (by norm_num [upperRadius,upperRadiusQ])
    (by norm_num [upperRadius,upperRadiusQ])
  rw [Classification.FaceBudget.owner_eq_faces C h hhalf, h15] at hlo
  have htotal : (∑ f : VoronoiFace c, area f) ≤ (33 * A + 4) * upperRadius^2 := by
    linarith only [hstar, hrest, hsplit]
  have hh : upperRadius^2 * (15 * Classification.OwnerConvexity.areaTerm upperRadius (1/15)) ≤
      2 * (∑ f : VoronoiFace c, area f) := by
    refine (by simpa only [Nat.cast_ofNat] using hlo : _ ≤ _).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    unfold area
    ring
  have hstrict := mul_lt_mul_of_pos_right cost (sq_pos_of_pos hpos)
  linarith only [htotal, hh, hstrict]

end
end DiskCovering.N28.Lower.Minimality.FourStar15
