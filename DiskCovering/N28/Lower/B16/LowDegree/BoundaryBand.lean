module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.BoundaryBand
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open Classification.AnnularReading B15.BoundaryBand
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem remainder (h16 : C.count=16) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) :
    (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2-
    (∑ i,shoelace (d (C.owner i)) (d (C.owner (C.next i))) (d (tip A i))) ≤
      22*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ)*upperRadius^2 := by
  let Q := Finset.univ.image (ordinary A)
  have hQ : Q.card=16 := by
    rw [Finset.card_image_of_injective _ (ordinary_inj A ho),Finset.card_univ,Fintype.card_fin,h16]
  have hi := Classification.FaceBudget.owner_eq_faces C hn (by norm_num [upperRadius,upperRadiusQ])
  rw [hi,Finset.sum_div]
  simp_rw [area_face A]
  have hr : ∑ i,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A i)=∑ f∈Q,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f :=
    (Finset.sum_image (fun _ _ _ _ he => ordinary_inj A ho he)).symm
  rw [hr]
  have cnt := face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have allC : Fintype.card (VoronoiFace d)=38 := by rw [Fintype.card_coe]; omega
  have cq : (Finset.univ \ Q).card=22 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hQ,allC]
  have partition := Finset.sum_sdiff (Finset.subset_univ Q) (f:=fun f => Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)
  have cone (f : VoronoiFace d) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ)*upperRadius^2 := by
    have h := Classification.FaceBudget.face_bound hn f
    calc
      Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤ (3 * Real.sqrt 3 / 2 * upperRadius ^ 2) / 2 :=
        div_le_div_of_nonneg_right h (by norm_num)
      _ = 3 * Real.sqrt 3 / 4 * upperRadius ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
  have hs := Finset.sum_le_sum (s:=Finset.univ \ Q) (fun f _ => cone f)
  rw [Finset.sum_const,cq] at hs
  change (∑ f,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)-(∑ f∈Q,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤_
  simpa only [nsmul_eq_mul,Nat.cast_ofNat,mul_assoc] using
    (show (∑ f,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)-(∑ f∈Q,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤(22:Nat) • ((DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2) by linarith only [partition,hs])

def edgePerm {rev : Bool} (O : Reading 16 C.count rev) : Fin 16≃Fin C.count :=
  if rev then (finRotate 16).trans O.map else O.map

theorem edgePerm_apply {rev : Bool} (O : Reading 16 C.count rev) (i : Fin 16) :
    edgePerm O i=O.edge i := by cases rev <;> rfl

theorem reflected_face {rev : Bool} (O : Reading 16 C.count rev) (j : Fin 16) :
    shoelace (reflected rev (d (C.owner (O.map j))))
      (reflected rev (d (C.owner (O.map (finRotate 16 j)))))
      (reflected rev (d (tip A (O.edge j))))=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A (O.edge j)) := by
  have st := O.step j
  rw [←area_face A]
  cases rev
  · change O.map (finRotate 16 j)=finRotate _ (O.map j) at st
    simp only [reflected,Classification.AnnularReading.Reading.edge,Bool.false_eq_true,ite_false,st,(boundary_next_eq_finRotate C)]
  · change finRotate _ (O.map (finRotate 16 j))=O.map j at st
    simp only [reflected,Classification.AnnularReading.Reading.edge,ite_true,(boundary_next_eq_finRotate C),st,shoelace,reflect_cross]
    dsimp [cross]; ring

theorem oriented_remainder {rev : Bool} (O : Reading 16 C.count rev)
    (h16 : C.count=16) (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) :
    let p := fun i => reflected rev (d (C.owner (O.map i)))
    (∑ i,cross (p i) (p (finRotate 16 i)))/2-
      (∑ i,shoelace (p i) (p (finRotate 16 i)) (reflected rev (d (tip A (O.edge i))))) ≤
      22*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  dsimp only
  have h := remainder A h16 ho hn
  simp_rw [reflected_face A O]
  rw [area_read O (fun j => d (C.owner j))]
  simp_rw [←edgePerm_apply O]
  rw [(edgePerm O).sum_comp (fun j => Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A j))]
  simpa only [←(boundary_next_eq_finRotate C),area_face A] using h

end
end DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand
