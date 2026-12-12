module

public import DiskCovering.N28.Lower.B17.OriginalPortShape
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B17.TwoDeep
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open B16.LowDegree.DeepPayment (patch outerArea patch_sum)
open ClippedNinePorts.PortLinks
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def ownerPolygon (C : BoundaryCycle d) : ℝ := (∑ i,cross (d (C.owner i)) (d (C.owner (C.next i))))/2

def clippedPolygon (C : BoundaryCycle d) (E : OwnerFace d) : ℝ := ownerPolygon C-area E.val

export B16.LowDegree.DeepPayment (deep_subset charge_faces)

include A in
private theorem charge_set {z : Fin 28} (T : Finset (VoronoiFace d))
    (hh : ∀ f : VoronoiFace d,z∈f.val → f∈T) :
    (∑ f∈T,area f) + B16.LowDegree.DeepPayment.deficit d σ z ≤ T.card*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2) :=
  charge_faces A.diagram.normalized T hh

private theorem eleven (h17 : C.count=17) (h9 : A.rim.size=9) (hQ : originalBlock A.root=interiorSites d) :
    (patch A).card=11 := by
  have hmap : (patch A).image Subtype.val = faceSets d (originalBlock A.root) := by
    ext t
    constructor
    · rintro hm
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hm
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · rintro hm
      obtain ⟨ht,hq⟩:=Finset.mem_filter.mp hm
      exact Finset.mem_image.mpr ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  have hi:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h17,←hQ] at hi
  have hf:=A.faces
  rw [h9] at hf
  rw [←Finset.card_image_of_injective (patch A) Subtype.val_injective,hmap]
  omega

/-- Removing the actual three-owner triangle leaves 36 faces. The actual
shell encloses eleven faces. Both contain every face of the paid deep star. -/
theorem actual_polygons {x y z : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9)
    (hd : deepSites d={x,y}) (hne : x≠y) (hz : z∈deepSites d) (hu : σ<upperRadius) (E : OwnerFace d) :
    clippedPolygon C E + B16.LowDegree.DeepPayment.deficit d σ z ≤ 36*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2) ∧
    outerArea A + B16.LowDegree.DeepPayment.deficit d σ z ≤ 11*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2) := by
  have hr : σ<1/2 := hu.trans (by norm_num [upperRadius,upperRadiusQ])
  have hI:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have hn:=A.diagram.normalized
  have he : z∉E.val.val := fun h=>hI (E.property h)
  let T:=(Finset.univ : Finset (VoronoiFace d)).erase E.val
  have H:=charge_set A (z:=z) T (by
    intro f hf
    exact Finset.mem_erase.mpr ⟨fun eq=>he (eq ▸ hf),Finset.mem_univ _⟩)
  have ht : Fintype.card (VoronoiFace d)=37 := by
    rw [Fintype.card_coe]
    have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn hr
    omega
  have hsize : T.card=36 := by
    change (Finset.univ.erase E.val).card = 36
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ht]
  rw [hsize] at H
  have hsum:=Finset.sum_erase_add (Finset.univ : Finset (VoronoiFace d)) area (Finset.mem_univ E.val)
  change (∑ f∈T,area f)+area E.val=∑ f : VoronoiFace d,area f at hsum
  have hown : ownerPolygon C=∑ f : VoronoiFace d,area f := by
    rw [ownerPolygon,Classification.FaceBudget.owner_eq_faces C hn hr,Finset.sum_div]
    rfl
  have K:=charge_set A (z:=z) (patch A) (deep_subset A hz)
  rw [patch_sum A,eleven A h17 h9 (saturated17 A h17 h9 hd hne)] at K
  refine ⟨?_,by simpa using K⟩
  unfold clippedPolygon
  rw [hown]
  norm_num only [Nat.cast_ofNat] at H
  linarith only [H,hsum]

private theorem amount (e : Entry) (s : Shape) (h : Fits e s) : e.debt≤11960 := by
  have one (k : Nat) : degreeLoss k≤11960 := by
    unfold degreeLoss
    split <;> decide
  exact h.1.trans (max_le (one _) (one _))

theorem price_caps {x y z : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9)
    (hd : deepSites d={x,y}) (hne : x≠y) (hz : z∈deepSites d) (hu : σ<upperRadius) (E : OwnerFace d)
    (shape : Shape) (e : Entry) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) (hf : Fits e shape) (har : areaFits e r=true)
    (hpaid : (e.debt:ℝ)/10000*σ^2≤B16.LowDegree.DeepPayment.deficit d σ z) :
    ∃ p s : ℚ, ∃ rest,r.charges.filterMap cap=p::s::rest ∧
      clippedPolygon C E ≤ (p:ℝ)*upperRadius^2 ∧ outerArea A ≤ (s:ℝ)*upperRadius^2 := by
  have pol:=actual_polygons A h17 h9 hd hne hz hu E
  obtain ⟨p,s,rest,hr',hc⟩ : ∃ p s : ℚ, ∃ rest,r.charges.filterMap cap=p::s::rest ∧
      36*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-e.debt/10000≤p ∧ 11*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-e.debt/10000≤s := by
    cases h : r.charges.filterMap cap with
    | nil => simp [areaFits,h] at har
    | cons p tail =>
      cases tail with
      | nil => simp [areaFits,h] at har
      | cons s rest =>
        refine ⟨p,s,rest,rfl,?_⟩
        have fact : 36*(129903810568 / 10^11 : ℚ) ≤ p + e.debt/10000 ∧
            11*(129903810568 / 10^11 : ℚ) ≤ s + e.debt/10000 := by
          simpa [areaFits,h] using har
        change 36*(129903810568 / 10^11 : ℚ)-e.debt/10000 ≤ p ∧
          11*(129903810568 / 10^11 : ℚ)-e.debt/10000 ≤ s
        exact ⟨by linarith only [fact.1], by linarith only [fact.2]⟩
  refine ⟨p,s,rest,hr',?_⟩
  have H := B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap
  change Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) at H
  have fee : (e.debt:ℝ)≤11960 := by exact_mod_cast amount e shape hf
  have hcost (m p : ℚ) (hm : 11≤m) (q : m*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-e.debt/10000≤p)
      (v : ℝ) (hv : v+B16.LowDegree.DeepPayment.deficit d σ z≤(m:ℝ)*(Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2)) :
      v≤(p:ℝ)*upperRadius^2 := by
    have pm : (11:ℝ)≤m := by exact_mod_cast hm
    have hq : (m:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(e.debt:ℝ)/10000≤p := by
      have h := (Rat.cast_le (K := ℝ)).2 q
      push_cast at h
      exact h
    have low : (1:ℝ)≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) := by norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap]
    have pos := mul_le_mul_of_nonneg_left low (show 0≤(m:ℝ) by linarith)
    have ck : 0≤(m:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(e.debt:ℝ)/10000 := by linarith only [pos,pm,fee]
    have hs := sq_le_sq' (by linarith only [A.diagram.normalized.covering.1,hu]) hu.le
    have v1 : v≤((m:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-(e.debt:ℝ)/10000)*σ^2 := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by linarith only [pm])) (sq_nonneg σ)
      linarith only [hv,h,hpaid]
    exact v1.trans ((mul_le_mul_of_nonneg_left hs ck).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg upperRadius)))
  exact ⟨hcost 36 p (by norm_num) hc.1 _ (by simpa using pol.1),
    hcost 11 s (by norm_num) hc.2 _ (by simpa using pol.2)⟩

/-- The selected row's first two actual area caps hold on the clipped outer
polygon and the original shell polygon at the common comparison scale. -/
theorem paid_areas {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9)
    (hd : deepSites d={x,y}) (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (E : OwnerFace d) (b : Bank) (hb : b∈banks)
    (hread : ∀ i : Fin 9,retainedAdvance (b.word.getD i.val 0)=A.advance (Fin.cast h9.symm i)) :
    ∃ (P : Ports A h9 x y) (e : Entry), ∃ block∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks, ∃ r∈block.2.rows,
      Fits e (shapeOf (colour A (h9:=h9) x y) P.first P.second) ∧ r.key=originalKey b.word e ∧
      (∀ z : DiskCovering.N28.Lower.Energy.Area.Network.Site → Point,¬ (∀ q∈r.charges,q.Physical z)) ∧
      ∃ p s : ℚ, ∃ rest,r.charges.filterMap cap=p::s::rest ∧
        clippedPolygon C E ≤ (p:ℝ)*upperRadius^2 ∧ outerArea A ≤ (s:ℝ)*upperRadius^2 := by
  obtain ⟨P,e,B,hB,r,hr,hf,hkey,har,hex,z,hz,hpaid⟩:=actual_paid_price A h17 h9 hd hne hu hn hp b hb hread
  exact ⟨P,e,B,hB,r,hr,hf,hkey,hex,price_caps A h17 h9 hd hne (hd.symm ▸ hz) hu E _ e r hf har hpaid⟩

end
end DiskCovering.N28.Lower.B17.TwoDeep
