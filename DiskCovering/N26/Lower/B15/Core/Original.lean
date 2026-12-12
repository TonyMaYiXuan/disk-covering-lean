module

public import DiskCovering.N26.Lower.B15.Core.Actual
public import DiskCovering.N26.Lower.Residual.StarFaces

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchEuler
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)

def label (i : Label) := Minimality.CoreCode.site D A hb (15+i.val)
def original := realFaces (A:=A) (label D A hb)

include hb in
theorem original_card (hm : D.m=26) (full : originalBlock A.root=interiorSites D.center) :
    (originalBlock A.root).card=11 := by
  have total := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at total
  rw [full]
  omega

theorem injective_labels (q : (originalBlock A.root).card=11) : Function.Injective (label D A hb) := by
  intro i j e
  have h := Minimality.CoreCode.site_injective D A hb (i:=15+i.val) (j:=15+j.val) (by omega) (by omega) e
  exact Fin.ext (by omega)

theorem all_labels (q : (originalBlock A.root).card=11) :
    Finset.univ.image (label D A hb)=originalBlock A.root := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨lo,hi,back⟩ := Minimality.CoreCode.encoded D A hb hx
    let i : Label := ⟨Minimality.CoreCode.encode D A x-15,by omega⟩
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    change Minimality.CoreCode.site D A hb (15+(Minimality.CoreCode.encode D A x-15))=x
    rwa [show 15+(Minimality.CoreCode.encode D A x-15)=Minimality.CoreCode.encode D A x by omega]
  · rw [Finset.card_image_of_injective _ (injective_labels D A hb q),q]
    decide

def rimLabel (i : Fin A.rim.size) : Label := ⟨i.val%11,by omega⟩

theorem at_rim (small : A.rim.size≤11) (i : Fin A.rim.size) :
    label D A hb (rimLabel D A i)=A.rim.vertex i := by
  have lt : i.val<11 := by omega
  change Minimality.CoreCode.site D A hb (15+i.val%11)=_
  rw [Nat.mod_eq_of_lt lt,Minimality.CoreCode.site_shallow D A hb (by omega),Minimality.PhysicalFans.place_shell]

private theorem at_boundary (q : (originalBlock A.root).card=11) (small : A.rim.size≤11) (e : Edge) :
    boundary A.rim.size e=true ↔ (pair e).image (label D A hb)∈boundaryPairs D.center (originalBlock A.root) := by
  have image (i : Fin A.rim.size) :
      ({rimLabel D A i,rimLabel D A (finRotate A.rim.size i)} : Finset Label).image (label D A hb)=
      {A.rim.vertex i,A.rim.vertex (finRotate A.rim.size i)} := by
    rw [Finset.image_insert,Finset.image_singleton,at_rim D A hb small,at_rim D A hb small]
  rw [boundaryPairs,A.rim.rim_complete,Finset.image_image]
  constructor
  · intro hit
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hit
    have h : pair e={rimLabel D A i,rimLabel D A (finRotate A.rim.size i)} := of_decide_eq_true hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [h,image]; rfl⟩
  · intro hit
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hit
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_finRange i,decide_eq_true ?_⟩
    exact (Finset.image_injective (injective_labels D A hb q)) (eq.symm.trans (image i).symm)

theorem at_deep (q : (originalBlock A.root).card=11) (v : Label) (h : A.rim.size≤v.val) :
    label D A hb v∈deepSites D.center := by
  rw [←Minimality.CoreCode.rest_deep D A]
  have n := Minimality.CoreCode.partition D A
  have lo : ¬15+v.val<15+A.rim.size := by omega
  have upper : 15+v.val-(15+A.rim.size)<(Minimality.CoreCode.rest D A).card := by omega
  unfold label Minimality.CoreCode.site
  rw [ite_eq_right lo,dite_eq_left upper]
  exact ((Minimality.CoreCode.rest D A).equivFin.symm _).property

theorem shape (hm : D.m=26) (full : originalBlock A.root=interiorSites D.center)
    (small : A.rim.size≤11) : Shape A.rim.size (original D A hb) := by
  have q := original_card D A hb hm full
  have il := injective_labels D A hb q
  have hl := all_labels D A hb q
  have card := congrArg Finset.card (allFaces (A:=A) (label D A hb) il hl)
  have mapped : Function.Injective (fun f => (triple f).image (label D A hb)) :=
    (Finset.image_injective il).comp finiteShape.2.2.2.1
  rw [Finset.card_image_of_injective _ mapped] at card
  have count := A.faces
  refine ⟨?_,fun e => incidence_for _ il hl _ e (at_boundary D A hb q small e),
    complete_triangle _ il hl, fun v deep => degree_of_deep _ il hl full v (at_deep D A hb q v deep)⟩
  change (realFaces (A:=A) (label D A hb)).card=20-A.rim.size
  omega

/-- Every facially irreducible full B15 core appears in the same eleven-label
finite search, including both choices of the names of its two deep vertices. -/
theorem source_complete (hm : D.m=26) (full : originalBlock A.root=interiorSites D.center)
    (small : A.rim.size≤11) : original D A hb∈fillings A.rim.size :=
  listed (shape D A hb hm full small)

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
