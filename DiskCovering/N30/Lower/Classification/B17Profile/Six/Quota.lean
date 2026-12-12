module

public import DiskCovering.N30.Lower.Classification.B17Profile.Six.Transitions

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (layer shellTriangles)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}

theorem quota {t : M.diagram.Face} (H : Colored M P t) (deep : t.val=deepSites M.diagram.center)
    (hall : originalBlock M.root=interiorSites M.diagram.center) (free : shellTriangles M.diagram=∅)
    (fc : (layer M.diagram (interiorSites M.diagram.center) 3).card=13) (size : P.size=9)
    (six : ∀u∈t.val,(neighbors M.diagram.center u).card=6) (v : Fin M.diagram.m) (hv : v∈t.val) :
    (Finset.univ.filter fun i=>H.apex i=v).card≤3 := by
  let D:=M.diagram
  let F:=layer D (interiorSites D.center) 3
  let I:=Finset.univ.image P.insideFace
  let T:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center v
  obtain ⟨b,c,bc,other⟩:=Finset.card_eq_two.mp (show (t.val.erase v).card=2 by rw [Finset.card_erase_of_mem hv,t.card])
  have bv : b∈t.val.erase v:=by rw [other]; simp
  have cv : c∈t.val.erase v:=by rw [other]; simp
  obtain ⟨bv',bt⟩:=Finset.mem_erase.mp bv
  obtain ⟨cv',ct⟩:=Finset.mem_erase.mp cv
  have labels:=face_vertices_of_three D.normalizedCover t bv'.symm cv'.symm bc hv bt ct
  have dx : v∈deepSites D.center:=deep ▸ hv
  obtain ⟨K⟩:=Marked.SeventeenProfile.patch D bv'.symm cv'.symm bc (deep.symm.trans labels) t labels
  obtain ⟨outside,tl,tm,_,lm,_,_⟩:=Marked.SeventeenProfile.outside_rim M P bv'.symm cv'.symm bc (deep.symm.trans labels) K hall free fc size
  have subset : ({K.t,K.l,K.m}:Finset D.Face)⊆T\I:=by
    intro g hg
    have diff : g∈F\I:=by
      rw [outside]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg ⊢
      tauto
    refine Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr ?_,(Finset.mem_sdiff.mp diff).2⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · rw [K.central]; simp
    · exact K.left.1
    · exact K.middle.1
  have count:=Finset.card_le_card subset
  simp only [Finset.card_insert_of_notMem (by simp [tl,tm] : K.t∉({K.l,K.m}:Finset _)),Finset.card_pair lm] at count
  have cardT : T.card=6:=(star_card D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)).trans (six v hv)
  have split:=Finset.card_inter_add_card_sdiff T I
  let A:=Finset.univ.filter (fun i=>H.apex i=v)
  have caps : A.image P.insideFace⊆T∩I:=by
    intro g hg; obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hg
    have a:=(Finset.mem_filter.mp hi).2
    refine Finset.mem_inter.mpr ⟨(mem_star _ _).mpr ?_,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    rw [H.labels,a]; simp
  have h:=Finset.card_le_card caps
  rw [Finset.card_image_of_injective _ (Path.SeventeenProfile.inside_injective M P hall free)] at h
  change A.card≤3; omega

theorem change_exists {t : M.diagram.Face} (H : Colored M P t) (size : P.size=9)
    (cap : ∀ v∈t.val,(Finset.univ.filter fun i=>H.apex i=v).card≤3) :
    ∃ b : Fin P.size,H.apex b≠H.apex ((finRotate P.size).symm b) := by
  classical
  by_contra! same
  let base : Fin P.size:=⟨0,by omega⟩
  let next:=finRotate P.size
  have step (j : Fin P.size) : H.apex (next j)=H.apex j:=by
    have h:=same (next j)
    dsimp only [next] at h
    simpa only [Equiv.symm_apply_apply] using h
  let := base.neZero
  have iter (k : ℕ) : H.apex ((next^[k]) base)=H.apex base:=by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',step]; exact ih
  have const (i : Fin P.size) : H.apex i=H.apex base:=by
    have eq : next^[(i-base).val] base=i:=by
      change (finRotate P.size)^[(i-base).val] base=i
      rw [←finCycle_eq_finRotate_iterate]; change base+(i-base)=i; abel
    exact eq ▸ iter (i-base).val
  have h:=cap _ (H.deep base)
  have all : (Finset.univ.filter (fun i=>H.apex i=H.apex base))=Finset.univ:=by ext i; simp [const i]
  rw [all,Finset.card_univ,Fintype.card_fin,size] at h
  omega

end
end DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile
