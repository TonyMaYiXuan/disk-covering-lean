module

public import DiskCovering.N26.Lower.Minimality.RimSource
meta import DiskCovering.N26.Lower.Minimality.RimSource

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FullRim
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N26.Lower.Residual Residual.FanTopology Residual.WindowWords DiskCovering.N26.Lower.Minimality.RimSelection
open scoped Classical
noncomputable section

theorem map_sides {α β : Type*} (rev : Bool) (g : α → β) (f : ℕ → α) (t : Face) :
    (sides rev f t).map (fun p => (g p.1,g p.2)) = sides rev (g ∘ f) t := by cases rev <;> rfl

/-- The finite certificate's prepared placement is transported to every
physical face and owner. The canonical integer test supplies exactly the
orientation and duplicate checks, and does not inspect coordinates. -/
def fromPlacement {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (full : originalBlock A.root=interiorSites D.center)
    (ho : IsEmpty (OwnerFace D.center)) (hb : D.B=14) (job : Job) (p : Placement)
    (accept : ready (word A) job p=true) : Chart D job.faces := by
  let w := word A
  let inn := p.inner w job.key
  let address := p.rename w job.key
  let role := p.role w job.key
  let site := sourceSite A full hb inn
  let can := sourceArc A full hb
  let arc := (placedEquiv (p.offset w) p.reverse).trans can
  obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp accept
  have hnd : (job.faces.map role).Nodup := of_decide_eq_true hn
  have row (j : Fin job.faces.length) :
      valid w inn (role job.faces[j]) ∧
      (sides p.reverse address job.faces[j]).Perm (sides false id (triangle w (role job.faces[j]))) :=
    of_decide_eq_true (List.all_eq_true.mp ha job.faces[j] (List.getElem_mem j.isLt))
  have arc_eval (i : Fin 14) : arc i=can (placedOwner (p.offset w) p.reverse i) := rfl
  let used := fun j : Fin job.faces.length => roleFace A inn (role job.faces[j]) (row j).1
  refine ⟨p.reverse,arc,?_,site ∘ address,?_,used,?_,?_⟩
  · have shift := owner_shift (p.offset w) p.reverse
    cases rev : p.reverse with
    | false =>
      simp only [rev,Bool.false_eq_true,ite_false] at shift ⊢
      intro i
      simp only [arc_eval,rev]
      rw [shift]
      exact ownerArc_next _ _ _ _
    | true =>
      simp only [rev,ite_true] at shift ⊢
      intro i
      simp only [arc_eval,rev]
      rw [← show can (finRotate 14 (placedOwner (p.offset w) true (finRotate 14 i)))=
        D.boundary.next (can (placedOwner (p.offset w) true (finRotate 14 i))) from ownerArc_next _ _ _ _,shift]
  · intro i
    have small := i.isLt
    have hsmall (j : Fin 14) : sourceSite A full hb inn j.val=D.boundary.owner (can j) := by
      simp [sourceSite,can,j.isLt,idx14,Nat.mod_eq_of_lt j.isLt]
    change site (p.rename w job.key i.val)=_
    simp only [RimSelection.Placement.rename,ite_eq_left small]
    dsimp only [site]
    rw [hsmall,arc_eval,show idx14 i.val=i from Fin.ext (Nat.mod_eq_of_lt small)]
  · intro j k eq
    have er := role_injective A full inn _ _ (row j).1 (row k).1 eq
    have sj : j.val < (job.faces.map role).length := by simp
    have sk : k.val < (job.faces.map role).length := by simp
    have e' : (job.faces.map role)[j.val]'sj=(job.faces.map role)[k.val]'sk := by simpa using er
    exact Fin.ext (hnd.getElem_inj_iff.mp e')
  · intro j
    have hh := (row j).2.map (fun q => (site q.1,site q.2))
    rw [map_sides,map_sides] at hh
    exact hh.trans (physical_role A full ho hb inn _ (row j).1)

def firstThree : Faces := List.ofFn (fun j : Fin 3 => ⟨j.val,j.val+1,14⟩)

theorem firstThree_eq : firstThree=B14.Residual.Block000.physicalFaces := by native_decide

/-- The first three ordinary triangles of a possibly longer fan, all selected
at their original shell site, realize the first window of the catalog. -/
def long_chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (full : originalBlock A.root=interiorSites D.center)
    (ho : IsEmpty (OwnerFace D.center)) (hb : D.B=14) (i : Fin A.rim.size) (long : 3≤A.advance i) :
    Chart D B14.Residual.Block000.physicalFaces := by
  rw [←firstThree_eq]
  let arc := ownerArc D.boundary hb (A.ownerAt full i 0)
  let site := fun a : ℕ => if a<14 then D.boundary.owner (arc (idx14 a)) else A.rim.vertex i
  have len : firstThree.length=3 := by simp [firstThree]
  let slot := fun j : Fin firstThree.length => (⟨j.val,by have hj := j.isLt; omega⟩ : Fin (A.advance i))
  let get := fun j : Fin firstThree.length => A.middleFace i (slot j)
  refine ⟨false,arc,ownerArc_next _ _ _,site,?_,get,?_,?_⟩
  · intro j
    simp [site,j.isLt,idx14,Nat.mod_eq_of_lt j.isLt]
  · intro j k eq
    have ej : (⟨i,slot j⟩ : Σ t : Fin A.rim.size, Fin (A.advance t))=⟨i,slot k⟩ := A.middle_injective full eq
    exact Fin.ext (congrArg (fun p : Σ t : Fin A.rim.size, Fin (A.advance t) => p.2.val) ej)
  · intro j
    have h1 : j.val<14 := by have := j.isLt; omega
    have h2 : j.val+1<14 := by omega
    have fr : firstThree[j] = (⟨j.val,j.val+1,14⟩ : Face) := by
      have hi : j.val < (List.ofFn (fun k : Fin 3 => (⟨k.val,k.val+1,14⟩ : Face))).length := by
        simpa only [List.length_ofFn,len] using j.isLt
      exact List.getElem_ofFn hi
    rw [fr]
    have hh := ordinary_address A full ho hb i 0 (slot j)
    apply from_three A
    · simpa [site,h1,h2,idx14,arc,get,slot,prefixN,sector] using hh.1
    · left
      simpa [site,h1,h2,idx14,arc,get,slot,prefixN,sector] using hh.2

/-- Elimination of the full original interior block, including both
orientations of every ring and the true inside face of the exceptional
ten-shell ring. No abstract window-realization hypothesis occurs here. -/
theorem excludes_full {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (full : originalBlock A.root=interiorSites D.center) : False := by
  have ho := no_owner_face D hR hb
  by_cases hl : ∃ i,3≤A.advance i
  · obtain ⟨i,hi⟩ := hl
    exact B14.Residual.Block000.excludes (long_chart D A full ho hb i hi).realization hm hb hR
  · have bound : ∀ a∈word A,a≤2 := by
      intro a ha
      obtain ⟨j,rfl⟩ : ∃ j,A.advance j=a := by simpa only [word,List.mem_ofFn] using ha
      by_contra! big
      exact hl ⟨j,by omega⟩
    have size := rim_size D hR hm hb A full
    have lengths : 9≤(word A).length ∧ (word A).length≤11 := by simpa [word] using size
    obtain ⟨job,_,p,ok⟩ := DiskCovering.N26.Lower.Minimality.RimSelection.choose (word A) lengths ((word_total A full ho).trans hb) bound
    exact job.excludes (fromPlacement D A full ho hb job p ok).realization hm hb hR

end
end DiskCovering.N26.Lower.Minimality.FullRim
