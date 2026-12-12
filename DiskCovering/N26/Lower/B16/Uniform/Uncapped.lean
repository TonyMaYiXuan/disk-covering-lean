module

public import DiskCovering.N26.Lower.B16.Uniform.Common
public import DiskCovering.N26.Lower.Minimality.RimCoordinates
meta import DiskCovering.N26.Lower.B16.Uniform.Common
meta import DiskCovering.N26.Lower.Minimality.RimCoordinates

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
variable (A : Frame D.center D.rho D.boundary)

def cyclicPin (j : Nat) : Anchor := ⟨j%16,by omega⟩

def arcOf (hb : D.B=16) (b : Fin D.B) : Anchor ≃ Fin D.B :=
  (finCongr hb.symm).trans (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b))

theorem arc_next (hb : D.B=16) (b : Fin D.B) (i : Anchor) :
    arcOf D hb b (finRotate 16 i)=D.boundary.next (arcOf D hb b i) := by
  change rotateAt b (finCongr hb.symm (finRotate 16 i))=D.boundary.next (rotateAt b (finCongr hb.symm i))
  rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)]

theorem arc_iter (hb : D.B=16) (b : Fin D.B) (i : Nat) :
    arcOf D hb b (cyclicPin i)=D.boundary.next^[i] b := by
  rw [show D.boundary.next=finRotate D.B by funext j; exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) j]
  apply Fin.ext
  change ((finRotate D.B)^[i%16] b).val=_
  rw [finRotate_iterate_val,finRotate_iterate_val]
  rw [show i%16=i%D.B from congrArg (i % ·) hb.symm,Nat.add_mod_mod]

section
variable {D}

private def start (s8 : A.rim.size=8) : Fin A.rim.size := Fin.cast s8.symm 0

private theorem sector_at (s8 : A.rim.size=8) (i : Nat) :
    sector A (start A s8) i=Fin.cast s8.symm (⟨i%8,by omega⟩ : Fin 8) := by
  apply Fin.ext
  rw [sector,finRotate_iterate_val]
  change (0+i)%A.rim.size=i%8
  rw [zero_add,s8]

end

private def actualSite (s8 : A.rim.size=8) (hb : D.B=16) (b : Fin D.B) (v : Center) : Fin D.m :=
  if v.val<16 then D.boundary.owner (arcOf D hb b (outer v))
  else A.rim.vertex (Fin.cast s8.symm ⟨(v.val-16)%8,by omega⟩)

private theorem lab_outer (s8 : A.rim.size=8) (hb : D.B=16) (b : Fin D.B) (i : Nat) :
    actualSite D A s8 hb b (modCenter (i%16))=D.boundary.owner (D.boundary.next^[i] b) := by
  have h : i%16<16 := Nat.mod_lt _ (by decide)
  rw [←arc_iter D hb]
  simp [actualSite,outer,modCenter,cyclicPin,h,Nat.mod_eq_of_lt (show i%16<26 by omega)]

private theorem lab_shell (s8 : A.rim.size=8) (hb : D.B=16) (b : Fin D.B) (i : Nat) (hi : i<8) :
    actualSite D A s8 hb b (modCenter (16+i))=A.rim.vertex (sector A (start A s8) i) := by
  rw [sector_at A s8]
  simp [actualSite,modCenter,Nat.mod_eq_of_lt (show 16+i<26 by omega)]

private def sectorFaces (i : Fin 8) : List (Finset Center) :=
  let a := 2*i.val
  let s := 16+i.val
  [Classification.Uniform.triple (a%16) (16+(i.val+7)%8) s,
   Classification.Uniform.triple (a%16) ((a+1)%16) s,
   Classification.Uniform.triple ((a+1)%16) ((a+2)%16) s]

private theorem ordinary_list : mixed 0=(List.finRange 8).flatMap sectorFaces := by native_decide

/-- The ordinary uniform sector decomposition is forced by the positive links of
the original shell vertices. Its support is recovered from the accumulated
owner advances; all sixteen advancing triangles are the actual exterior faces. -/
theorem uncapped_annulus (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (s8 : A.rim.size=8) (uniform : ∀ i,A.advance i=2) (ho : IsEmpty (OwnerFace D.center)) :
    Nonempty (Annulus A s8) := by
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  let b := start A s8
  let first := A.ownerAt full b 0
  let site := actualSite D A s8 hb first
  let own := fun i : Nat => D.boundary.owner (D.boundary.next^[i] first)
  let shell := fun i : Nat => A.rim.vertex (sector A b i)
  have pref (i : Nat) : prefixN A b i=2*i := by simp [prefixN,uniform,Nat.mul_comm]
  refine ⟨⟨arcOf D hb first, arc_next D hb first,0,?_⟩⟩
  intro f hf
  change ∃ t : D.Face,∀v∈f,site v∈t.val
  simp only [Fin.val_zero,ordinary_list] at hf
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
  let n := i.val
  let k := sector A b n
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim k
  have hn : n<8 := i.isLt
  have pp : p=sector A b ((n+7)%8) := by
    apply (finRotate A.rim.size).injective
    change finRotate A.rim.size ((finRotate A.rim.size).symm k)=_
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [k,sector,finRotate_iterate_val,finRotate_val]
    change (0+n)%A.rim.size=(((0+(n+7)%8)%A.rim.size)+1)%A.rim.size
    rw [s8]
    omega
  have common : (A.rim.outsideFace p).val={own (2*n),shell n,shell ((n+7)%8)} := by
    have h := (join_triangle A p).1
    have left : A.supportOwner p=D.boundary.next^[2*n] first := by
      rw [←A.ownerAt_first full k]
      simpa only [k,pref,first] using cumulative_first A full ho b n
    change (A.rim.outsideFace p).val={D.boundary.owner (A.supportOwner p),A.rim.vertex (finRotate _ p),A.rim.vertex p} at h
    have last : A.rim.vertex p = shell ((n+7)%8) := congrArg (fun i => A.rim.vertex i) pp
    rw [left,show finRotate A.rim.size p=k from (finRotate _).apply_symm_apply k,last] at h
    exact h
  have middle (j : Fin (A.advance k)) :
      (A.middleFace k j).val={own (2*n+j.val),own (2*n+j.val+1),shell n} := by
    have h := (middle_triangle A full ho k j).1
    rw [cumulative_owner A full ho b n j.castSucc,cumulative_owner A full ho b n j.succ,pref] at h
    simpa only [own,shell,k,first,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc] using h
  have ownAt (i : Nat) : site (modCenter (i%16))=own i := lab_outer D A s8 hb first i
  have shellAt (i : Nat) (hi : i<8) : site (modCenter (16+i))=shell i := lab_shell D A s8 hb first i hi
  change f∈[Classification.Uniform.triple ((2*n)%16) (16+(n+7)%8) (16+n),
    Classification.Uniform.triple ((2*n)%16) ((2*n+1)%16) (16+n),
    Classification.Uniform.triple ((2*n+1)%16) ((2*n+2)%16) (16+n)] at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨A.rim.outsideFace p,?_⟩
    intro v hv
    simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [common,ownAt,shellAt,hn,Nat.mod_lt _ (by decide : 0<8)]
  · let j : Fin (A.advance k) := ⟨0,by rw [uniform]; decide⟩
    refine ⟨A.middleFace k j,?_⟩
    intro v hv
    simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [middle j,j,ownAt,shellAt,hn]
  · let j : Fin (A.advance k) := ⟨1,by rw [uniform]; decide⟩
    refine ⟨A.middleFace k j,?_⟩
    intro v hv
    simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [middle j,j,ownAt,shellAt,hn,Nat.add_assoc]

theorem uncapped_uniform_forces (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (s8 : A.rim.size=8) (uniform : ∀ i,A.advance i=2) (ho : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) : Nonempty (CandidateMap D) := by
  obtain ⟨B⟩ := uncapped_annulus D A hm hb ten s8 uniform ho
  exact of_annulus B hm hb ten cap

theorem uniform_advance_forces (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (s8 : A.rim.size=8) (uniform : ∀ i,A.advance i=2) (cap : R≤workingUpper) : Nonempty (CandidateMap D) := by
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  have count := A.advance_sum full
  simp only [uniform,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,s8] at count
  have boundaryCount : D.boundary.count=16 := hb
  have noFaces : Fintype.card (OwnerFace D.center)=0 := by omega
  have ho : IsEmpty (OwnerFace D.center) := Fintype.card_eq_zero_iff.mp noFaces
  exact uncapped_uniform_forces D A hm hb ten s8 uniform ho cap

/-- Each switch of the genuine shell support advances by two original owners.
This is the macro-word condition even when a middle owner lies in an ear,
so no assumption on the number or orientation of ears is used. -/
theorem support_arc (hb : D.B=16) (s8 : A.rim.size=8) (two : ∀ i, A.supportOwner i = D.boundary.next^[2]
      (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))) :
    ∃ arc : Anchor ≃ Fin D.B, (∀ i, arc (finRotate 16 i)=D.boundary.next (arc i)) ∧
      ∀ i : Fin 8,A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s8.symm i))=
        arc ⟨2*i.val,by omega⟩ := by
  let b := start A s8
  let prev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim
  let first := A.supportOwner (prev b)
  have coords (j : Nat) : A.supportOwner (prev (sector A b j))=D.boundary.next^[2*j] first := by
    induction j with
    | zero => simp [sector,first]
    | succ j ih =>
      have succ : sector A b (j+1)=finRotate A.rim.size (sector A b j) := Function.iterate_succ_apply' _ _ _
      rw [succ,show prev (finRotate A.rim.size (sector A b j))=sector A b j from
        (finRotate _).symm_apply_apply _,two,ih,show 2*(j+1)=2+2*j by omega,Function.iterate_add_apply]
  refine ⟨arcOf D hb first,arc_next D hb first,?_⟩
  intro i
  have e := coords i.val
  have si : sector A b i.val=Fin.cast s8.symm i := by
    simpa [b,Nat.mod_eq_of_lt i.isLt] using sector_at A s8 i.val
  rw [si] at e
  rw [e,←arc_iter D hb]
  apply congrArg (arcOf D hb first)
  apply Fin.ext
  exact Nat.mod_eq_of_lt (show 2*i.val<16 by omega)
theorem uniform_support_cores (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10)
    (s8 : A.rim.size=8) (two : ∀ i, A.supportOwner i = D.boundary.next^[2]
      (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))) (cap : R≤workingUpper) :
    ∃ (l : Label → Fin D.m) (g : Action), Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      (∀ i : Fin 8, l (innerIndex i)=A.rim.vertex (Fin.cast s8.symm i)) ∧
      g.reverse=false ∧ encoded g (realFaces (A:=A) l)∈unresolvedCore := by
  obtain ⟨arc,fn,supp⟩ := support_arc D A hb s8 two
  exact actual_common A hm hb ten s8 arc fn supp cap

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census
