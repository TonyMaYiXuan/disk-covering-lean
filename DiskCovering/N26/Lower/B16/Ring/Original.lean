module

public import DiskCovering.N26.Lower.B16.Ring.Catalog
public import DiskCovering.N26.Lower.B16.Uniform.CoreLabels
public import DiskCovering.N26.Lower.Minimality.RimCoordinates

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral
open DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

def firstOwner (cut : Fin A.rim.size) : Fin D.B :=
  A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim cut)

def positions (hb : D.B=16) (cut : Fin A.rim.size) : List Anchor :=
  List.ofFn fun j : Fin A.rim.size =>
    (arcOf D hb (firstOwner (D:=D) A cut)).symm
      (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A cut j.val)))

def cutIndex (cut : Fin A.rim.size) (s8 : A.rim.size=8) : Fin 8 ≃ Fin A.rim.size :=
  (finCongr s8.symm).trans (Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut))

def label (hb : D.B=16) (cut : Fin A.rim.size) (v : Center) : Fin D.m :=
  if v.val<16 then D.boundary.owner (arcOf D hb (firstOwner (D:=D) A cut) (outer v))
  else if v.val<16+A.rim.size then A.rim.vertex (sector A cut (v.val-16))
  else if h : A.rim.size=8 ∧ (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root).card=10 then
    (labelsForRim A (cutIndex (D:=D) A cut h.1) h.2).choose
      ⟨v.val-16,by have := v.isLt; omega⟩
  else A.root.val

theorem lab_outer (hb : D.B=16) (cut : Fin A.rim.size) (i : Anchor) :
    label D A hb cut (modCenter i.val)=D.boundary.owner (arcOf D hb (firstOwner (D:=D) A cut) i) := by
  have h : i.val<26 := by omega
  simp [label,outer,modCenter,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt i.isLt,i.isLt]

theorem lab_shell (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (i : Nat) (hi : i<A.rim.size) :
    label D A hb cut (modCenter (16+i))=A.rim.vertex (sector A cut i) := by
  simp [label,modCenter,Nat.mod_eq_of_lt (show 16+i<26 by omega),show 16+i<16+A.rim.size by omega]

theorem previous_sector (b : Fin A.rim.size) (i : Nat) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A b i)=sector A b ((i+A.rim.size-1)%A.rim.size) := by
  let k := A.rim.size
  have hk : 0<k := by dsimp [k]; have := A.seven; omega
  apply (finRotate A.rim.size).injective
  change finRotate A.rim.size ((finRotate A.rim.size).symm (sector A b i))=_
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [sector,finRotate_iterate_val,finRotate_val]
  change (b.val+i)%k=(((b.val+((i+k-1)%k))%k)+1)%k
  rw [Nat.mod_add_mod,add_right_comm b.val _ 1,Nat.add_mod_mod,Nat.add_assoc,
    Nat.add_comm 1 (i+k-1),show i+k-1+1=i+k by omega,←Nat.add_assoc,Nat.add_mod_right]

/-- Every paid OII face is the exterior triangle on the specified true rim edge.
The proof allows coincident support owners, owner ears and nontrivial attached
central blocks. No other faces are consumed and all pins remain original. -/
theorem labelled_ring (hb : D.B=16) (small : A.rim.size≤10) (cut : Fin A.rim.size) :
    ∃ T : RealizationOf D (ringFaces (positions D A hb cut)), T.label=label D A hb cut := by
  let first := firstOwner (D:=D) A cut
  let p := positions D A hb cut
  have len : p.length=A.rim.size := by simp [p,positions]
  refine ⟨⟨arcOf D hb first,arc_next D hb first,label D A hb cut,lab_outer D A hb cut,?_⟩,rfl⟩
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have hit : i<p.length := List.mem_range.mp hi
  have h : i<A.rim.size := len ▸ hit
  let s := sector A cut i
  let prev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim s
  let j := (i+A.rim.size-1)%A.rim.size
  have hj : j<A.rim.size := Nat.mod_lt _ (by have := A.seven; omega)
  have psite : prev=sector A cut j := previous_sector (D:=D) A cut i
  have next : finRotate A.rim.size prev=s := (finRotate A.rim.size).apply_symm_apply s
  have entry : p.getD i 0=(arcOf D hb first).symm (A.supportOwner prev) := by
    rw [List.getD_eq_getElem _ _ hit]
    exact List.getElem_ofFn hit
  have pos : arcOf D hb first (p.getD i 0)=A.supportOwner prev := by
    rw [entry,Equiv.apply_symm_apply]
  have bridge := (join_triangle A prev).1
  rw [next] at bridge
  refine ⟨A.rim.outsideFace prev,?_⟩
  intro v hv
  change v∈Classification.Uniform.triple (p.getD i 0).val (16+(i+p.length-1)%p.length) (16+i) at hv
  rw [len] at hv
  simp only [Classification.Uniform.triple,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · rw [lab_outer,show arcOf D hb (firstOwner (D:=D) A cut) (p.getD i 0)=A.supportOwner prev from pos,bridge]
    simp
  · rw [lab_shell D A hb cut small j hj,←psite,bridge]
    simp
  · rw [lab_shell D A hb cut small i h,bridge]
    simp [s]

theorem ring_realized (hb : D.B=16) (small : A.rim.size≤10) (cut : Fin A.rim.size) :
    Nonempty (RealizationOf D (ringFaces (positions D A hb cut))) :=
  ⟨(labelled_ring D A hb small cut).choose⟩

theorem actual_word_excluded (hb : D.B=16) (small : A.rim.size≤10) (cut : Fin A.rim.size)
    (cap : R≤workingUpper) : positions D A hb cut∉rejected := by
  obtain ⟨T⟩ := ring_realized D A hb small cut
  exact fun h => excludes_list h T cap

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
