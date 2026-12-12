module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.LeafCount

@[expose] public section

namespace DiskCovering.N28.Lower.B15.LeafWord
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Classification.AnnularReading DiskCovering.N28.Lower.B15.BoundaryBand
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Minimality.TwoSideCapacity
open DiskCovering.N28.Lower.B15.CapContour DiskCovering.N28.Lower.B15.CapSeparation
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- A directed original owner edge in a chordless diagram advances in the
positive order of the unit boundary. -/
private theorem successor (h15 : C.count=15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15)
    (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} {u v : Fin C.count}
    (uv : (C.owner u,C.owner v)∈sides f) : v=C.next u := by
  let e := finCongr h15.symm
  let a := e.symm u
  let b := e.symm v
  have ua : e a=u := e.apply_symm_apply _
  have vb : e b=v := e.apply_symm_apply _
  have next (s : Fin 15) : e (s+1)=C.next (e s) := by
    apply Fin.ext; change (s.val+1)%15=(s.val+1)%C.count; rw [h15]
  obtain ⟨_,_,uf,vf,ne,_,_,_⟩ := directed_edge_owners hn _ uv
  have ab : a≠b := fun h => ne (congrArg C.owner (ua.symm.trans ((congrArg e h).trans vb)))
  rcases DiskCovering.N28.Lower.B15.OwnerChords.chord_step h15 free f ab (ua.symm ▸ uf) (vb.symm ▸ vf) with forward|backward
  · rw [←ua,←vb,forward,next]
  · have rev : u=C.next v := by rw [←ua,←vb,backward,next]
    have opposite := boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) v f vf (rev ▸ uf)
    exact ((Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse hn f uv) (rev.symm ▸ opposite)).elim

structure Word (h15 : C.count=15) where
  width : Fin A.rim.size→Nat
  upper : ∀ i,width i≤3
  step : ∀ i,A.supportOwner i=C.next^[width i] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))
  triple : ∀ i,width i=3 → ∃ a,DiskCovering.N28.Lower.B15.FanRuns.Run A h15 a (A.rim.vertex i)

private theorem own_fan (h15 : C.count=15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15)
    (hn : NormalizedCover d upperRadius) (i : Fin A.rim.size)
    (all : ∀ j : Fin (A.advance i+1),(A.star i).vertex (A.slot i j)∈unitBoundaryCells d) :
    A.advance i≤3 ∧
    A.supportOwner i=C.next^[A.advance i] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) ∧
    (A.advance i=3 → ∃ a,DiskCovering.N28.Lower.B15.FanRuns.Run A h15 a (A.rim.vertex i)) := by
  let P := A.star i
  let V := A.rim.vertex i
  have len : 3≤P.length := A.star_three i
  choose owner matchOwner using fun j => (C.owner_range _).mp (all j)
  have idx : Function.Injective (A.slot i) := by
    intro a b h; apply Fin.ext
    have e := congrArg Fin.val h
    change a.val+1=b.val+1 at e
    omega
  have inj : Function.Injective owner := fun u v eq =>
    idx (P.vertex.injective ((matchOwner u).symm.trans ((congrArg C.owner eq).trans (matchOwner v))))
  have sites : Finset.univ.image owner⊆DiskCovering.N28.Lower.B15.OwnerClusters.owners C V := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    let t : Fin (P.length-1) := ⟨j.val,by have b := j.isLt; change j.val<P.length-3+1 at b; omega⟩
    let f := P.face t
    have memV : V∈f.val := by rw [P.face_vertices]; simp [V]
    have memO : C.owner (owner j)∈f.val := by
      rw [matchOwner,P.face_vertices]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_singleton.mpr
      exact congrArg P.vertex (Fin.ext rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [matchOwner]; exact (P.vertex_ne _).symm,
      f.witness,f.witness_mem hn.no_three_collinear _ memV,f.witness_mem hn.no_three_collinear _ memO⟩
  have bound := (Finset.card_le_card sites).trans (DiskCovering.N28.Lower.B15.OwnerClusters.at_most_four hn h15 V)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  have fs (j : Fin (A.advance i)) : (A.middleFace i j).val=
      {V,C.owner (owner j.castSucc),C.owner (owner j.succ)} := by
    rw [matchOwner,matchOwner]; exact P.face_vertices _
  have next (j : Fin (A.advance i)) : owner j.succ=C.next (owner j.castSucc) := by
    apply successor h15 free hn (f:=A.middleFace i j)
    let t : Fin (P.length-1) := ⟨j.val+1,by have b := j.isLt; change j.val<P.length-3 at b; omega⟩
    have b : C.owner (owner j.succ)∈(positiveTriangle (A.middleFace i j)).vertices := by
      rw [positiveTriangle_vertices,fs]; simp
    have ne : C.owner (owner j.succ)≠C.owner (owner j.castSucc) := C.owner_injective.ne (inj.ne (by
      intro h; have := congrArg Fin.val h; simp at this))
    apply (Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid hn _)
      (show (V,C.owner (owner j.castSucc))∈sides (A.middleFace i j) by rw [matchOwner]; exact P.face_direction t)
      b (by rw [matchOwner]; exact P.vertex_ne _) ne).1
  have ends := support_labels A i
  have ppos : 0 < P.length := by omega
  have last : A.slot i (Fin.last (A.advance i))=⟨P.length-2,Nat.sub_lt ppos (by decide)⟩ := by
    apply Fin.ext; change P.length-3+1=P.length-2; omega
  have firstO : owner 0=A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) :=
    C.owner_injective ((matchOwner 0).trans (ends.1.trans (A.supportOwner_eq _).symm))
  have lastO : owner (Fin.last (A.advance i))=A.supportOwner i := by
    apply C.owner_injective
    rw [matchOwner,last,ends.2,A.supportOwner_eq]
  have each (j : Fin (A.advance i+1)) : owner j=C.next^[j.val] (owner 0) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [next j,ih]; exact (Function.iterate_succ_apply' _ _ _).symm
  refine ⟨by omega,by rw [←lastO,←firstO]; exact each (Fin.last (A.advance i)),?_⟩
  intro eq
  let a := finCongr h15 (owner 0)
  let e := DiskCovering.N28.Lower.B15.FanRuns.shift h15 a
  have map (j : Fin 3) : e.map (Fin.ofNat 15 j.val)=owner (⟨j.val,by omega⟩ : Fin (A.advance i+1)) := by
    rw [each]
    have it := Classification.AnnularReading.adds e 0 j.val
    have e0 : e.map (Fin.ofNat 15 0)=owner 0 := by simp [e,a,DiskCovering.N28.Lower.B15.FanRuns.shift]
    rw [e0,Nat.zero_add] at it
    simpa only [show C.next=⇑(finRotate C.count) from funext (boundary_next_eq_finRotate C),Classification.AnnularReading.move,Bool.false_eq_true,ite_false] using it.symm
  refine ⟨a,?_⟩
  intro j
  let t : Fin (A.advance i) := ⟨j.val,by omega⟩
  change tip A (e.map (Fin.ofNat 15 j.val))=V
  rw [map j]
  apply exact_tip A (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1))
    (f:=A.middleFace i t)
  change (A.middleFace i t).val = {C.owner (owner t.castSucc),C.owner (C.next (owner t.castSucc)),V}
  rw [←next t,fs]
  ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

private theorem at_site (h15 : C.count=15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15)
    (hn : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    ∃ w : Nat,w≤3 ∧ A.supportOwner i=C.next^[w] (A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) ∧
      (w=3 → ∃ a,DiskCovering.N28.Lower.B15.FanRuns.Run A h15 a (A.rim.vertex i)) := by
  by_cases all : ∀ j : Fin (A.advance i+1),(A.star i).vertex (A.slot i j)∈unitBoundaryCells d
  · exact ⟨A.advance i,own_fan A h15 free hn i all⟩
  push Not at all
  obtain ⟨j,hj⟩ := all
  let P := A.star i
  have len : 3≤P.length := A.star_three i
  let l : Fin P.length := ⟨1,by omega⟩
  let u : Fin P.length := ⟨P.length-2,by omega⟩
  obtain ⟨ls,us⟩ := support_labels A i
  have lo : P.vertex l∈unitBoundaryCells d := ls.symm ▸ A.rim.support_outer _
  have uo : P.vertex u∈unitBoundaryCells d := us.symm ▸ A.rim.support_outer _
  have ne₁ : (A.slot i j)≠l := fun h => hj (h.symm ▸ lo)
  have ne₂ : (A.slot i j)≠u := fun h => hj (h.symm ▸ uo)
  have low : l.val<(A.slot i j).val := by
    have ne : j.val+1≠1 := fun h => ne₁ (Fin.ext h)
    change 1<j.val+1; omega
  have hi : (A.slot i j).val<u.val := by
    have ne : j.val+1≠P.length-2 := fun h => ne₂ (Fin.ext h)
    have b := j.isLt
    change j.val<P.length-3+1 at b
    change j.val+1<P.length-2; omega
  obtain ⟨L,start,stop⟩ := ordered_patch A i hn h15 l (A.slot i j) u low hi (by change P.length-2+1<P.length; omega) lo uo hj
  let E := DiskCovering.N28.Lower.B15.FanRuns.shift h15 L.a
  have left : A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)=E.map 0 :=
    C.owner_injective ((A.supportOwner_eq _).trans (ls.symm.trans start))
  have right : A.supportOwner i=E.map (endIndex (width L.r)) :=
    C.owner_injective ((A.supportOwner_eq _).trans (us.symm.trans stop))
  have b := (show ∀ r : DiskCovering.N28.Lower.B15.CapPrices.Row,r.val<2 → DiskCovering.N28.Lower.B15.CapPrices.m r≤2 by decide) L.r L.restricted
  refine ⟨DiskCovering.N28.Lower.B15.CapPrices.m L.r,by omega,?_,by omega⟩
  rw [left,right,show C.next=⇑(finRotate C.count) from funext (boundary_next_eq_finRotate C)]
  have idx : endIndex (width L.r)=Fin.ofNat 15 (DiskCovering.N28.Lower.B15.CapPrices.m L.r) := by
    have all : ∀ r : DiskCovering.N28.Lower.B15.CapPrices.Row,endIndex (width r)=Fin.ofNat 15 (DiskCovering.N28.Lower.B15.CapPrices.m r) := by decide
    exact all _
  rw [idx]
  simpa [Classification.AnnularReading.move] using (Classification.AnnularReading.adds E 0 (DiskCovering.N28.Lower.B15.CapPrices.m L.r)).symm

/-- All physical original shell edges advance between their original supporting
owners by at most three steps, including a shell fan with a nonowner inside it. -/
theorem exists_word (h15 : C.count=15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hn : NormalizedCover d upperRadius) :
    Nonempty (Word A h15) := by
  choose w upper step triple using at_site A h15 free hn
  exact ⟨⟨w,upper,step,triple⟩⟩

theorem Word.triplets {h15 : C.count=15} (W : Word A h15) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15)
    (hn : NormalizedCover d upperRadius) : (Finset.univ.filter (fun i => W.width i=3)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,ha⟩ := W.triple i (Finset.mem_filter.mp hi).2
  obtain ⟨b,hb⟩ := W.triple j (Finset.mem_filter.mp hj).2
  exact A.rim.vertex.injective (DiskCovering.N28.Lower.B15.FanRuns.unique_receiver A h15 (DiskCovering.N28.Lower.B15.OwnerChords.no_outer_triangle h15 free) hn ha hb)

end
end DiskCovering.N28.Lower.B15.LeafWord
