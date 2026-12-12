module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapRoot
public import DiskCovering.N23.Lower.Certificates.PhysicalSource
meta import DiskCovering.N23.Lower.Residual.R2.SingleCapRoot
meta import DiskCovering.N23.Lower.Certificates.PhysicalSource

@[expose] public section

/-! All fixed one-cap area faces are literal original annulus, cap or
central faces. The root mask is extracted from actual root adjacency,
and every reflected circle anchor uses the original adjacent owners. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Residual.R2.SingleCapModel
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

theorem fan_start_next (i : Fin 6) : P.fanOwner F.outside (F.rimIndex i.succ) 0=
    (finRotate 14)^[F.fan i.castSucc] (P.fanOwner F.outside (F.rimIndex i.castSucc) 0) := by
  rw [P.fanOwner_first_previous_last,F.rimIndex_succ,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply,P.fanOwner_iterate]
  rfl

theorem fan_start_prefix (i : Fin 7) : P.fanOwner F.outside (F.rimIndex i) 0=
    (finRotate 14)^[DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix F.fan i] 0 := by
  refine Fin.induction ?_ ?_ i
  · rw [DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix_zero,F.rimIndex_zero]
    exact F.first
  · intro j ih
    rw [F.fan_start_next,ih,←Function.iterate_add_apply,DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix_step]
    rw [Nat.add_comm (F.fan j.castSucc) (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix F.fan j.castSucc)]

def outer (j : ℕ) : Fin 15 := Classification.PeeledFifteen.gamma ⟨j%14,Nat.mod_lt _ (by decide)⟩

theorem outer_val (j : ℕ) : (outer j).val=DiskCovering.N23.Lower.Residual.R2.SingleCapModel.original j := by
  have h : ∀ i : Fin 14,(Classification.PeeledFifteen.gamma i).val=if i.val=0 then 0 else i.val+1 := by native_decide
  exact h ⟨j%14,Nat.mod_lt _ (by decide)⟩

theorem fan_owner_prefix (i : Fin 7) (k : Fin (D.fanLength (F.rimIndex i)+1)) :
    P.owner (P.fanOwner F.outside (F.rimIndex i) k)=
      P.original (outer (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix F.fan i+k.val)) := by
  rw [P.fanOwner_iterate,F.fan_start_prefix,←Function.iterate_add_apply]
  change P.original (Classification.PeeledFifteen.gamma ((finRotate 14)^[k.val+DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix F.fan i] 0))= _
  apply congrArg P.original
  apply congrArg Classification.PeeledFifteen.gamma
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [Fin.val_zero,zero_add]
  exact congrArg (fun n=>n%14) (Nat.add_comm k.val (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.prefix F.fan i))

def label (v : ℕ) : Fin D.m :=
  if h : v<15 then P.original ⟨v,h⟩
  else if h : v<22 then D.centralBoundary.vertex (F.rimIndex ⟨v-15,by omega⟩)
  else D.centralRoot.val

theorem label_outer (i : Fin 15) : F.label i.val=P.original i := by simp only [label,dite_eq_left i.isLt]

theorem label_active (j : ℕ) : F.label (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.original j)=P.original (outer j) := by
  rw [←outer_val,F.label_outer]

theorem label_shallow (i : Fin 7) : F.label (15+i.val)=D.centralBoundary.vertex (F.rimIndex i) := by
  simp only [label,dite_eq_right (show ¬15+i.val<15 by omega),
    dite_eq_left (show 15+i.val<22 by omega),Nat.add_sub_cancel_left]

theorem label_root : F.label 22=D.centralRoot.val := by norm_num [label]

private theorem isolated_ear (i : Fin 7) (hi : F.rootMask i=false)
    (hp : F.rootMask ((finRotate 7).symm i)=true) (hn : F.rootMask (finRotate 7 i)=true) :
    ∃ g : D.Face,g.val={D.centralBoundary.vertex (F.rimIndex ((finRotate 7).symm i)),
      D.centralBoundary.vertex (F.rimIndex i),D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))} := by
  let S:=D.chosenOriginStar
  have hS:=r1_origin_eq_centralRoot D S F.deep
  obtain ⟨g,hg,_,_⟩:=isolated_nonneighbor_inside_faces D S F.deep (F.rimIndex i)
    (by rw [hS];exact (F.rootMask_false i).mp hi)
    (by rw [hS,F.rimIndex_previous];exact (F.rootMask_true _).mp hp)
    (by rw [hS,F.rimIndex_next];exact (F.rootMask_true _).mp hn)
  exact ⟨g,by simpa only [F.rimIndex_previous,F.rimIndex_next] using hg⟩

theorem roleFace_exists (r : Role) (hr : r.Valid F.fan F.rootMask) :
    ∃ g : D.Face,g.val=(vertices (r.face F.fan)).image F.label := by
  cases r with
  | fan i k =>
    refine ⟨D.fanFace (F.rimIndex i) ⟨k,hr⟩,?_⟩
    rw [P.fanFace_vertices F.outside]
    simp only [SingleCapModel.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      F.label_shallow,F.label_active,F.fan_owner_prefix,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
  | rim i =>
    refine ⟨D.centralBoundary.outsideFace (F.rimIndex i),?_⟩
    rw [D.support_face_vertices,F.rimIndex_next,
      ←D.fanOwner_last F.outside (F.rimIndex i),←P.fanOwner_label,F.fan_owner_prefix]
    simp only [SingleCapModel.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      F.label_shallow,F.label_active,Fin.val_last,fan]
  | cap =>
    refine ⟨P.cap,?_⟩
    rw [P.cap_vertices]
    norm_num [SingleCapModel.Role.face,vertices,label]
  | root i =>
    have hp:=(F.rootMask_true i).mp hr.1
    have hn:=(F.rootMask_true (finRotate 7 i)).mp hr.2
    have he:=D.centralRim_adjacent (F.rimIndex i)
    rw [F.rimIndex_next] at he
    obtain ⟨g,hg⟩:=D.three_cycle_is_face hp he (voronoiDualGraph_symmetric D.center hn)
    refine ⟨g,?_⟩
    rw [hg]
    simp only [SingleCapModel.Role.face,vertices,Finset.image_insert,Finset.image_singleton,F.label_root,F.label_shallow]
  | ear i =>
    obtain ⟨g,hg⟩:=F.isolated_ear i hr.1 hr.2.1 hr.2.2
    refine ⟨g,?_⟩
    rw [hg]
    simp only [SingleCapModel.Role.face,vertices,Finset.image_insert,Finset.image_singleton,F.label_shallow]
  | bridge i =>
    obtain ⟨e,he⟩:=F.isolated_ear i hr.1 hr.2.1 hr.2.2
    have hp:=(F.rootMask_true ((finRotate 7).symm i)).mp hr.2.1
    have hn:=(F.rootMask_true (finRotate 7 i)).mp hr.2.2
    have hindices : ((finRotate 7).symm i)≠finRotate 7 i := by
      have ht : ∀ j : Fin 7,((finRotate 7).symm j)≠finRotate 7 j := by decide +kernel
      exact ht i
    have hpn : D.centralBoundary.vertex (F.rimIndex ((finRotate 7).symm i))≠
        D.centralBoundary.vertex (F.rimIndex (finRotate 7 i)) := by
      intro h
      exact hindices (F.rimEquiv.injective (D.centralBoundary.vertex.injective h))
    have hadj : VoronoiAdjacent D.center
        (D.centralBoundary.vertex (F.rimIndex ((finRotate 7).symm i)))
        (D.centralBoundary.vertex (F.rimIndex (finRotate 7 i))) :=
      ⟨hpn,D.witness e,D.witness_nearest e (by rw [he];simp),D.witness_nearest e (by rw [he];simp)⟩
    obtain ⟨g,hg⟩:=D.three_cycle_is_face hp hadj (voronoiDualGraph_symmetric D.center hn)
    refine ⟨g,?_⟩
    rw [hg]
    simp only [SingleCapModel.Role.face,vertices,Finset.image_insert,Finset.image_singleton,F.label_root,F.label_shallow]

def roleFace (r : Role) (hr : r.Valid F.fan F.rootMask) : D.Face := Classical.choose (F.roleFace_exists r hr)

theorem roleFace_vertices (r : Role) (hr : r.Valid F.fan F.rootMask) :
    (F.roleFace r hr).val=(vertices (r.face F.fan)).image F.label := Classical.choose_spec (F.roleFace_exists r hr)

def frame (_F : SingleCapFrame P) (rev : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B := ⟨P.index (if rev then 1 else 0),rev⟩

private theorem frame_owner_check : ∀ s j : Fin 15,∀ rev : Bool,
    Classification.PhysicalFrame.owner (⟨Classification.PeeledFifteen.advance s (if rev then 1 else 0),rev⟩ :
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) j=
    Classification.PeeledFifteen.advance s ⟨DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label rev j.val,DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label_owner_lt rev j⟩ := by native_decide

theorem label_source_owner (rev : Bool) (j : Fin 15) :
    F.label (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label rev j.val)=D.framedOwner (F.frame rev) (Fin.cast P.boundary.symm j) := by
  have hlt:=DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label_owner_lt rev j
  rw [F.label_outer ⟨_,hlt⟩]
  apply congrArg D.boundary.owner
  apply Fin.ext
  have h:=congrArg Fin.val (frame_owner_check P.start j rev)
  have hb : D.boundary.count = 15 := P.boundary
  cases rev <;> simpa [Classification.StrictVoronoiCover.B15Ear.original,Classification.StrictVoronoiCover.B15Ear.index,Classification.StrictVoronoiCover.framedOwner,frame,
    Classification.PhysicalFrame.owner,Classification.PhysicalFrame.anchor,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
    Classification.PeeledFifteen.advance,finRotate_val,Fin.add_def,Nat.add_mod_mod,P.boundary,hb] using h.symm

variable {s : Certificates.AreaCertificate.Source} {rev : Bool} (M : Matching F.fan F.rootMask rev s)

def sourceCenter (i : Fin s.centers) : Fin D.m := F.label (DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label rev i.val)

theorem source_owner_label (i : Fin s.boundary) :
    F.sourceCenter (s:=s) (rev:=rev)
      ⟨i.val,by have h:=i.isLt;have hb:=M.boundary;have hc:=M.centers;omega⟩ =
      D.framedOwner (F.frame rev) (Fin.cast (M.boundary.trans P.boundary.symm) i) := by
  let j : Fin 15:=Fin.cast M.boundary i
  have h := F.label_source_owner rev j
  have hj : Fin.cast P.boundary.symm j = Fin.cast (M.boundary.trans P.boundary.symm) i :=
    Fin.ext rfl
  rw [hj] at h
  exact h

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (F.sourceRole M k).Valid F.fan F.rootMask ∧
      vertices (faceMap rev s.faces[k])=vertices ((F.sourceRole M k).face F.fan) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face := F.roleFace (F.sourceRole M k) (F.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v∈[s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers,F.sourceCenter (rev:=rev) ⟨v,hvlt⟩∈(F.sourceFace M k).val := by
  have hs:=M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v<s.centers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
  refine ⟨hvlt,?_⟩
  rw [sourceFace,F.roleFace_vertices,←(F.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨DiskCovering.N23.Lower.Residual.R2.SingleCapModel.label rev v,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [vertices,faceMap]

def sourceBinding : Certificates.AreaCertificate.PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans P.boundary.symm
  boundary_le_centers := by have hb:=M.boundary;have hc:=M.centers;omega
  frame := F.frame rev
  centerLabel := F.sourceCenter (rev:=rev)
  owner_label := F.source_owner_label M
  faceLabel := F.sourceFace M
  face_vertices := F.source_face_vertices M

def sourceGeometry : Certificates.AreaCertificate.Geometry s D.rho := (F.sourceBinding M).geometry

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
