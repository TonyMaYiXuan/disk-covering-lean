module

public import DiskCovering.N23.Lower.Residual.R2.TwoCapFans
public import DiskCovering.N23.Lower.Residual.R2.TwoCapModel
public import DiskCovering.N23.Lower.Certificates.PhysicalSource
meta import DiskCovering.N23.Lower.Residual.R2.TwoCapFans
meta import DiskCovering.N23.Lower.Residual.R2.TwoCapModel
meta import DiskCovering.N23.Lower.Certificates.PhysicalSource

@[expose] public section

/-! Transport of a checked two-cap source to the original cover. Every
certificate face receives its actual face witness. The sole symmetry is
the proved physical rotation/reflection of all owners, anchors and sites. -/
namespace DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Residual.R2.TwoCapModel
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : TwoCapBoundary D)

include P in
theorem outside : D.outsideCentral.card=0 := (D.fifteen_owner_central_counts P.boundary).2.2

include P in
theorem rim_size : D.centralBoundary.size=7 :=
  D.centralBoundary_size.trans (D.fifteen_owner_central_counts P.boundary).1

def firstFan : Fin D.centralBoundary.size := Classical.choose (P.adjacent_cap_unit_fans P.outside)

theorem firstFan_spec : D.fanLength P.firstFan=1 ∧ P.fanOwner P.outside P.firstFan 0=0 ∧
    D.fanLength (finRotate D.centralBoundary.size P.firstFan)=1 :=
  Classical.choose_spec (P.adjacent_cap_unit_fans P.outside)

def rotation (s : Fin 7) : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective (fun i=>⟨(s.val+i.val)%7,Nat.mod_lt _ (by decide)⟩) (by
    have h : ∀ s : Fin 7,Function.Bijective
      (fun i : Fin 7=>(⟨(s.val+i.val)%7,Nat.mod_lt _ (by decide)⟩ : Fin 7)) := by native_decide
    exact h s)

def rimEquiv : Fin 7 ≃ Fin D.centralBoundary.size :=
  (rotation (Fin.cast P.rim_size P.firstFan)).trans (finCongr P.rim_size.symm)

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size := P.rimEquiv i

theorem rimIndex_zero : P.rimIndex 0=P.firstFan := by
  apply Fin.ext
  simp only [rimIndex,rimEquiv,rotation,Equiv.trans_apply,Equiv.ofBijective_apply,
    finCongr_apply,Fin.val_cast,Fin.val_zero,add_zero]
  exact Nat.mod_eq_of_lt (by simpa only [P.rim_size] using P.firstFan.isLt)

theorem rimIndex_next (i : Fin 7) :
    P.rimIndex (finRotate 7 i)=finRotate D.centralBoundary.size (P.rimIndex i) := by
  apply Fin.ext
  simp only [rimIndex,rimEquiv,rotation,Equiv.trans_apply,Equiv.ofBijective_apply,
    finCongr_apply,Fin.val_cast,finRotate_val,P.rim_size]
  omega

theorem rimIndex_succ (i : Fin 6) :
    P.rimIndex i.succ=finRotate D.centralBoundary.size (P.rimIndex i.castSucc) := by
  rw [←P.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1<7 by omega)).symm

def fan : DiskCovering.N23.Lower.Residual.R2.TwoCapModel.Fan := fun i=>D.fanLength (P.rimIndex i)

theorem fan_zero : P.fan 0=1 := by rw [fan,P.rimIndex_zero];exact P.firstFan_spec.1

theorem fan_one : P.fan 1=1 := by
  have h:=P.rimIndex_next 0
  change P.rimIndex 1=finRotate D.centralBoundary.size (P.rimIndex 0) at h
  rw [fan,h,P.rimIndex_zero]
  exact P.firstFan_spec.2.2

theorem fan_sum : (∑ i,P.fan i)=13 :=
  (Equiv.sum_comp P.rimEquiv D.fanLength).trans (P.fanLength_sum P.outside)

theorem fan_bounds (i : Fin 7) : 1≤P.fan i ∧ P.fan i≤3 :=
  ⟨D.b15_all_fans_positive P.boundary (P.rimIndex i),
    two_cap_fan_le_three D P.boundary P.cap_count (P.rimIndex i)⟩

theorem fan_adjacent (i : Fin 7) : P.fan i+P.fan (finRotate 7 i)≤5 := by
  rw [fan,fan,P.rimIndex_next]
  exact two_cap_adjacent_fan_sum_le_five D P.boundary P.cap_count (P.rimIndex i)

theorem fan_start_next (i : Fin 6) :
    P.fanOwner P.outside (P.rimIndex i.succ) 0=
      (finRotate 13)^[P.fan i.castSucc] (P.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [P.rimIndex_succ,P.fanOwner_first_previous_last,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply,P.fanOwner_iterate]
  rfl

theorem fan_start_prefix (i : Fin 7) : P.fanOwner P.outside (P.rimIndex i) 0=
    (finRotate 13)^[DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix P.fan i] 0 := by
  refine Fin.induction ?_ ?_ i
  · rw [DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix_zero,P.rimIndex_zero]
    exact P.firstFan_spec.2.1
  · intro j ih
    rw [P.fan_start_next,ih,←Function.iterate_add_apply,DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix_step]
    rw [Nat.add_comm (P.fan j.castSucc) (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix P.fan j.castSucc)]

def outer (j : ℕ) : Fin 15 := DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma ⟨j%13,Nat.mod_lt _ (by decide)⟩

theorem outer_val (j : ℕ) : (outer j).val=DiskCovering.N23.Lower.Residual.R2.TwoCapModel.original j := by
  have h : ∀ i : Fin 13,(DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i).val=
      if i.val=0 then 0 else if i.val=1 then 2 else i.val+2 := by native_decide
  exact h ⟨j%13,Nat.mod_lt _ (by decide)⟩

theorem outer_lt (j : ℕ) : DiskCovering.N23.Lower.Residual.R2.TwoCapModel.original j<15 := by
  rw [←outer_val]
  exact (outer j).isLt

theorem fan_owner_prefix (i : Fin 7) (k : Fin (D.fanLength (P.rimIndex i)+1)) :
    P.owner (P.fanOwner P.outside (P.rimIndex i) k)=
      P.original (outer (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix P.fan i+k.val)) := by
  rw [P.fanOwner_iterate,P.fan_start_prefix,←Function.iterate_add_apply]
  change P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma ((finRotate 13)^[k.val+DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix P.fan i] 0))= _
  apply congrArg P.original
  apply congrArg DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [Fin.val_zero,zero_add]
  exact congrArg (fun n=>n%13) (Nat.add_comm k.val (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.prefix P.fan i))

def label (v : ℕ) : Fin D.m :=
  if h : v<15 then P.original ⟨v,h⟩
  else D.centralBoundary.vertex (P.rimIndex ⟨(v-15)%7,Nat.mod_lt _ (by decide)⟩)

theorem label_outer (i : Fin 15) : P.label i.val=P.original i := by
  simp only [label,dite_eq_left i.isLt]

theorem label_active (j : ℕ) : P.label (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.original j)=P.original (outer j) := by
  rw [←outer_val,P.label_outer]

theorem label_shallow (i : Fin 7) : P.label (15+i.val)=D.centralBoundary.vertex (P.rimIndex i) := by
  simp only [label,dite_eq_right (show ¬15+i.val<15 by omega),Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt i.isLt]

theorem roleFace_exists (r : Role) (hr : r.Valid P.fan) :
    ∃ f : D.Face,f.val=(DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices (r.face P.fan)).image P.label := by
  cases r with
  | fan i k =>
    refine ⟨D.fanFace (P.rimIndex i) ⟨k,hr⟩,?_⟩
    rw [P.fanFace_vertices P.outside]
    simp only [TwoCapModel.Role.face,DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_active,P.fan_owner_prefix,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
  | rim i =>
    refine ⟨D.centralBoundary.outsideFace (P.rimIndex i),?_⟩
    rw [D.support_face_vertices,←P.rimIndex_next,
      ←D.fanOwner_last P.outside (P.rimIndex i),←P.fanOwner_label,P.fan_owner_prefix]
    simp only [TwoCapModel.Role.face,DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_active,Fin.val_last,fan]
  | cap j =>
    refine ⟨P.cap j,?_⟩
    rw [P.cap_vertices]
    fin_cases j <;> norm_num [TwoCapModel.Role.face,DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices,label,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex]

def roleFace (r : Role) (hr : r.Valid P.fan) : D.Face := Classical.choose (P.roleFace_exists r hr)

theorem roleFace_vertices (r : Role) (hr : r.Valid P.fan) :
    (P.roleFace r hr).val=(DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices (r.face P.fan)).image P.label :=
  Classical.choose_spec (P.roleFace_exists r hr)

def frame (rev : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  ⟨P.index (if rev then 3 else 0),rev⟩

private theorem frame_owner_check : ∀ s j : Fin 15,∀ rev : Bool,
    Classification.PhysicalFrame.owner (⟨Classification.PeeledFifteen.advance s (if rev then 3 else 0),rev⟩ :
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) j=
    Classification.PeeledFifteen.advance s ⟨DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label rev j.val,DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label_owner_lt rev j⟩ := by native_decide

theorem label_source_owner (rev : Bool) (j : Fin 15) :
    P.label (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label rev j.val)=
      D.framedOwner (P.frame rev) (Fin.cast P.boundary.symm j) := by
  have hlt := DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label_owner_lt rev j
  rw [P.label_outer ⟨_,hlt⟩]
  apply congrArg D.boundary.owner
  apply Fin.ext
  have h:=congrArg Fin.val (frame_owner_check P.start j rev)
  have hb : D.boundary.count = 15 := P.boundary
  cases rev <;> simpa [original,index,Classification.StrictVoronoiCover.framedOwner,frame,
    Classification.PhysicalFrame.owner,Classification.PhysicalFrame.anchor,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
    Classification.PeeledFifteen.advance,finRotate_val,Fin.add_def,Nat.add_mod_mod,P.boundary,hb] using h.symm

variable {s : Certificates.AreaCertificate.Source} {rev : Bool} (M : Matching P.fan rev s)

def sourceCenter (i : Fin s.centers) : Fin D.m := P.label (DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label rev i.val)

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s:=s) (rev:=rev)
      ⟨i.val,by have h:=i.isLt;have hb:=M.boundary;have hc:=M.centers;omega⟩ =
      D.framedOwner (P.frame rev) (Fin.cast (M.boundary.trans P.boundary.symm) i) := by
  let j : Fin 15:=Fin.cast M.boundary i
  have h := P.label_source_owner rev j
  have hj : Fin.cast P.boundary.symm j = Fin.cast (M.boundary.trans P.boundary.symm) i :=
    Fin.ext rfl
  rw [hj] at h
  exact h

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (P.sourceRole M k).Valid P.fan ∧
      DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices (faceMap rev s.faces[k]) =
        DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices ((P.sourceRole M k).face P.fan) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face := P.roleFace (P.sourceRole M k) (P.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v∈[s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers,P.sourceCenter (rev:=rev) ⟨v,hvlt⟩∈(P.sourceFace M k).val := by
  have hs:=M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v<s.centers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
  refine ⟨hvlt,?_⟩
  rw [sourceFace,P.roleFace_vertices,←(P.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨DiskCovering.N23.Lower.Residual.R2.TwoCapModel.label rev v,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [DiskCovering.N23.Lower.Residual.R2.TwoCapModel.vertices,faceMap]

def sourceBinding : Certificates.AreaCertificate.PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans P.boundary.symm
  boundary_le_centers := by have hb:=M.boundary;have hc:=M.centers;omega
  frame := P.frame rev
  centerLabel := P.sourceCenter (rev:=rev)
  owner_label := P.source_owner_label M
  faceLabel := P.sourceFace M
  face_vertices := P.source_face_vertices M

def sourceGeometry : Certificates.AreaCertificate.Geometry s D.rho := (P.sourceBinding M).geometry

end
end DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
