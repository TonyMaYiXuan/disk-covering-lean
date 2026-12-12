module

public import DiskCovering.N23.Lower.Residual.R1.SharedCapEndFrame
public import DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel
public import DiskCovering.N23.Lower.Certificates.PhysicalSource
public import DiskCovering.N23.Lower.Classification.CapClusterBudget
public import DiskCovering.N23.Lower.Classification.B15Fans
meta import DiskCovering.N23.Lower.Residual.R1.SharedCapEndFrame
meta import DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel
meta import DiskCovering.N23.Lower.Certificates.PhysicalSource
meta import DiskCovering.N23.Lower.Classification.CapClusterBudget
meta import DiskCovering.N23.Lower.Classification.B15Fans

@[expose] public section

/-! The certificate's cap, thirteen OOI faces and eight OII faces are
all faces of the same original cover. No central root triangulation is
introduced, and no owner or witness is replaced by an independent point. -/
namespace DiskCovering.N23.Lower.Residual.R1.SharedCapEndFrame
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {E : D.B14Ear} (F : SharedCapEndFrame E)

theorem fan_start_next (i : Fin 7) : E.fanOwner F.outside (F.rimIndex i.succ) 0 =
    (finRotate 13)^[F.fan i.castSucc] (E.fanOwner F.outside (F.rimIndex i.castSucc) 0) := by
  rw [E.fanOwner_first_previous_last, F.rimIndex_succ, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
    Equiv.symm_apply_apply, E.fanOwner_iterate]
  rfl

theorem fan_start_prefix (i : Fin 8) : E.fanOwner F.outside (F.rimIndex i) 0 =
    (finRotate 13)^[«prefix» F.fan i] 0 := by
  refine Fin.induction ?_ ?_ i
  · rw [prefix_zero, F.rimIndex_zero]
    exact F.first
  · intro j ih
    rw [F.fan_start_next, ih, ←Function.iterate_add_apply, prefix_step]
    rw [Nat.add_comm (F.fan j.castSucc) («prefix» F.fan j.castSucc)]

def outer (j : ℕ) : Fin 14 := Classification.PeeledFourteen.gamma ⟨j%13, Nat.mod_lt _ (by decide)⟩

theorem outer_val (j : ℕ) : (outer j).val = DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.original j := by
  have h : ∀ i : Fin 13, (Classification.PeeledFourteen.gamma i).val = if i.val=0 then 0 else i.val+1 := by
    decide +kernel
  exact h ⟨j%13, Nat.mod_lt _ (by decide)⟩

theorem fan_owner_prefix (i : Fin 8) (k : Fin (D.fanLength (F.rimIndex i)+1)) :
    E.owner (E.fanOwner F.outside (F.rimIndex i) k) =
      E.original (outer («prefix» F.fan i+k.val)) := by
  rw [E.fanOwner_iterate, F.fan_start_prefix, ←Function.iterate_add_apply]
  change E.original (Classification.PeeledFourteen.gamma ((finRotate 13)^[k.val+«prefix» F.fan i] 0)) = _
  apply congrArg E.original
  apply congrArg Classification.PeeledFourteen.gamma
  apply Fin.ext
  rw [finRotate_iterate_val]
  simp only [Fin.val_zero, zero_add]
  exact congrArg (fun n => n%13) (Nat.add_comm k.val («prefix» F.fan i))

def label (v : ℕ) : Fin D.m :=
  if h : v < 14 then E.original ⟨v,h⟩
  else if h : v < 22 then D.centralBoundary.vertex (F.rimIndex ⟨v-14,by omega⟩)
  else D.centralRoot.val

theorem label_outer (i : Fin 14) : F.label i.val = E.original i := by
  simp only [label, dite_eq_left i.isLt]

theorem label_active (j : ℕ) : F.label (DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.original j) = E.original (outer j) := by
  rw [←outer_val, F.label_outer]

theorem label_shallow (i : Fin 8) : F.label (14+i.val) = D.centralBoundary.vertex (F.rimIndex i) := by
  simp only [label, dite_eq_right (show ¬14+i.val < 14 by omega),
    dite_eq_left (show 14+i.val < 22 by omega), Nat.add_sub_cancel_left]

theorem roleFace_exists (r : Role) (hr : r.Valid F.fan) :
    ∃ g : D.Face, g.val = (vertices (r.face F.fan)).image F.label := by
  cases r with
  | fan i k =>
    refine ⟨D.fanFace (F.rimIndex i) ⟨k,hr⟩, ?_⟩
    rw [E.fanFace_vertices F.outside]
    simp only [SharedCapEndModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      F.label_shallow, F.label_active, F.fan_owner_prefix, Fin.val_castSucc, Fin.val_succ,
      ←Nat.add_assoc]
  | rim i =>
    refine ⟨D.centralBoundary.outsideFace (F.rimIndex i), ?_⟩
    rw [D.support_face_vertices, F.rimIndex_next,
      ←D.fanOwner_last F.outside (F.rimIndex i), ←E.fanOwner_label, F.fan_owner_prefix]
    simp only [SharedCapEndModel.Role.face, vertices, Finset.image_insert, Finset.image_singleton,
      F.label_shallow, F.label_active, Fin.val_last, fan]
  | cap =>
    refine ⟨E.cap, ?_⟩
    rw [E.cap_vertices]
    norm_num [SharedCapEndModel.Role.face, vertices, label]

def roleFace (r : Role) (hr : r.Valid F.fan) : D.Face := Classical.choose (F.roleFace_exists r hr)

theorem roleFace_vertices (r : Role) (hr : r.Valid F.fan) :
    (F.roleFace r hr).val = (vertices (r.face F.fan)).image F.label :=
  Classical.choose_spec (F.roleFace_exists r hr)

def frame (_F : SharedCapEndFrame E) (rev : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  ⟨E.index (if rev then 1 else 0), rev⟩

private theorem frame_owner_check : ∀ s j : Fin 14, ∀ rev : Bool,
    Classification.PhysicalFrame.owner (⟨Classification.PeeledFourteen.advance s (if rev then 1 else 0),rev⟩ :
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j =
    Classification.PeeledFourteen.advance s ⟨DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.label rev j.val, label_owner_lt rev j⟩ := by
  native_decide

theorem label_source_owner (rev : Bool) (j : Fin 14) :
    F.label (DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.label rev j.val) =
      D.framedOwner (F.frame rev) (Fin.cast E.boundary.symm j) := by
  have hlt := label_owner_lt rev j
  rw [F.label_outer ⟨_,hlt⟩]
  apply congrArg D.boundary.owner
  apply Fin.ext
  have h := congrArg Fin.val (frame_owner_check E.start j rev)
  have hcount : D.boundary.count=14 := E.boundary
  cases rev <;> simpa [Classification.StrictVoronoiCover.B14Ear.original, Classification.StrictVoronoiCover.B14Ear.index, Classification.StrictVoronoiCover.framedOwner, frame,
    Classification.PhysicalFrame.owner, Classification.PhysicalFrame.anchor, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,
    Classification.PeeledFourteen.advance, finRotate_val, Fin.val_add, E.boundary,hcount] using h.symm

variable {s : Certificates.AreaCertificate.Source} {rev : Bool} (M : Matching F.fan rev s)

def sourceCenter (i : Fin s.centers) : Fin D.m := F.label (DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.label rev i.val)

theorem source_owner_label (i : Fin s.boundary) :
    F.sourceCenter (s:=s) (rev:=rev)
      ⟨i.val,by have h:=i.isLt;have hb:=M.boundary;have hc:=M.centers;omega⟩ =
      D.framedOwner (F.frame rev) (Fin.cast (M.boundary.trans E.boundary.symm) i) := by
  let j : Fin 14 := Fin.cast M.boundary i
  simpa only [sourceCenter, j, Fin.val_cast,Fin.cast_cast] using! F.label_source_owner rev j

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (F.sourceRole M k).Valid F.fan ∧
      vertices (faceMap rev s.faces[k]) = vertices ((F.sourceRole M k).face F.fan) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face := F.roleFace (F.sourceRole M k) (F.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v ∈ [s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v < s.centers, F.sourceCenter (rev:=rev) ⟨v,hvlt⟩ ∈ (F.sourceFace M k).val := by
  have hs := M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v < s.centers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
  refine ⟨hvlt,?_⟩
  rw [sourceFace, F.roleFace_vertices, ←(F.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.label rev v,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [vertices, faceMap]

def sourceBinding : Certificates.AreaCertificate.PhysicalSourceBinding D s where
  boundary_eq := M.boundary.trans E.boundary.symm
  boundary_le_centers := by have hb:=M.boundary;have hc:=M.centers;omega
  frame := F.frame rev
  centerLabel := F.sourceCenter (rev:=rev)
  owner_label := F.source_owner_label M
  faceLabel := F.sourceFace M
  face_vertices := F.source_face_vertices M

def sourceGeometry : Certificates.AreaCertificate.Geometry s D.rho := (F.sourceBinding M).geometry

theorem three_fan_meets_cap (i : Fin 8) (hi : F.fan i = 3) :
    ∃ o, o ∈ D.fanOwners F.outside (F.rimIndex i) ∧ o ∈ D.outerIndices E.cap := by
  by_contra hn
  have hd : Disjoint (D.fanOwners F.outside (F.rimIndex i)) (D.outerIndices E.cap) :=
    Finset.disjoint_left.mpr (fun o ho hc => hn ⟨o,ho,hc⟩)
  have hcard : (D.fanOwners F.outside (F.rimIndex i) ∪ D.outerIndices E.cap).card = 7 := by
    rw [Finset.card_union_of_disjoint hd, D.fanOwners_card, D.outerIndices_card _ E.cap_outer]
    change F.fan i+1+3=7
    rw [hi]
  exact D.no_seven_rest_mixed_clusters _ _ (by simp only [E.boundary,hcard];norm_num)
    (D.center (D.centralBoundary.vertex (F.rimIndex i))) (D.witness E.cap)
    (D.fanOwners_close F.outside (F.rimIndex i)) (fun o ho => D.outerIndices_witness E.cap ho)

theorem capMeet : DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.capMeet F.fan = true := by
  apply capMeet_sound_input
  intro i hi
  obtain ⟨o,ho,hc⟩ := F.three_fan_meets_cap i hi
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp ho
  have hmem := (D.mem_outerIndices E.cap o).mp hc
  have hp := F.fan_owner_prefix i k
  rw [E.fanOwner_label,hk] at hp
  rw [E.cap_vertices,hp] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  have hout : outer («prefix» F.fan i+k.val)=0 ∨ outer («prefix» F.fan i+k.val)=2 := by
    rcases hmem with h | h | h
    · exact Or.inl (E.original_injective h)
    · have ht := E.fan_owner_not_tip F.outside (F.rimIndex i) k
      rw [hk,hp] at ht
      exact (ht h).elim
    · exact Or.inr (E.original_injective h)
  refine ⟨⟨k.val,by have h:=k.isLt;change D.fanLength (F.rimIndex i)=3 at hi;omega⟩,?_⟩
  rcases hout with h | h
  · exact Or.inl ((outer_val _).symm.trans (congrArg Fin.val h))
  · exact Or.inr ((outer_val _).symm.trans (congrArg Fin.val h))

end
end DiskCovering.N23.Lower.Residual.R1.SharedCapEndFrame
