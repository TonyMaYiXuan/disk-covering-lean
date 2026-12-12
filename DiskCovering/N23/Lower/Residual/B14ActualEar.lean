module

public import DiskCovering.N23.Lower.Residual.B14EarCatalogue
public import DiskCovering.N23.Lower.Classification.B14PeeledFans
public import DiskCovering.N23.Lower.Classification.EarSevenBudget
public import DiskCovering.N23.Lower.Classification.FanZeros
public import DiskCovering.N23.Lower.Candidate.SourceRealization
public import DiskCovering.N23.Lower.Residual.Directory.Checked
meta import DiskCovering.N23.Lower.Residual.B14EarCatalogue
meta import DiskCovering.N23.Lower.Classification.B14PeeledFans
meta import DiskCovering.N23.Lower.Classification.EarSevenBudget
meta import DiskCovering.N23.Lower.Classification.FanZeros
meta import DiskCovering.N23.Lower.Candidate.SourceRealization
meta import DiskCovering.N23.Lower.Residual.Directory.Checked

@[expose] public section

/-! Original B14 one-cap annuli, before reflection reduction. The base
fan and offset are chosen from the actual fan-edge bijection. Every source
center, cap, noncap face, boundary switch and phase uses these same labels.
The ear-tip disk is never removed from the cover. -/
namespace DiskCovering.N23.Lower.Residual.B14ActualEar
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N23.Lower.Residual.B14EarCatalogue
open scoped BigOperators Classical
noncomputable section

structure Data (D : StrictVoronoiCover) where
  ear : D.B14Ear
  rim : D.centralBoundary.size=7
  outside : D.outsideCentral.card=0

namespace Data
variable {D : StrictVoronoiCover} (P : Data D)

def base : Fin D.centralBoundary.size :=
  Classical.choose (P.ear.distinguished_fan_exists P.outside)

def baseSlot : Fin (D.fanLength P.base) :=
  Classical.choose (Classical.choose_spec (P.ear.distinguished_fan_exists P.outside))

theorem base_spec : P.ear.fanOwner P.outside P.base P.baseSlot.castSucc=0 ∧
    1≤D.fanLength P.base ∧ D.fanLength P.base≤2 :=
  Classical.choose_spec (Classical.choose_spec (P.ear.distinguished_fan_exists P.outside))

def offset : ℕ := P.baseSlot.val

theorem offset_lt_two : P.offset<2 := by
  have hk:=P.baseSlot.isLt
  have hb:=P.base_spec.2.2
  exact hk.trans_le hb

def advance (s i : Fin 7) : Fin 7 := ⟨(s.val+i.val)%7,Nat.mod_lt _ (by decide)⟩

private theorem advance_bijective (s : Fin 7) : Function.Bijective (advance s) := by
  have h : ∀ s : Fin 7,Function.Bijective (advance s) := by native_decide
  exact h s

def rimIndex (i : Fin 7) : Fin D.centralBoundary.size :=
  Fin.cast P.rim.symm (advance (Fin.cast P.rim P.base) i)

theorem rimIndex_zero : P.rimIndex 0=P.base := by
  apply Fin.ext
  simp only [rimIndex,advance,Fin.val_cast,Fin.val_zero,Nat.add_zero]
  exact Nat.mod_eq_of_lt (by simpa only [P.rim] using P.base.isLt)

theorem rimIndex_bijective : Function.Bijective P.rimIndex := by
  exact (finCongr P.rim.symm).bijective.comp (advance_bijective _)

theorem rimIndex_next (i : Fin 7) :
    finRotate D.centralBoundary.size (P.rimIndex i)=P.rimIndex (finRotate 7 i) := by
  have h : ∀ s i : Fin 7,finRotate 7 (advance s i)=advance s (finRotate 7 i) := by
    native_decide
  apply Fin.ext
  have hh:=congrArg Fin.val (h (Fin.cast P.rim P.base) i)
  simpa only [rimIndex,Fin.val_cast,finRotate_val,P.rim] using hh

theorem rimIndex_succ (i : Fin 6) :
    P.rimIndex i.succ=finRotate D.centralBoundary.size (P.rimIndex i.castSucc) := by
  rw [P.rimIndex_next]
  congr 1
  apply Fin.ext
  rw [finRotate_val]
  exact (Nat.mod_eq_of_lt (show i.val+1<7 by omega)).symm

def fan : Fan := fun i=>D.fanLength (P.rimIndex i)

theorem fan_sum : (∑ i,P.fan i)=13 := by
  have h:=Equiv.sum_comp (Equiv.ofBijective P.rimIndex P.rimIndex_bijective) D.fanLength
  exact h.trans (P.ear.fanLength_sum P.outside)

theorem fan_admissible : Admissible P.fan P.offset := by
  refine ⟨P.fan_sum,?_,?_,?_⟩
  · intro i
    have hs : D.centralShell.card=7 := D.centralBoundary_size.symm.trans P.rim
    have hinj:=Classification.StrictVoronoiCover.OriginEarStar.b14_support_injective D P.ear.boundary hs
    have hpos : D.fanLength (P.rimIndex i)≠0 := by
      intro hz
      have he:=(D.fan_zero_iff_support_repeat P.outside (P.rimIndex i)).mp hz
      exact D.previous_ne_self (P.rimIndex i) (hinj he)
    have hb:=D.fanLength_bound P.outside (P.rimIndex i)
    rw [P.ear.boundary] at hb
    exact ⟨Nat.one_le_iff_ne_zero.mpr hpos,hb⟩
  · simpa only [fan,P.rimIndex_zero] using P.base_spec.2.2
  · simpa only [fan,P.rimIndex_zero,offset] using P.baseSlot.isLt

def firstOwner : Fin 13 := P.ear.fanOwner P.outside (P.rimIndex 0) 0

private theorem initial_index : ∀ first : Fin 13,∀ off : Fin 2,
    (finRotate 13)^[off.val] first=0 → first.val=(13-off.val)%13 := by
  native_decide

theorem firstOwner_val : P.firstOwner.val=(13-P.offset)%13 := by
  apply initial_index P.firstOwner ⟨P.offset,P.offset_lt_two⟩
  have h:=P.ear.fanOwner_iterate P.outside P.base P.baseSlot.castSucc
  rw [P.base_spec.1] at h
  change (finRotate 13)^[P.offset] (P.ear.fanOwner P.outside (P.rimIndex 0) 0) = 0
  rw [P.rimIndex_zero]
  exact h.symm

def outer (j : ℕ) : Fin 13 := ⟨(j+13-P.offset)%13,Nat.mod_lt _ (by decide)⟩

theorem fan_start_next (i : Fin 6) :
    P.ear.fanOwner P.outside (P.rimIndex i.succ) 0=
      (finRotate 13)^[P.fan i.castSucc]
        (P.ear.fanOwner P.outside (P.rimIndex i.castSucc) 0) := by
  rw [P.ear.fanOwner_first_previous_last,P.rimIndex_succ,
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply,P.ear.fanOwner_iterate]
  rfl

theorem fan_start_prefix (i : Fin 7) :
    P.ear.fanOwner P.outside (P.rimIndex i) 0=
      (finRotate 13)^[«prefix» P.fan i] P.firstOwner := by
  refine Fin.induction ?_ ?_ i
  · rw [prefix_zero]
    rfl
  · intro j ih
    rw [P.fan_start_next,ih,← Function.iterate_add_apply,prefix_step]
    rw [Nat.add_comm (P.fan j.castSucc) («prefix» P.fan j.castSucc)]

theorem fan_owner_prefix (i : Fin 7)
    (k : Fin (D.fanLength (P.rimIndex i)+1)) :
    P.ear.fanOwner P.outside (P.rimIndex i) k=P.outer («prefix» P.fan i+k.val) := by
  rw [P.ear.fanOwner_iterate,P.fan_start_prefix,← Function.iterate_add_apply]
  apply Fin.ext
  rw [finRotate_iterate_val,P.firstOwner_val]
  change (((13-P.offset)%13)+(k.val+«prefix» P.fan i))%13=
    («prefix» P.fan i+k.val+13-P.offset)%13
  rw [Nat.mod_add_mod]
  congr 1
  have ho:=P.offset_lt_two
  omega

theorem support_prefix (i : Fin 7) :
    D.boundary.owner (D.supportOwner (P.rimIndex i))=
      P.ear.owner (P.outer («prefix» P.fan i+P.fan i)) := by
  rw [← D.fanOwner_last P.outside (P.rimIndex i),
    ← P.ear.fanOwner_label P.outside (P.rimIndex i),P.fan_owner_prefix]
  rfl

def label (v : ℕ) : Fin D.m :=
  if h : v<14 then P.ear.original ⟨v,h⟩
  else if h : v<21 then D.centralBoundary.vertex (P.rimIndex ⟨v-14,by omega⟩)
  else D.centralRoot.val

theorem label_outer (i : Fin 14) : P.label i.val=P.ear.original i := by
  simp only [label,dite_eq_left i.isLt]

theorem label_shallow (i : Fin 7) :
    P.label (14+i.val)=D.centralBoundary.vertex (P.rimIndex i) := by
  have h0 : ¬14+i.val<14 := by omega
  have h1 : 14+i.val<21 := by omega
  simp only [label,dite_eq_right h0,dite_eq_left h1,Nat.add_sub_cancel_left]

theorem label_outerIndex (j : ℕ) :
    P.label (DiskCovering.N23.Lower.Residual.B14EarCatalogue.outerIndex P.offset j)=P.ear.owner (P.outer j) := by
  have hj : (j+13-P.offset)%13<13 := Nat.mod_lt _ (by decide)
  by_cases hz : (j+13-P.offset)%13=0
  · have he : P.outer j=0 := Fin.ext hz
    unfold DiskCovering.N23.Lower.Residual.B14EarCatalogue.outerIndex
    rw [ite_eq_left hz, Classification.StrictVoronoiCover.B14Ear.owner, he]
    rfl
  · have hk : (j+13-P.offset)%13+1<14 := by omega
    have hn : P.outer j≠0 := fun he => hz (congrArg Fin.val he)
    unfold DiskCovering.N23.Lower.Residual.B14EarCatalogue.outerIndex
    rw [ite_eq_right hz, Classification.StrictVoronoiCover.B14Ear.owner, Classification.PeeledFourteen.gamma, ite_eq_right hn]
    exact P.label_outer ⟨_,hk⟩

def roleFace (r : Role) (hr : r.Valid P.fan) : D.Face :=
  match r with
  | .cap => P.ear.cap
  | .fan i k => D.fanFace (P.rimIndex i) ⟨k,hr⟩
  | .rim i => D.centralBoundary.outsideFace (P.rimIndex i)

theorem role_vertices (r : Role) (hr : r.Valid P.fan) :
    (P.roleFace r hr).val=(vertices (r.face P.fan P.offset)).image P.label := by
  cases r with
  | cap =>
    rw [roleFace,P.ear.cap_vertices]
    simp only [B14EarCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton]
    rfl
  | fan i k =>
    rw [roleFace,P.ear.fanFace_vertices P.outside,P.fan_owner_prefix,P.fan_owner_prefix]
    simp only [B14EarCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_outerIndex,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc]
  | rim i =>
    rw [roleFace,D.support_face_vertices,P.rimIndex_next,P.support_prefix]
    have hn : (finRotate 7 i).val=(i.val+1)%7 := finRotate_val i
    simp only [B14EarCatalogue.Role.face,vertices,Finset.image_insert,Finset.image_singleton,
      P.label_shallow,P.label_outerIndex,← hn]

def frame (rev : Bool) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap D.B :=
  ⟨P.ear.index (if rev then 1 else 0),rev⟩

private theorem frame_owner_index : ∀ s j : Fin 14,∀ rev : Bool,
    (Classification.PhysicalFrame.owner
      (⟨Classification.PeeledFourteen.advance s (if rev then 1 else 0),rev⟩ : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 14) j).val=
      (s.val+DiskCovering.N23.Lower.Residual.B14EarCatalogue.label rev j.val)%14 := by native_decide

theorem label_source_owner (rev : Bool) (j : Fin 14) :
    P.label (DiskCovering.N23.Lower.Residual.B14EarCatalogue.label rev j.val)=
      D.framedOwner (P.frame rev) (Fin.cast P.ear.boundary.symm j) := by
  have hs : DiskCovering.N23.Lower.Residual.B14EarCatalogue.label rev j.val<14 := by
    cases rev
    · exact j.isLt
    · unfold DiskCovering.N23.Lower.Residual.B14EarCatalogue.label
      rw [ite_eq_left rfl,ite_eq_left j.isLt]
      exact Nat.mod_lt _ (by decide)
  rw [P.label_outer ⟨_,hs⟩]
  apply congrArg D.boundary.owner
  apply Fin.ext
  have h:=frame_owner_index P.ear.start j rev
  have hb : D.boundary.count = 14 := P.ear.boundary
  cases rev <;>
    norm_num [Classification.StrictVoronoiCover.framedOwner,frame,Classification.StrictVoronoiCover.B14Ear.original,Classification.StrictVoronoiCover.B14Ear.index,
      Classification.PeeledFourteen.advance,Classification.PhysicalFrame.owner,Classification.PhysicalFrame.anchor,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,finRotate_val,Fin.val_add,P.ear.boundary,hb] at h ⊢ <;> exact h.symm

variable {s : Source} {rev : Bool} (M : Matching P.fan P.offset rev s)

def sourceCenter (i : Fin s.centers) : Fin D.m :=
  P.label (DiskCovering.N23.Lower.Residual.B14EarCatalogue.label rev i.val)

theorem source_owner_label (i : Fin s.boundary) :
    P.sourceCenter (s := s) (rev := rev)
      ⟨i.val, by
        have hi := i.isLt
        have hb := M.boundary
        have hc := M.centers
        omega⟩ =
      D.framedOwner (P.frame rev) (Fin.cast (M.boundary.trans P.ear.boundary.symm) i) := by
  let j : Fin 14:=Fin.cast M.boundary i
  simpa only [sourceCenter,j,Fin.val_cast,Fin.cast_cast] using P.label_source_owner rev j

def sourceRole (k : Fin s.faces.length) : Role :=
  Classical.choose (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

theorem sourceRole_spec (k : Fin s.faces.length) :
    (P.sourceRole M k).Valid P.fan ∧
    vertices (mappedFace rev s.faces[k])=vertices ((P.sourceRole M k).face P.fan P.offset) :=
  Classical.choose_spec (M.face s.faces[k] (List.getElem_mem k.isLt)).2.2.2

def sourceFace (k : Fin s.faces.length) : D.Face :=
  P.roleFace (P.sourceRole M k) (P.sourceRole_spec M k).1

theorem source_face_vertices (k : Fin s.faces.length) (v : ℕ)
    (hv : v∈[s.faces[k].1,s.faces[k].2.1,s.faces[k].2.2]) :
    ∃ hvlt : v<s.centers,
      P.sourceCenter (rev := rev) ⟨v,hvlt⟩∈(P.sourceFace M k).val := by
  have hs:=M.face s.faces[k] (List.getElem_mem k.isLt)
  have hvlt : v<s.centers := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
  refine ⟨hvlt,?_⟩
  rw [sourceFace,P.role_vertices,← (P.sourceRole_spec M k).2]
  apply Finset.mem_image.mpr
  refine ⟨DiskCovering.N23.Lower.Residual.B14EarCatalogue.label rev v,?_,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [vertices,mappedFace]

def sourceBinding : DiskCovering.N23.Lower.Candidate.PhysicalSourceBinding D s where
  boundary_eq:=M.boundary.trans P.ear.boundary.symm
  boundary_le_centers:=by rw [M.boundary,M.centers];omega
  frame:=P.frame rev
  centerLabel:=P.sourceCenter (rev := rev)
  owner_label:=P.source_owner_label M
  faceLabel:=P.sourceFace M
  face_vertices:=P.source_face_vertices M

def sourceGeometry : DiskCovering.N23.Lower.Residual.DBM.Geometry s D.rho := (P.sourceBinding M).geometry

/-- The original 191 accepted rows are consumed on physical faces. The
nine remaining rows are faithfully retained as explicit alternatives. -/
theorem remaining_word : ∃ rev : Bool,
    (word P.fan rev,reflectedOffset P.fan P.offset rev)∈unclosedWords := by
  rcases DiskCovering.N23.Lower.Residual.B14EarCatalogue.classification P.fan P.offset P.fan_admissible with h | ⟨s,hs,rev,M⟩
  · exact h
  · obtain ⟨record,hcheck,hsource⟩:=DiskCovering.N23.Lower.Residual.Directory.all_sources_certified s hs
    have hf : False := by
      apply DiskCovering.N23.Lower.Residual.excludes record hcheck D.radius_nonneg D.rho_lt.le
      rw [hsource]
      exact P.sourceGeometry M
    exact hf.elim

end Data
end
end DiskCovering.N23.Lower.Residual.B14ActualEar
