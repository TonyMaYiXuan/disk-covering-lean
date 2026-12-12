module

public import DiskCovering.N29.Lower.B17.K10.SourceOwnerFaces
public import DiskCovering.N29.Lower.B17.K10.AlignedData
public import DiskCovering.N29.Lower.Classification.Unit22Branch
meta import DiskCovering.N29.Lower.B17.K10.SourceOwnerFaces
meta import DiskCovering.N29.Lower.B17.K10.AlignedData
meta import DiskCovering.N29.Lower.Classification.Unit22Branch

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim Unit22Placement positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral B17Unit22.SwitchMatrix
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def deepFlip (b : Bool) (i : Fin 29) : Fin 29 := if b && decide (27≤ i.val) then (if i=27 then 28 else 27) else i
def swapDeep (b : Bool) : Fin 29 ↪ Fin 29 :=
  ⟨deepFlip b,(by native_decide : ∀ b,Function.Injective (deepFlip b)) b⟩
def sourceLabels (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :=
  (swapDeep C.pose.2.2).trans (labels C E)

def raw (w : List Int) (i : Nat) := (DiskCovering.N29.Lower.B17.B17Unit22.faceSites DiskCovering.N29.Lower.B17.B17Unit22.faces w).getD i []
theorem «prefix» (w : List Int) : raw w 0=[0,1,2] ∧ raw w 1=[17,0,2] ∧
    (∀ j : Slot,2≤j.val → raw w j.val=[17+(choose w j.val).getD 85,j.val,(j.val+1)%17]) ∧
    (∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,raw w (17+j.val)=[17+j.val,17+(j.val+1)%10,((w.getD ((j.val+1)%10) 0)%17).toNat]) ∧
    ∀ j : Fin 12,raw w (27+j.val)=((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (17+·)) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro i hi;fin_cases i <;> first | rfl | simp at hi
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> rfl

private theorem noDeep (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (vs : List Nat) (lo : ∀ v∈vs,v<27) :
    labelledTriangle (sourceLabels C E) vs=labelledTriangle (labels C E) vs := by
  apply Finset.image_congr
  intro i hi
  have small:=lo i (List.mem_toFinset.mp hi)
  have same : (swapDeep C.pose.2.2) (site i)=site i:=by
    have bound : (site i).val<27:=by dsimp [site];rw [Nat.mod_eq_of_lt (by omega)];exact small
    simp [swapDeep,deepFlip,show ¬27≤(site i).val by omega]
  exact congrArg (labels C E) same

theorem actual_prefix (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (j : Fin 27) : labelledTriangle (sourceLabels C E) (raw (word E) j.val)∈D.labels.1 := by
  let w:=word E
  have rows:=«prefix» w
  have pay {vs : List Nat} (shape : raw w j.val=vs) (small : ∀ v∈vs,v<27)
      (real : labelledTriangle (labels C E) vs∈D.labels.1) : labelledTriangle (sourceLabels C E) (raw w j.val)∈D.labels.1 := by
    rw [shape,noDeep C E vs small];exact real
  have ear:=labelled_ear C E
  by_cases first : j.val=0
  · exact pay (by rw [first];exact rows.1) (by simp) ear.1
  by_cases second : j.val=1
  · exact pay (by rw [second];exact rows.2.1) (by simp) ear.2
  by_cases inner : j.val<17
  · let k : Slot:=⟨j.val,inner⟩
    have after : 2≤k.val:=by dsimp [k];omega
    obtain ⟨s,found,_⟩:=physical_slot E k
    apply pay (rows.2.2.1 k after) _ (labelled_ordinary C E k after)
    intro v mem;rw [found] at mem;simp only [Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at mem
    have sv:=s.isLt;have kv:=k.isLt;rcases mem with rfl|rfl|rfl <;> omega
  · let t : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨j.val-17,by have u:=j.isLt;omega⟩
    have ix : j.val=17+t.val:=by dsimp [t];omega
    apply pay (by rw [ix];exact rows.2.2.2.1 t) _ (labelled_seam C E t)
    intro x hx;simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have tv:=t.isLt;rcases hx with rfl|rfl|rfl <;> omega

def originalKey : Fin 471:=⟨singleSource.pattern%471,Nat.mod_lt _ (by decide)⟩

theorem original_record : singleSource∈Central.Classification.SeventeenCentral.Catalog.roots ∧ singleSource.family=2 ∧ singleSource.unit=22 ∧
    singleSource.disk=8 ∧ singleSource.ear=0 ∧ singleSource.earMask=1 ∧ originalKey=427 := by native_decide

theorem fixedRows : ∀ j : Fin 12,
    ((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (fun i=>(⟨i%12,Nat.mod_lt _ (by decide)⟩:Fin 12))).toFinset=Central.Classification.SeventeenCentral.Network.faceAt originalKey (coreOrder.get j) := by native_decide

private theorem coreWords : ∀ (a : Slot) (z : Central.Classification.SeventeenCentral.Annular.ShellSlot) (rev flip : Bool) (j : Fin 12),
    ((((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (17+·)).toFinset.image site).map ((swapDeep flip).trans (relabeling a z rev)))=
    (((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (fun i=>(⟨i%12,Nat.mod_lt _ (by decide)⟩:Fin 12))).toFinset.image
      (Central.Classification.SeventeenCentral.Annular.inner ∘ Central.Classification.SeventeenCentral.Catalog.permute (z,rev,flip))) := by native_decide

def aligned (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) : Prop :=
  C.key=originalKey ∧ C.pose.1=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked ∧ C.pose.2.1=C.cumulative.flip

theorem actual_core (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (pose : aligned C E) (j : Fin 12) : labelledTriangle (sourceLabels C E) (raw (word E) (27+j.val))∈D.labels.1 := by
  obtain ⟨key,base,sign⟩:=pose
  let v:=coreOrder.get j
  have row:=(fixedRows j)
  let s:=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked
  have frame : (s,C.cumulative.flip,C.pose.2.2)=C.pose:=by dsimp [s];rw [←base,←sign]
  have decoded:=coreWords E.origin s C.cumulative.flip C.pose.2.2 j
  rw [row,frame,←key] at decoded
  have same : labelledTriangle (sourceLabels C E) (raw (word E) (27+j.val))=
      (Central.Classification.SeventeenCentral.Annular.core C.key C.pose v).map C.labels.centers := by
    rw [(«prefix» (word E)).2.2.2.2]
    unfold labelledTriangle sourceLabels labels
    convert congrArg (fun f : Finset (Fin 29)=>f.map C.labels.centers) decoded using 1 <;>
      simp [Finset.map_eq_image,Finset.image_image,Function.comp_def,Central.Classification.SeventeenCentral.Annular.core,s,v]
  let i : Fin 39:=⟨27+v.val,by have h:=v.isLt;omega⟩
  have rawId : Central.Classification.SeventeenCentral.Annular.rows (origins D hb) C.frame C.key C.pose i=Central.Classification.SeventeenCentral.Annular.core C.key C.pose v:=by
    have a : ¬i.val<17:=by dsimp [i];omega
    have b : ¬i.val<27:=by dsimp [i];omega
    simp only [Central.Classification.SeventeenCentral.Annular.rows,Central.Classification.SeventeenCentral.Network.select,dite_eq_right a,dite_eq_right b]
    exact congrArg (Central.Classification.SeventeenCentral.Annular.core C.key C.pose) (Fin.ext (by dsimp [i];omega))
  have real:=C.row_real i
  rw [rawId] at real
  rw [same,real,←C.coverFaces];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem source_rim (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :
    rimOrder (sourceLabels C E)=rimOrder (labels C E) := by
  funext i;change labels C E (swapDeep C.pose.2.2 (site i.val))=_
  have small : (site i.val).val<27:=by dsimp [site];have ix:=i.isLt;omega
  simp [swapDeep,deepFlip,show ¬27≤(site i.val).val by omega,rimOrder]

theorem placement (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (isWord : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (p : aligned C E) : Nonempty (Unit22Placement D) := by
  obtain ⟨t,order,arcs,anchors⟩:=actual_arcs C E
  have rim:=source_rim C E
  refine ⟨⟨sourceLabels C E,word E,isWord,t,by rw [rim];exact order,by rw [rim];exact arcs,?_⟩⟩
  intro i
  by_cases small : i.val<27
  · exact actual_prefix C E ⟨i.val,small⟩
  · let j : Fin 12:=⟨i.val-27,by have ix:=i.isLt;omega⟩
    have ix : i.val=27+j.val:=by dsimp [j];omega
    change labelledTriangle (sourceLabels C E) (raw (word E) i.val)∈_;rw [ix];exact actual_core C E p j

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
