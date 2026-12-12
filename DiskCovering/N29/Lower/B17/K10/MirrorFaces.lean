module

public import DiskCovering.N29.Lower.B17.K10.MirrorWord
public import DiskCovering.N29.Lower.B17.K10.TrueMark
meta import DiskCovering.N29.Lower.B17.K10.MirrorWord
meta import DiskCovering.N29.Lower.B17.K10.TrueMark

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical
noncomputable section

def transform (v : Fin 29) : Fin 29:=
  if i : v.val<17 then Central.Classification.SeventeenCentral.Annular.o (2-(⟨v.val,i⟩ : Slot))
  else if j : v.val<27 then Central.Classification.SeventeenCentral.Annular.sh (-(⟨v.val-17,by omega⟩:Central.Classification.SeventeenCentral.Annular.ShellSlot)) else v
def embedding : Fin 29 ↪ Fin 29:=⟨transform,by native_decide⟩
def triangle (vs : List Nat) := vs.toFinset.image site
private theorem carry {n : ℕ} (l : Fin 29 ↪ Fin n) {new old : List Nat}
    (eq : (triangle new).map embedding=triangle old) :
    labelledTriangle (embedding.trans l) new=labelledTriangle l old := by
  simpa only [triangle,labelledTriangle,Finset.map_eq_image,Finset.image_image,Function.comp_def,
    Function.Embedding.trans_apply] using congrArg (fun f : Finset (Fin 29)=>f.map l) eq

private theorem ends_fixed : (triangle [0,1,2]).map embedding=triangle [0,1,2] ∧
    (triangle [17,0,2]).map embedding=triangle [17,0,2] := by native_decide
private theorem ordinary_eq : ∀ (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (j : Slot),2≤j.val →
    (triangle [17+s.val,j.val,(j.val+1)%17]).map embedding=
    triangle [17+(otherShell s).val,(otherEdge j).val,((otherEdge j).val+1)%17] := by native_decide

def prior (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) : Central.Classification.SeventeenCentral.Annular.ShellSlot := -(s+1)
private theorem aligns (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) : ((prior s).val+1)%10=(otherShell s).val :=
  (by decide : ∀ s : Central.Classification.SeventeenCentral.Annular.ShellSlot,((prior s).val+1)%10=(otherShell s).val) s
private theorem seam_eq : ∀ (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (u v : Slot),(u.val+v.val)%17=2 →
    (triangle [17+s.val,17+(s.val+1)%10,u.val]).map embedding=
    triangle [17+(prior s).val,17+((prior s).val+1)%10,v.val] := by native_decide
private theorem seam_same (w : List Int) (member : w∈DiskCovering.N29.Lower.B17.B17Unit22.words) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    let new:=(read (reverseWord w) ((s.val+1)%10)%17).toNat
    let old:=(read w (((prior s).val+1)%10)%17).toNat
    (triangle [17+s.val,17+(s.val+1)%10,new]).map embedding=
      triangle [17+(prior s).val,17+((prior s).val+1)%10,old] := by
  dsimp only
  obtain ⟨m,modulus,_,wall⟩:=endpoints w (periodic member) s
  have close : read (reverseWord w) ((s.val+1)%10)%17=read (reverseWord w) (s.val+1)%17:=by
    by_cases h : s.val+1<10
    · rw [Nat.mod_eq_of_lt h]
    · have last : s.val+1=10:=by have u:=s.isLt;omega
      rw [last,Nat.mod_self,periodic (belongs member)];omega
  let v:=read w (otherShell s).val
  let u:=read (reverseWord w) ((s.val+1)%10)
  have congruence : (u%17+v%17)%17=2:=by dsimp [u,v];rw [close,wall];omega
  have inU : (u%17).toNat<17:=by omega
  have inV : (v%17).toNat<17:=by omega
  have same := seam_eq s ⟨(u%17).toNat,inU⟩ ⟨(v%17).toNat,inV⟩ (by dsimp; omega)
  rw [aligns s] at same ⊢
  change (triangle [17+s.val,17+(s.val+1)%10,(u%17).toNat]).map embedding =
    triangle [17+(prior s).val,17+(otherShell s).val,(v%17).toNat]
  exact same

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def source (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :=
  embedding.trans (sourceLabels C E)

theorem outer (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (i : Fin 27) :
    labelledTriangle (source C E) (raw (reverseWord (word E)) i.val)∈D.labels.1 := by
  let w:=word E;let v:=reverseWord w;let l:=sourceLabels C E
  have rows:=«prefix» w;have reflected:=«prefix» v
  have use (j : Fin 27) (eq : (triangle (raw v i.val)).map embedding=triangle (raw w j.val)) :=
    (carry l eq).symm ▸ actual_prefix C E j
  by_cases a : i.val=0
  · exact use 0 (by rw [a,reflected.1];exact ends_fixed.1)
  by_cases b : i.val=1
  · exact use 1 (by rw [b,reflected.2.1];exact ends_fixed.2)
  by_cases c : i.val<17
  · let j : Slot:=⟨i.val,c⟩;have after : 2≤j.val:=by change 2≤ i.val;omega
    let k:=otherEdge j;have ok:=(edge_value j after).2
    obtain ⟨s,before,back⟩:=choice E member j after
    apply use ⟨k.val,by have hk:=k.isLt;omega⟩
    change (triangle (raw v j.val)).map embedding=triangle (raw w k.val)
    rw [reflected.2.2.1 j after,rows.2.2.1 k ok,back,before]
    exact ordinary_eq s j after
  · let s : Central.Classification.SeventeenCentral.Annular.ShellSlot:=⟨i.val-17,by have z:=i.isLt;omega⟩
    have pos : i.val=17+s.val:=by dsimp [s];omega
    apply use ⟨17+(prior s).val,by have hz:=(prior s).isLt;omega⟩
    change (triangle (raw v i.val)).map embedding=triangle (raw w (17+(prior s).val))
    rw [pos,reflected.2.2.2.1 s,rows.2.2.2.1 (prior s)]
    exact seam_same w member s

private theorem core_eq : ∀ (a : Slot) (z : Central.Classification.SeventeenCentral.Annular.ShellSlot) (old deep : Bool) (j : Fin 12),
    (triangle ((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (17+·))).map
      ((embedding.trans (swapDeep deep)).trans (relabeling a z old))=
    (((DiskCovering.N29.Lower.B17.B17Unit22.faces.getD j.val []).map (fun i=>(⟨i%12,Nat.mod_lt _ (by decide)⟩:Fin 12))).toFinset.image
      (Central.Classification.SeventeenCentral.Annular.inner ∘ Central.Classification.SeventeenCentral.Catalog.permute (z,!old,deep))) := by native_decide

theorem central (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (key : C.key=originalKey) (base : C.pose.1=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
    (opposite : C.pose.2.1≠C.cumulative.flip) (j : Fin 12) :
    labelledTriangle (source C E) (raw (reverseWord (word E)) (27+j.val))∈D.labels.1 := by
  let v:=coreOrder.get j;let s:=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked
  have sign : (!C.cumulative.flip)=C.pose.2.1:=by cases h : C.cumulative.flip <;> cases g : C.pose.2.1 <;> simp_all
  have frame : (s,!C.cumulative.flip,C.pose.2.2)=C.pose:=by dsimp [s];rw [←base,sign]
  have decoded:=core_eq E.origin s C.cumulative.flip C.pose.2.2 j
  rw [fixedRows j,frame,←key] at decoded
  have same : labelledTriangle (source C E) (raw (reverseWord (word E)) (27+j.val))=
      (Central.Classification.SeventeenCentral.Annular.core C.key C.pose v).map C.labels.centers := by
    rw [(«prefix» _).2.2.2.2]
    convert congrArg (fun f : Finset (Fin 29)=>f.map C.labels.centers) decoded using 1 <;>
      simp [source,sourceLabels,labels,labelledTriangle,triangle,Finset.map_eq_image,Finset.image_image,Function.comp_def,Central.Classification.SeventeenCentral.Annular.core,s,v]
  let i : Fin 39:=⟨27+v.val,by have h:=v.isLt;omega⟩
  have rawId : Central.Classification.SeventeenCentral.Annular.rows (origins D hb) C.frame C.key C.pose i=Central.Classification.SeventeenCentral.Annular.core C.key C.pose v:=by
    have a : ¬i.val<17:=by dsimp [i];omega
    have b : ¬i.val<27:=by dsimp [i];omega
    simp only [Central.Classification.SeventeenCentral.Annular.rows,Central.Classification.SeventeenCentral.Network.select,dite_eq_right a,dite_eq_right b]
    exact congrArg (Central.Classification.SeventeenCentral.Annular.core C.key C.pose) (Fin.ext (by dsimp [i];omega))
  have real:=C.row_real i;rw [rawId] at real
  rw [same,real,←C.coverFaces];exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back
