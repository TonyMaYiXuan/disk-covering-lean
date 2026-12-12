module

public import DiskCovering.N29.Lower.B17.K10.RotatedTurns
public import DiskCovering.N29.Lower.B17.Unit22Geometry
meta import DiskCovering.N29.Lower.B17.K10.RotatedTurns

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (Listed PairLabels PhysicalDiagram Rim StrictArcFamily TurnBox cycleNext positiveOwners switchPoint)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral
open scoped Classical
noncomputable section

def relabel (a : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (flip : Bool) (v : Fin 29) : Fin 29 :=
  if h : v.val<17 then Central.Classification.SeventeenCentral.Annular.o (a+⟨v.val,h⟩)
  else if v.val<27 then Central.Classification.SeventeenCentral.Annular.sh (Central.Classification.SeventeenCentral.Annular.spin s flip (v.val-17)) else v

theorem relabel_injective : ∀ a s flip,Function.Injective (relabel a s flip) := by native_decide
def relabeling (a : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (flip : Bool) : Fin 29 ↪ Fin 29:=⟨relabel a s flip,relabel_injective a s flip⟩
private theorem limbs : ∀ (a : Slot) (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) (flip : Bool),
    (∀ i : Slot,relabel a s flip (Central.Classification.SeventeenCentral.Annular.o i)=Central.Classification.SeventeenCentral.Annular.o (a+i)) ∧
    (∀ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,relabel a s flip (Central.Classification.SeventeenCentral.Annular.sh i)=Central.Classification.SeventeenCentral.Annular.sh (Central.Classification.SeventeenCentral.Annular.spin s flip i.val)) ∧
    (∀ v : Fin 29,27≤v.val → relabel a s flip v=v) := by native_decide
private theorem local_shift : ∀ (x j k : Central.Classification.SeventeenCentral.Annular.ShellSlot) (r : Bool),
    Central.Classification.SeventeenCentral.Annular.spin (Central.Classification.SeventeenCentral.Annular.spin x r j.val) r k.val=Central.Classification.SeventeenCentral.Annular.spin x r (j+k).val := by native_decide

theorem shift_listed {n : ℕ} {o : Slot→Fin n} {O : Finset (Fin n)} {R : Finset (Fin n×Fin n)}
    (H : Listed O R o) (e : Slot) : Listed O R (fun i=>o (e+i)) := by
  have cyc : ∀ i : Slot,cycleNext (e+i)=e+cycleNext i := (by decide : ∀ e i : Slot,cycleNext (e+i)=e+cycleNext i) e
  have all {α : Type} [DecidableEq α] (f : Slot→α) : Finset.univ.image (fun i=>f (e+i))=Finset.univ.image f := by
    ext x;constructor
    · intro h;obtain ⟨i,_,eq⟩:=Finset.mem_image.mp h;exact Finset.mem_image.mpr ⟨e+i,Finset.mem_univ _,eq⟩
    · intro h;obtain ⟨i,_,eq⟩:=Finset.mem_image.mp h;exact Finset.mem_image.mpr ⟨i-e,Finset.mem_univ _,by rwa [show e+(i-e)=i by abel]⟩
  refine ⟨H.1.comp (Equiv.addLeft e).injective,(all o).trans H.2.1,?_⟩
  rw [←H.2.2];unfold PairLabels
  simpa only [cyc] using all (fun i : Slot=>(o i,o (cycleNext i)))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def labels (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) : Fin 29 ↪ Fin n :=
  (relabeling E.origin (Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked) C.cumulative.flip).trans C.labels.centers

theorem source_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) (i : Slot) :
    labels C E (Central.Classification.SeventeenCentral.Annular.o i)=ownerAt D hb (E.origin+i) := by
  change C.labels.centers (relabel _ _ _ (Central.Classification.SeventeenCentral.Annular.o i))=_
  rw [(limbs _ _ _).1];exact C.labels.owner_at _

theorem source_shell (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    labels C E (Central.Classification.SeventeenCentral.Annular.sh i)=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative (E.marked+i))) := by
  let V:=C.cumulative;let x:=Central.Classification.SeventeenCentral.Annular.cell V (E.marked+i)
  have spin : Central.Classification.SeventeenCentral.Annular.spin (Central.Classification.SeventeenCentral.Annular.cell V E.marked) V.flip i.val=x:=local_shift _ _ _ _
  change C.labels.centers (relabel _ _ _ (Central.Classification.SeventeenCentral.Annular.sh i))=_
  rw [(limbs _ _ _).2.1,spin]
  change C.labels.centers (Fin.natAdd 17 (Fin.castAdd 2 x))=_
  rw [C.labels.inner_at]
  change C.labels.core (Fin.castAdd 2 x) = C.patch.vertices (finCongr C.size.symm x)
  exact C.labels.shell_at (finCongr C.size.symm x)

theorem actual_arcs (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative) :
    ∃ t : TurnBox 17,Listed (positiveOwners d) D.labels.2 (B17Unit22.SwitchMatrix.rimOrder (labels C E)) ∧
      StrictArcFamily (B17Unit22.SwitchMatrix.rimOrder (labels C E)) d t ∧ ∀ i,switchPoint t i=Central.Classification.SeventeenCentral.Network.originalAnchor D hb (E.origin+i) := by
  have raw : Central.Classification.SeventeenCentral.Network.rim C.labels=ownerAt D hb:=funext C.labels.owner_at
  have new : B17Unit22.SwitchMatrix.rimOrder (labels C E)=(fun i=>ownerAt D hb (E.origin+i)) := by
    funext i
    have id : B17Unit22.SwitchMatrix.site i.val=Central.Classification.SeventeenCentral.Annular.o i:=(by decide : ∀ i : Slot,B17Unit22.SwitchMatrix.site i.val=Central.Classification.SeventeenCentral.Annular.o i) i
    rw [B17Unit22.SwitchMatrix.rimOrder,id];exact source_owner C E i
  have old:=C.arcs;rw [raw] at old
  have list:=C.listed;rw [raw] at list
  obtain ⟨t,arcs,points⟩:=rotated_arcs old E.origin
  rw [new]
  exact ⟨t,shift_listed list _,arcs,fun i=>(points i).trans (C.anchor _)⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
