module

public import DiskCovering.N29.Lower.B17.K10.SourceLabels
meta import DiskCovering.N29.Lower.B17.K10.SourceLabels

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear Central.Classification.SeventeenCentral B17Unit22.SwitchMatrix
open scoped Classical Fin.NatCast Fin.IntCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem owner_residue (z : Int) : site (z%17).toNat=Central.Classification.SeventeenCentral.Annular.o (z:Slot) := by
  apply Fin.ext
  change (z%17).toNat%29 = (z : Slot).val
  rw [Fin.val_intCast,Nat.mod_eq_of_lt (by omega : (z%17).toNat<29)]
  rfl

private theorem read {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}
    {V : Central.Classification.SeventeenCentral.Annular.Course S F} (E : EarOffset S F V) (j : Fin 11) : (word E).getD j.val 0=wire E j.val := by
  simpa [List.getD] using congrArg (fun v : Option Int=>v.getD 0) (value_at E j)

private theorem clockwise : ∀ (x j : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool),
    (Central.Classification.SeventeenCentral.Annular.spin x b j.val=Central.Classification.SeventeenCentral.Annular.link x b j.val ∧
      Central.Classification.SeventeenCentral.Annular.spin x b (j+1).val=Central.Classification.SeventeenCentral.Annular.link x b j.val+1) ∨
    (Central.Classification.SeventeenCentral.Annular.spin x b j.val=Central.Classification.SeventeenCentral.Annular.link x b j.val+1 ∧
      Central.Classification.SeventeenCentral.Annular.spin x b (j+1).val=Central.Classification.SeventeenCentral.Annular.link x b j.val) := by native_decide

open scoped Fin.CommRing in
theorem endpoint_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    labels C E (site (((word E).getD ((j.val+1)%10) 0)%17).toNat)=
      ownerAt D hb (C.frame.port (Central.Classification.SeventeenCentral.Annular.seamID C.cumulative (E.marked+j))) := by
  let slot : Fin 11:=⟨(j.val+1)%10,by omega⟩
  have val : (word E).getD ((j.val+1)%10) 0=wire E ((j.val+1)%10):=read E slot
  rw [val,owner_residue,source_owner,source_seam C E j]
  have same : (wire E ((j.val+1)%10):Slot)=(wire E (j.val+1):Slot) := by
    by_cases last : j.val=9
    · rw [last];change (wire E 0:Slot)=(wire E 10:Slot)
      rw [endpoint_distance];push_cast;norm_num
    · rw [Nat.mod_eq_of_lt (by have h:=j.isLt;omega)]
  rw [same]

private theorem rot {m : ℕ} (sz : m=10) (i : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    finRotate m (finCongr sz.symm i)=finCongr sz.symm (i+1) := by
  subst m;exact (by decide : ∀ j : Fin 10,finRotate 10 j=j+1) i

/-- Both possible orientations of the original ten-shell cycle attach this
source SSO triple to the true supporter of the corresponding shell edge. -/
theorem labelled_seam (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    labelledTriangle (labels C E) [17+j.val,17+(j.val+1)%10,(((word E).getD ((j.val+1)%10) 0)%17).toNat] ∈ D.labels.1 := by
  let V:=C.cumulative
  let v:=fun x : Central.Classification.SeventeenCentral.Annular.ShellSlot=>C.patch.vertices (finCongr C.size.symm x)
  let i:=E.marked+j
  let h:=Central.Classification.SeventeenCentral.Annular.seamID V i
  have next : E.marked+(j+1)=i+1:=by dsimp [i];abel
  have shell : ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,site (17+j.val)=Central.Classification.SeventeenCentral.Annular.sh j:=by decide
  have nextSite : site (17+(j.val+1)%10)=Central.Classification.SeventeenCentral.Annular.sh (j+1) := (by decide :
    ∀ j : Central.Classification.SeventeenCentral.Annular.ShellSlot,site (17+(j.val+1)%10)=Central.Classification.SeventeenCentral.Annular.sh (j+1)) j
  have actual : ({v h,v (h+1),ownerAt D hb (C.frame.port h)}:Finset (Fin n))∈D.labels.1:=by
    simpa only [v,rot C.size,C.bound.link] using C.patch.outside (finCongr C.size.symm h)
  have edge := clockwise (Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame V.start) i V.flip
  change (Central.Classification.SeventeenCentral.Annular.cell V i=h ∧ Central.Classification.SeventeenCentral.Annular.cell V (i+1)=h+1) ∨
    (Central.Classification.SeventeenCentral.Annular.cell V i=h+1 ∧ Central.Classification.SeventeenCentral.Annular.cell V (i+1)=h) at edge
  simp only [labelledTriangle,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,
    shell j,nextSite,source_shell,endpoint_owner,next]
  change ({v (Central.Classification.SeventeenCentral.Annular.cell V i),v (Central.Classification.SeventeenCentral.Annular.cell V (i+1)),ownerAt D hb (C.frame.port h)}:Finset (Fin n))∈_
  rcases edge with ⟨a,b⟩|⟨a,b⟩
  · simpa only [a,b] using actual
  · rw [a,b,Finset.insert_comm];exact actual

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
