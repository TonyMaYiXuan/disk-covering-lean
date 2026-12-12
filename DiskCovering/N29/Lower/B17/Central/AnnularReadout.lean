module

public import DiskCovering.N29.Lower.B17.Central.AnnularCourse
meta import DiskCovering.N29.Lower.B17.Central.AnnularCourse

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical BigOperators Fin.NatCast
noncomputable section

variable {S : Finset Slot} {F : Frame}
def cuts (C : Course S F) (j : Nat) := beforeCount (cursor C.localSteps C.start) j
def run (C : Course S F) (j : ShellSlot) := histogram (cursor C.localSteps C.start) j.val
def cell (C : Course S F) (j : ShellSlot) := spin (side S F C.start) C.flip j.val
def seamID (C : Course S F) (j : ShellSlot) := link (side S F C.start) C.flip j.val

theorem bounds (C : Course S F) :
    cuts C 0=0 ∧ cuts C 10=17 ∧ ∀ j : ShellSlot,cuts C (j.val+1)=cuts C j.val+run C j := by
  refine ⟨by simp [cuts,beforeCount],?_,fun j=>before_step _ _⟩
  have h : Finset.univ.filter (fun i : Slot=>cursor C.localSteps C.start i.val<10)=Finset.univ:=by
    ext i;simp [C.proper i]
  simp [cuts,beforeCount,h]

theorem uniquely (C : Course S F) (i : Slot) :
    ∃! j : ShellSlot,cuts C j.val≤ i.val ∧ i.val<cuts C (j.val+1) := by
  let V:=cursor C.localSteps C.start
  let j : ShellSlot:=⟨V i.val,C.proper i⟩
  have mono:=monotone C.localSteps C.start
  have ord (k : Nat) : i.val<cuts C k ↔ V i.val<k:=ordinal V mono k i
  have char (v : ShellSlot) : cuts C v.val≤ i.val ∧ i.val<cuts C (v.val+1) ↔ V i.val=v.val := by
    rw [show cuts C v.val≤ i.val ↔ ¬i.val<cuts C v.val from not_lt.symm,ord,ord];omega
  exact ⟨j,(char j).mpr rfl,fun y h=>Fin.ext ((char y).mp h).symm⟩

theorem physical_run (C : Course S F) (j : ShellSlot) (i : Slot)
    (lo : cuts C j.val≤ i.val) (hi : i.val<cuts C (j.val+1)) :
    side S F (C.start+i)=cell C j := by
  let V:=cursor C.localSteps C.start
  have mono:=monotone C.localSteps C.start
  have a:= (ordinal V mono (j.val+1) i).mp hi
  have b : ¬V i.val<j.val:=fun less=>Nat.not_lt_of_ge lo ((ordinal V mono j.val i).mpr less)
  have eq : V i.val=j.val:=by omega
  simpa only [cell,show cursor C.localSteps C.start i.val=j.val from eq] using C.sides i

theorem cell_injective (C : Course S F) : Function.Injective (cell C) := by
  have perm : ∀ a : ShellSlot,∀ b : Bool,Function.Injective (fun j : ShellSlot=>spin a b j.val) := by native_decide
  exact perm _ _

theorem multiplicity (C : Course S F) (j : ShellSlot) :
    run C j=(Finset.univ.filter (fun i : Slot=>side S F i=cell C j)).card := by
  let V:=cursor C.localSteps C.start
  have matchesCell (i : Slot) : V i.val=j.val ↔ side S F (C.start+i)=cell C j := by
    let v : ShellSlot:=⟨V i.val,C.proper i⟩
    have id : side S F (C.start+i)=cell C v := C.sides i
    rw [id,(cell_injective C).eq_iff]
    exact ⟨fun h=>Fin.ext h,fun h=>congrArg (fun k : ShellSlot => k.val) h⟩
  let cost:=fun i : Slot=>if side S F i=cell C j then (1:Nat) else 0
  have sum:=Equiv.sum_comp (Equiv.addLeft C.start) cost
  change (∑ i : Slot,cost (C.start+i))=∑ i : Slot,cost i at sum
  change (Finset.univ.filter (fun i : Slot=>V i.val=j.val)).card=_
  simpa only [cost,←matchesCell,Finset.sum_boole,Nat.cast_id] using sum

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

structure Coordinates (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends Tour D Q hb cover where
  cumulative : Course (origins D hb) frame
  endpoints : cuts cumulative 0=0 ∧ cuts cumulative 10=17
  differences : ∀ j : ShellSlot,cuts cumulative (j.val+1)=cuts cumulative j.val+run cumulative j
  segments : ∀ i : Slot,∃! j : ShellSlot,cuts cumulative j.val≤ i.val ∧ i.val<cuts cumulative (j.val+1)
  same_fan : ∀ j : ShellSlot,∀ i : Slot,cuts cumulative j.val≤ i.val → i.val<cuts cumulative (j.val+1) →
    side (origins D hb) frame (cumulative.start+i)=cell cumulative j
  same_port : ∀ j : ShellSlot,frame.port (seamID cumulative j)=cumulative.start+(cuts cumulative (j.val+1):Slot)
  real_counts : ∀ j : ShellSlot,run cumulative j=
    (Finset.univ.filter (fun i : Slot=>side (origins D hb) frame i=cell cumulative j)).card

theorem read_original (D : PhysicalDiagram d mark r) (h : Nonempty (Tour D Q hb cover)) :
    Nonempty (Coordinates D Q hb cover) := by
  obtain ⟨T⟩:=h;obtain ⟨C⟩:=course T.path
  obtain ⟨first,last,diff⟩:=bounds C
  exact ⟨⟨T,C,⟨first,last⟩,diff,uniquely C,physical_run C,C.switches,multiplicity C⟩⟩

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
