module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger
public import DiskCovering.N29.Lower.B17.K10.SourceOwnerFaces
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical Fin.IntCast

abbrev Owner:=Fin 17
abbrev Shell:=Fin 10
def next (k:Owner):Owner:=if k=0 then 2 else k+1
def costAt (w:List ℤ) (j:Shell):List Owner:=
  let start:=w.getD j.val 0
  let length:=(w.getD (j.val+1) 0-start).toNat
  ((List.range length).map (fun m=>(start+(m:ℤ):Owner))).filter (·≠1)
def first (w:List ℤ) (j:Shell):Owner:=((w.getD j.val 0:ℤ):Owner)
def last (w:List ℤ) (j:Shell):Owner:=((w.getD (j.val+1) 0:ℤ):Owner)
def groups (w:List ℤ):List Shell:=(List.finRange 10).filter (fun j=>!(costAt w j).isEmpty)
def chain (a:Owner) : List Owner→Owner→Bool
  | [],z=>decide (a=z)
  | p::ps,z=>decide (p=a) && chain (next p) ps z
def linked (w:List ℤ) (a:Owner) : List Shell→Owner→Bool
  | [],z=>decide (a=z)
  | j::js,z=>decide (first w j=a) && linked w (last w j) js z
def tile (w:List ℤ) (j:Shell):Bool:=
  chain (first w j) (costAt w j) (last w j) && (costAt w j).all (fun i=>decide (i≠1 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.choose w i.val=some j.val))
def book (w:List ℤ):Bool:=
  let rows:=groups w
  (rows.all (tile w) && decide ((rows.flatMap (costAt w)).Perm ((List.finRange 17).filter (·≠1)))) &&
  match rows with
  | []=>false
  | j::js=>linked w (last w j) js (first w j)

theorem chain_sum (P:Owner→ℝ) (fees:Owner→ℝ) (a z:Owner) (L:List Owner) (h:chain a L z=true)
    (step:∀ k∈L,fees k=P (next k)-P k) : (L.map fees).sum=P z-P a:=by
  induction L generalizing a with
  | nil=>have eq:a=z:=of_decide_eq_true h;simp [eq]
  | cons x xs ih=>
    obtain ⟨edge,more⟩:=Bool.and_eq_true_iff.mp h
    have start:x=a:=of_decide_eq_true edge
    have tail:=ih (next x) more (fun i hi=>step i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.sum_cons,step x (List.mem_cons_self ..),tail,start]
    ring

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}
def originalFee (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (T:Orientation D.labels) (i:Owner):=net C.ears T (E.origin+i)

theorem transport (E:EarOffset (origins D hb) C.frame C.cumulative) (k:Owner) :
    (E.origin+k∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ↔ k≠1) ∧
    K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) (E.origin+k)=E.origin+next k ∧ (E.origin+k∈origins D hb ↔ k=0):=by
  let o := E.origin
  have sole : origins D hb = {o} := E.sole
  change (o+k∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ↔ k≠1) ∧
    K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) (o+k)=o+next k ∧ (o+k∈origins D hb ↔ k=0)
  rw [sole]
  exact (by native_decide : ∀ e k:Owner,(e+k∈K11.Classification.SeventeenEleven.Ear.Many.kept {e} ↔ k≠1) ∧
    K11.Classification.SeventeenEleven.Ear.Many.next {e} (e+k)=e+next k ∧ (e+k∈({e}:Finset Owner) ↔ k=0)) _ _

theorem same_shell (E:EarOffset (origins D hb) C.frame C.cumulative) (j:Shell) (i:Owner)
    (h:i≠1 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.choose (word E) i.val=some j.val):
    E.origin+i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb) ∧ C.ears.w (E.origin+i)=
      C.patch.vertices (finCongr C.size.symm (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.cell C.cumulative (E.marked+j))) :=by
  have live:=(transport E i).1.mpr h.1
  obtain ⟨s,chosen,k,range,id⟩:=physical_slot E i
  have eq:s=j:=Fin.ext (Option.some.inj (chosen.symm.trans h.2))
  subst s
  have actual:=marked_sector C E j k range
  dsimp only at actual
  rw [id] at actual
  exact ⟨live,actual.2 live⟩

theorem net_debit (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T:Orientation D.labels) (i:Owner):
    net E T i=debit D hb E T i:=by
  unfold net debit
  norm_num [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.slope,Fan.B17Unit22.FanLedger.eta]

theorem total (E:EarOffset (origins D hb) C.frame C.cumulative) (T:Orientation D.labels) (h:book (word E)=true):
    (((groups (word E)).flatMap (costAt (word E))).map (originalFee C E T)).sum=
       ∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net C.ears T i:=by
  have perm:=of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  rw [(perm.map (originalFee C E T)).sum_eq]
  let keep:Finset Owner:=Finset.univ.filter (·≠1)
  let o := E.origin
  have sole : origins D hb = {o} := E.sole
  have eq:(keep.image (o+·))=K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb):=by
    rw [sole]
    exact (by native_decide : ∀ e:Owner,((Finset.univ.filter (·≠1):Finset Owner).image (e+·))=K11.Classification.SeventeenEleven.Ear.Many.kept {e}) o
  have inj : Function.Injective (fun i : Owner => o+i) := (Equiv.addLeft o).injective
  rw [←eq,Finset.sum_image inj.injOn]
  have ids:((List.finRange 17).filter (·≠1)).toFinset=keep:=by native_decide
  have nd:((List.finRange 17).filter (·≠1)).Nodup:=by native_decide
  rw [←ids,List.sum_toFinset _ nd]
  rfl
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
