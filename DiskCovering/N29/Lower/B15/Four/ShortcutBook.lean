module

public import DiskCovering.N29.Lower.B15.Four.JoinedSource
public import DiskCovering.N29.Lower.B15.Four.ShortcutData
meta import DiskCovering.N29.Lower.B15.Four.JoinedSource
meta import DiskCovering.N29.Lower.B15.Four.ShortcutData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Basic (length)
open Index.Domain.Witness Fin.NatCast
open scoped Classical
def values:=(DiskCovering.Exact.Certificate.CompactStream.Payload.decode payload).getD #[]
def ticket (i : Entry):ℤ:=values.getD i.val (-1)
def near (G : FaceSet 14) (i j : Fin 14):Prop:=i≠j ∧ ∃ f∈G,i∈f ∧ j∈f
instance (G : FaceSet 14) (i j : Fin 14) : Decidable (near G i j):=by unfold near;infer_instance
def hard (i : Entry) : Prop:=i.val=6131 ∨ i.val=6135 ∨ i.val=6152 ∨ i.val=6488 ∨ i.val=6489
instance (i : Entry) : Decidable (hard i):=by unfold hard;infer_instance
def start (c : ℤ) : S:=if c≤10 then ((c-1).toNat:S) else (((c-11).toNat/14:ℕ):S)
def middle (c : ℤ) : Fin 14:=((c-11).toNat:Fin 14)
def direct (c : ℤ):=decide (c≤10)
def stride (c : ℤ) : S:=if direct c then 2 else 4
def hops (c : ℤ) : ℕ:=if direct c then 1 else 2

def Valid (i : Entry):Prop:=
  let G:=Index.Domain.Witness.graph i
  let c:=ticket i
  let x:=shellId (start c)
  let y:=shellId (start c+stride c)
  if eligible i then if c=0 then hard i else
    0<c ∧ (if direct c then near G x y else near G x (middle c) ∧ near G y (middle c))
  else c=(-1)
instance (i : Entry) : Decidable (Valid i):=by unfold Valid;dsimp only;split_ifs <;> infer_instance

def band (k : Fin 13):= (List.range 512).all fun j=>let h:=512*k.val+j
  if bound : h<6490 then decide (Valid ⟨h,bound⟩) else true

set_option maxHeartbeats 0 in
theorem bands : ∀ k,band k=true:=by native_decide

theorem valid (i : Entry) : Valid i:=by
  let k : Fin 13:=⟨i.val/512,by have:=i.isLt;omega⟩
  have eq : 512*k.val+i.val%512=i.val:=by dsimp [k];omega
  have got:=List.all_eq_true.mp (bands k) (i.val%512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [eq,dite_eq_left i.isLt,decide_eq_true_eq] using got

theorem totals :
    (old.filter (fun i=>decide (0<ticket (Tariff.Mask.Book.originalId i)) && direct (ticket (Tariff.Mask.Book.originalId i)))).length=1082 ∧
    (old.filter (fun i=>decide (0<ticket (Tariff.Mask.Book.originalId i)) && !direct (ticket (Tariff.Mask.Book.originalId i)))).length=152 ∧
    (additional.filter (fun i=>decide (0<ticket (Tariff.Mask.Book.supplementaryId i)) && direct (ticket (Tariff.Mask.Book.supplementaryId i)))).length=87 ∧
    (additional.filter (fun i=>decide (0<ticket (Tariff.Mask.Book.supplementaryId i)) && !direct (ticket (Tariff.Mask.Book.supplementaryId i)))).length=7:=by native_decide

theorem first : ticket 733≠(-1) ∧ ticket 6131=0 ∧ ticket 6488=0 ∧ ticket 6489=0:=by native_decide

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
