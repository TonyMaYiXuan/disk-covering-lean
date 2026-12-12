module

public import DiskCovering.N29.Lower.B15.Four.MaskExit
public import DiskCovering.N29.Lower.B15.Four.MaskData
meta import DiskCovering.N29.Lower.B15.Four.MaskExit
meta import DiskCovering.N29.Lower.B15.Four.MaskData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book
open DiskCovering.N29.Lower.Classification (FaceSet)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (slot)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id)
open Geometry.Basic (length)
open Index.Domain.Witness
abbrev Row:=Fin 6490
def originalId (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id) : Row:=⟨i.val,by omega⟩
def supplementaryId (i : Index.Supplement.Slot) : Row:=⟨6188+i.val,by omega⟩
def shape (i : Row) : FaceSet 14:=
  if h : i.val<6188 then DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.cells ⟨i.val,h⟩ else Index.Supplement.cells ⟨i.val-6188,by omega⟩
def values : Array ℤ:=(DiskCovering.Exact.Certificate.CompactStream.Payload.decode payload).getD #[]
def code (i : Row) : ℕ:=(values.getD i.val 0).toNat
def centers (k : ℕ) : Finset (Fin 14):=
  (Finset.univ.filter (fun j : Fin 4=>k/2^j.val%2=1)).image deepId
def verified (i : Row) : Bool:=decide (code i=0) || accepts (shape i) (centers (code i))
def part (i : Fin 13) : Bool:=((List.range 512).map (fun j=>512*i.val+j)).all (fun t=>
  if h : t<6490 then verified ⟨t,h⟩ else true)
def countOld : ℕ:=((List.finRange 6188).filter (fun i=>code (originalId i)≠0)).length
def countExtra : ℕ:=((List.finRange 302).filter (fun i=>code (supplementaryId i)≠0)).length
theorem stats : values.size=6490 ∧ countOld=3032 ∧ countExtra=98:=by native_decide

theorem first : code (supplementaryId 119)=11 ∧ verified (supplementaryId 119)=true:=by native_decide

theorem from_part {k : Fin 13} (ok : part k=true) {i : Row} (slot : i.val/512=k.val) : verified i=true:=by
  let j:=i.val%512
  have eq : 512*k.val+j=i.val:=by dsimp [j];rw [←slot];omega
  have mem : i.val∈(List.range 512).map (fun a=>512*k.val+a):=List.mem_map.mpr
    ⟨j,List.mem_range.mpr (Nat.mod_lt _ (by decide)),eq⟩
  have h:=List.all_eq_true.mp ok i.val mem
  simpa only [dite_eq_left i.isLt] using h

theorem witnessed {i : Row} (all : verified i=true) (live : code i≠0) :
    accepts (shape i) (centers (code i))=true:=by simpa [verified,live] using all

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book
