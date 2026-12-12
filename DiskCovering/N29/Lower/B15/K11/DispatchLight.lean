module

public import DiskCovering.N29.Lower.B15.K11.DispatchData
public import DiskCovering.N29.Lower.B15.K11.Wallet
public import DiskCovering.N29.Lower.B15.K11.RingGeometry
meta import DiskCovering.N29.Lower.B15.K11.DispatchData
meta import DiskCovering.N29.Lower.B15.K11.Wallet
meta import DiskCovering.N29.Lower.B15.K11.RingGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open scoped Classical BigOperators
abbrev Tri := Fin 14 × Fin 14 × Fin 14
def unpack (v : Nat) : Tri := (Fin.ofNat 14 v,Fin.ofNat 14 (v/14),Fin.ofNat 14 (v/196))
def hdr (n : Responses.Wallet.Index) (j : Nat) := (headers.getD (7*n.val+j) 0).toNat
def kind (n : Responses.Wallet.Index) := hdr n 0
def word (n : Responses.Wallet.Index) : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id := Fin.ofNat _ (hdr n 1)
def named (n : Responses.Wallet.Index) := (List.range (hdr n 4)).map (fun t=>unpack (faceNames.getD (hdr n 3+t) 0).toNat)
def bands (n : Responses.Wallet.Index) : List DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Band := (List.range (hdr n 6)).map (fun t=>Fin.ofNat _ (bandNames.getD (hdr n 5+t) 0).toNat)
def rowOK (n : Responses.Wallet.Index) : Bool := match Responses.Wallet.planAt n with
  | none=>false
  | some p=>decide (p.kind=kind n ∧ p.ring=word n ∧ p.faces=named n ∧ p.ports=bands n)
def menu (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) : List Responses.Wallet.Index :=
  (List.range (menus.getD (33*i.val) 0).toNat).map (fun j=>Fin.ofNat _ (menus.getD (33*i.val+1+j) 0).toNat)
def markedWord (j : Fin 19) : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id := Fin.ofNat _ (markedIds.getD j.val 0).toNat
def Base (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) (n : Responses.Wallet.Index) := word n=i ∧ kind n=0 ∧ named n=[]
def base (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id) : Responses.Wallet.Index := Fin.ofNat _ (baseRows.getD i.val (-1)).toNat
theorem words : ∀ i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Id,DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.price i=(-1) → Base i (base i) ∨ ∃ j : Fin 19,markedWord j=i := by unfold Base; native_decide

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
