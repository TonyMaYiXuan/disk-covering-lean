module

public import DiskCovering.N29.Lower.B16.OuterWordFaces
public import DiskCovering.N29.Lower.B16.OuterElevenKeys

@[expose] public section

open Fin.NatCast

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Outer.Book.Eleven
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book (word)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Eleven (codes)
abbrev Id:=Fin 9312
def getWord (i:Id) := word 11 ((codes.getD i.val 0).toNat)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Outer.Book.Eleven

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular



abbrev S:=Fin 11
abbrev Site:=Fin 27
abbrev Node:=Fin 70
abbrev Id:=Outer.Book.Eleven.Id
abbrev g:=Outer.Book.Eleven.getWord

def table (w : S→Nat) :=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.originalFaces w
def support (w : S→Nat) (i : Fin 16) : S:=
  ((List.finRange 11).find? (fun j=>decide (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val≤ i.val ∧ i.val<DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val+w j))).getD 0

def shellTriangle (w : S→Nat) (j : S) : Fin 27 × Fin 27 × Fin 27 :=
  (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt w j.val+w j:Nat):Fin 16))
def ownerTriangle (w : S→Nat) (j : Fin 16) : Fin 27 × Fin 27 × Fin 27 :=
  (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite j,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite (j+1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (support w j))

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
