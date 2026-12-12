module

public import DiskCovering.N29.Lower.B16.SourceData
public import DiskCovering.N29.Lower.B16.WindowGraph
meta import DiskCovering.N29.Lower.B16.SourceData
meta import DiskCovering.N29.Lower.B16.WindowGraph

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open Fin.NatCast
open scoped BigOperators

abbrev Row := Fin 71
def lengthAt (t : Row) (j : S) := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.survivors.get t / 10^(8-j.val))%10
def headAt (t : Row) (j : S) := ∑ i : S,if i.val≤j.val then lengthAt t i else 0
def sector (t : Row) (i : O) : S := ((Finset.univ.filter (fun j : S => headAt t j ≤ i.val)).card:S)

structure Pose where
  row : Row
  start : O
  backwards : Bool

def site (P : Pose) (i : O) : O := if P.backwards then P.start-i else P.start+i
def face (P : Pose) (i : O) : O := if P.backwards then site P i-1 else site P i
def shell (P : Pose) (U : Finset O) : S→S := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.tag U (face P 0)) P.backwards
def port (P : Pose) (U : Finset O) (j : S) := shell P U (if P.backwards then j+1 else j)
def physicalEdge (a : S) (f : Bool) (j : S) : S := if f then a-j-1 else a+j

def Fits (U : Finset O) (P : Pose) : Prop :=
  (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.survivors.get P.row=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.ringKey U) ∧
  (∀ i : O,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.tag U (face P i)=shell P U (sector P.row i)) ∧
  ∀ j : S,let i := site P (headAt P.row j:O)
    i∈U ∧ («prefix» U i.val:S)=port P U j
instance (U : Finset O) (P : Pose) : Decidable (Fits U P) := by unfold Fits;infer_instance

def lookup := proposals.foldl (fun acc p => acc.setIfInBounds p.1 p.2) (Array.replicate 65536 0)
def proposed (U : Finset O) : Pose :=
  let code := ((lookup[DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.mask U]?.getD 0)-1)
  ⟨(code:Row),((code/71:Nat):O),decide (1136≤code)⟩

attribute [local irreducible] lookup proposed

private def checkLabels (U : Finset O) : Bool :=
  if DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.Inside U then decide (Fits U (proposed U)) else true

private theorem source_labels_checked : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.scanNine checkLabels=true := by native_decide

theorem labels_checked (U : Finset O) (size : U.card=9) (inside : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.Inside U) :
    Fits U (proposed U) := by
  apply of_decide_eq_true
  simpa only [checkLabels,ite_eq_left inside] using DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.of_scanNine source_labels_checked U size

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
