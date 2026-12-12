module

public import DiskCovering.N30.Lower.B18.K10.Bare.NetworkBank
meta import DiskCovering.N30.Lower.B18.K10.Bare.NetworkBank
meta import DiskCovering.N30.Lower.B18.K10.Bare.Samples

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare

def book:=Exact.Certificate.IndexedBlocks.ofCheckedLists (Planar.Phases.B18Actual.PhaseSites.approved sampling.val grid) [good0]
def move (a : Nat) (rev : Bool) (i : Nat) := (a+(if rev then 10-i else i))%10
def least (p i j : Nat) := [0,p].all (fun a=>[false,true].all (fun b=>
  let e:=move a b p
  let u:=move a b i
  let v:=move a b j
  decide (¬(a=0 ∧ e=p ∨ a=p ∧ e=0) ∨ 10*i+j≤10*min u v+max u v)))
def labels : Array (Nat×Nat×Nat) := (([4,5] : List Nat).flatMap (fun p=>
  (List.range 10).flatMap (fun i=>((List.range 10).filter (fun j=>decide (i≤j) && least p i j)).map (p,i,·)))).toArray
theorem count : labels.size=49 ∧ book.val.size=49:=by native_decide

end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare
