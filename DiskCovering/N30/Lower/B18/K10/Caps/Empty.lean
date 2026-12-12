module

public import DiskCovering.N30.Lower.B18.K10.Caps.Score
public import DiskCovering.N30.Lower.B18.K10.ReceiverScan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapEmpty
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry

structure Cut where
  slots : List (Fin 10)
  gain : Nat

def singleLevel (a b : Nat) : Nat :=
  match a,b with
  | 2,3=>1540
  | 2,4=>2020
  | 3,3=>5127
  | 3,4=>5793
  | _,_=>0

/-- Two zero receivers with a common central face already fail the prefix
degree test. Each remaining row is installed only after the 22 real faces
admit the displayed four-face stars and the complete residual partition. -/
def book (a b : Nat) (C : Finset Tile) : List Cut :=
  let xs:=(List.finRange 10).filter fun i=>decide (Degrees.B18Actual.TenPrefixDegree.inner C i=2)
  let two:=xs.flatMap fun i=>(xs.filterMap fun j=>
    if i<j ∧ Degrees.B18Actual.TenPrefixDegree.adjacency C i j=false then some (⟨[i,j],0⟩:Cut) else none)
  let one:=xs.map fun i=>(⟨[i],singleLevel a b⟩:Cut)
  (two++one).filter fun r=>Marked.B18Actual.TenMarkedZero.paid C r.slots.toFinset r.gain

def emptyAt (p : List Nat) (i : Fin 10) :=
  decide (i.val<p.length ∧ p.getD i.val 0=0)

def check (rows : List Cut) (t : DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.Tag) (p : List Nat) :=
  let lower:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.prefixGain t p
  rows.all fun r=> !(r.slots.all (emptyAt p)) || decide (lower<r.gain)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem required (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (p tail : List Nat) (size : ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=p++tail) : check (book T.a T.b C) T.tag p=true:=by
  have words:W=Fans.B18Actual.FanChart.word ⟨p++tail,T.tag⟩:=by
    have h:=T.read
    change W=Fans.B18Actual.FanChart.word ⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),T.tag⟩ at h
    simpa only [size] using h
  apply List.all_eq_true.mpr
  intro r used
  have priced:Marked.B18Actual.TenMarkedZero.paid C r.slots.toFinset r.gain=true:=(List.mem_filter.mp used).2
  by_cases marked:(r.slots.all (emptyAt p))=true
  · have zeros (i : Fin 10) (mem : i∈r.slots.toFinset) : ((originalWord M T.P T.ten T.whole).width) i=0:=by
      have h:=of_decide_eq_true (List.all_eq_true.mp marked i (List.mem_toFinset.mp mem))
      have atPrefix:i.val<p.length:=h.1
      have long:i.val<(p++tail).length:=by simp only [List.length_append];omega
      have same:(p++tail).getD i.val 0=p.getD i.val 0:=by
        rw [List.getD_eq_getElem (p++tail) 0 long,List.getD_eq_getElem p 0 atPrefix,List.getElem_append_left atPrefix]
      rw [words]
      change (p++tail).getD i.val 0 - _ =0
      rw [same,h.2,Nat.zero_sub]
    have low:DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.prefixGain T.tag p<r.gain:=by
      by_contra! enough
      have gain:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenReceiverScan.lower T.tag p tail
      rw [←words] at gain
      exact Marked.B18Actual.TenMarkedZero.physical M T hb hm C src r.slots.toFinset zeros r.gain (enough.trans gain) priced
    simp [marked,low]
  · have absent:(r.slots.all (emptyAt p))=false:=Bool.eq_false_iff.mpr marked
    simp [absent]

end
end DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapEmpty
