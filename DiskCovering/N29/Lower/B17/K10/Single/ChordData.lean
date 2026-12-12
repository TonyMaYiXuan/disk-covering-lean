module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block003

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks
open Zero.Classification.SeventeenTen.FanLength.ZeroSource Fan.B17Unit22.FanScalar
open scoped Classical BigOperators
def rows:List Ticket:=Block000.rows++Block001.rows++Block002.rows++Block003.rows
theorem paid_rows : rows.all good=true:=by simp only [rows,List.all_append,Block000.valid.2,Block001.valid.2,Block002.valid.2,Block003.valid.2,Bool.and_self]
abbrev Model:=Fin 105
def rowArray : Array Ticket := rows.toArray

def entry (k:Model):Ticket:=rowArray.getD k.val #[]
def key (k:Model):=tk (entry k)
def deep (k:Model):=td (entry k)
def vertex (k:Model):=tv (entry k)
def w (k:Model):=tw (entry k)
def ceiling (k:Model):=tc (entry k)
def d (k:Model):=tf (entry k)
def edge (k:Model) (j:Face) (h:Fin 3):Node×Node:=let a:=vertex k j (h+1);let b:=vertex k j (h+2);(min a b,max a b)
def required (k:Fin 471):ℚ:=if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=5 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 then 105/100 else if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=6 ∧ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 then 1 else if Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=7 then 7/5 else 115/100
theorem selected : ∀ k:Fin 471,5≤Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k → Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k≤7 → 5<Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k → ∃ i:Model,key i=k ∧ required k≤bound (entry i):=by native_decide
theorem rods : ∀ k:Model,∀ e:Node×Node,(∑ j,∑ h:Fin 3,if edge k j h=e then w k j h else 0)=if e=(10,11) then -rate (entry k) else 0:=by native_decide
theorem used : ∀ k:Model,entry k∈rows:=by native_decide
theorem invoice (k:Model) : ((entry k).size=159 ∧ 0≤rate (entry k) ∧ 0≤bound (entry k) ∧
    (∑ j,tc (entry k) j)+2*(td (entry k) false+td (entry k) true)*(if 0≤td (entry k) false+td (entry k) true then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo)+rate (entry k)*(bound (entry k))^2<1161/50) := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp paid_rows (entry k) (used k))).1
theorem paid (k:Model) (j:Face) : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.checked (w k j) (d k j) (ceiling k j)=true:=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp paid_rows (entry k) (used k))).2 j (List.mem_finRange _)
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
