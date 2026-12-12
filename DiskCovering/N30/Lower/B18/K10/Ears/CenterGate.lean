module

public import DiskCovering.N30.Lower.B18.K10.Ears.CenterRates
public import DiskCovering.N30.Lower.B18.K10.Ears.Outer

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterRates Stars.B18Actual.TenStarGeometry

def marks (w : Word) (k : Nat) :=
  (Finset.univ.filter (fun i : Fin 10=>w.width i=0)).powersetCard k

def hit (C : Finset Tile) (W : Word) (b k p : Nat) (lower : ℚ) :=
  let list:=match b,k with | 3,1=>three1 | 3,2=>three2 | 4,1=>two1 | 4,2=>two2 | _,_=>[]
  list.any (fun r=>r.owner==(p:Int) && (marks W k).checkAny fun z=>
    (charge C W r z).any (fun x=>decide (x<lower)))

def oldBase : ℚ:=Stars.B18Actual.TenStarZero.floor 830000-16*1.6514-2.3345
def plainBase : ℚ:=Stars.B18Actual.TenStarZero.floor 830000-16*1.65146-2.3345
def doubleBound (w : Word) : ℚ:=Stars.B18Actual.TenStarZero.floor 809000-18*1.5968+(Degrees.B18Actual.TenDegreeScore.score w:ℚ)/10000
def blocked (C : Finset Tile) (W : Word) (b : Nat) (low : ℚ) :=
  hit C W b 1 45000 low || hit C W b 2 50000 (doubleBound W)

/-- The two-zero tariff uses the area of all retained faces and the true
outer face-pair gain. It is available before selecting a single-ear path. -/
def halfBlocked (a b : Nat) (C : Finset Tile) (w : Word) :=
  a==2 && (b==3 || b==4) && hit C w b 2 50000 (doubleBound w)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem no_hit (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (b k p : Nat) (l : ℚ) (budget : (l:ℝ)≤ inside M ((p:ℝ)/100000)) : hit C W b k p l=false:=by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨t,_,yes⟩:=List.any_eq_true.mp found
  obtain ⟨same,on⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨zs,_,chosen⟩:=(Finset.checkAny_eq_true _ _).mp on
  cases cash : charge C W t zs with
  | none=>simp [cash] at chosen
  | some r=>
    have due:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.upper M T hb hm C src t zs r cash
    have shape:t.owner=(p:Int):=eq_of_beq same
    rw [shape] at due
    have lt : r<l:=of_decide_eq_true (by simpa [cash] using chosen)
    have real_lt : (r:ℝ)<(l:ℝ):=by exact_mod_cast lt
    exact (not_lt_of_ge (budget.trans (by simpa using due))) real_lt

include hb in
theorem double_lower : (doubleBound W:ℝ)≤ inside M (1/2):=by
  have inner:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  have outer:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
  have turn:=Stars.B18Actual.TenStarZero.lower_price 809000
  unfold DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside doubleBound
  push_cast
  norm_num at turn
  linarith only [inner,outer,turn]

include hb in
theorem half_original (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) : halfBlocked T.a T.b C W=false:=by
  have paid:=no_hit M T hb hm C src T.b 2 50000 (doubleBound W)
    (by convert double_lower M T hb using 1; norm_num)
  simp only [halfBlocked,paid,Bool.and_false]

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (low : ℚ) (given : (low:ℝ)≤ inside M (9/20)) : blocked C W T.b low=false:=by
  have top:=no_hit M T hb hm C src T.b 1 45000 low (by convert given using 1; norm_num)
  have other:=no_hit M T hb hm C src T.b 2 50000 (doubleBound W) (by convert double_lower M T hb using 1; norm_num)
  simp only [blocked,top,other,Bool.false_or]

include hb in
theorem original_of_books (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (plain : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.Book false) (marked : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.Book true) : blocked C W T.b plainBase=false:=by
  have bound:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter.physical_of_books M T.P T.whole hb one plain marked
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  apply physical M T hb hm C src
  unfold plainBase DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside
  push_cast
  norm_num at turn
  linarith only [bound,turn]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate
