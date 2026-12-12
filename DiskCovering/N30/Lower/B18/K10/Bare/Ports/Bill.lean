module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Outer
public import DiskCovering.N30.Lower.B18.K10.Bare.Fixed.Plan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortBill
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Fans.Four.B18Actual.FourFanGain Stars.B18Actual.TenStarBudget Ears.B18Actual.TenEarCenter
open scoped BigOperators Classical

def rate (q : Int) : Tariff:=⟨50000,q,q,-50000,false,{}⟩
def earned (W : Word) (S : Finset (Fin 10)) : Nat:=∑i,DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.gain (decide (i∈S)) (W.width i)
def budget (q : Int) (ports extra : Nat) : ℚ:=
  (8.09+2*(q:ℚ)/100000-(ports:ℚ)/2)*(2*3.141592)-18*1.5968+(extra:ℚ)/10000

def recipe (q : Int) (S : Finset (Fin 10)) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  ⟨100000,fun i=>Marked.B18Actual.TenMarkedQuote.axis (rate q) S (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t i),fun _=>0⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "E" => (finCongr T.ten.symm)
local notation "F" => Pairs.B18Actual.TenPairChart.layers M
local notation "g" => Marked.B18Actual.TenMarkedQuote.coeff M T hb

theorem floor (zero : ears D=0) (q : Int) (S : Finset (Fin 10))
    (pos : 0≤(8.09:ℚ)+2*(q:ℚ)/100000-(S.card:ℚ)/2) :
    (budget q S.card (earned W S):ℝ)≤∑f∈F,Pairs.B18Actual.TenPairGeometry.cost D (g (rate q) S) f:=by
  let angle (i : Interior):=∑f∈F,(if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0)
  let shellCost (i : Fin 10):=if i∈S then -angle (.inl i)/2 else 0
  let R:=fun i=>received M T.P T.whole i T.ears_max
  have deep (b : Bool) : angle (.inr b)=2*Real.pi:=Stars.B18Actual.TenKeptStar.physical M T hb (.inr b) trivial
  have cash (i : Fin 10) : ((fee (rate q) S (.inl i)).angle:ℝ)/100000*angle (.inl i)=shellCost i:=by
    by_cases m:i∈S <;> simp [rate,fee,shellCost,m]; ring
  have two : (∑b : Bool,((fee (rate q) S (.inr b)).angle:ℝ)/100000*angle (.inr b))=
      (2*(q:ℝ)/100000)*(2*Real.pi):=by
    rw [Fintype.sum_bool];simp only [fee,rate,deep];ring
  have ledger:=Marked.B18Actual.TenMarkedQuote.split_cost M T hb (rate q) S
  change _=inside M (50000/100000)+∑i:Interior,((fee (rate q) S i).angle:ℝ)/100000*angle i at ledger
  rw [Fintype.sum_sum_type,two] at ledger
  simp_rw [cash] at ledger
  have localAngle (i : Fin 10) : angle (.inl i)=∑f∈F,angleAt (T.P.vertex (E i)) f:=by
    apply Finset.sum_congr rfl
    intro f _
    change (if T.P.vertex (E i)∈f.val then angleAt (T.P.vertex (E i)) f else 0)=_
    unfold angleAt
    split_ifs <;> rfl
  have each (i : Fin 10) :
      (DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.gain (decide (i∈S)) (((originalWord M T.P T.ten T.whole).width) i):ℝ)/10000-(if i∈S then Real.pi else 0)≤R (E i)+shellCost i:=by
    have h:=DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.per M T.P T.whole (E i) hb zero T.ears_max (decide (i∈S))
    change (DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.gain _ (((originalWord M T.P T.ten T.whole).width) i):ℝ)/10000≤R (E i)+_ at h
    by_cases m:i∈S
    · have a:=DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.angle_room M T.P T.whole (E i)
      rw [←localAngle i] at a
      simp only [decide_eq_true m,ite_true,ite_eq_left m,shellCost] at h ⊢
      linarith only [a,h]
    · simpa [m,shellCost] using h
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Nat.cast_sum,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,(((finCongr T.ten.symm)).sum_comp) R] at all
  have money:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  change _≤ inside M (1/2) at money
  have scalar:0≤(8.09:ℝ)+2*(q:ℝ)/100000-(S.card:ℝ)/2:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr pos; push_cast at h; exact h
  have pi:=mul_le_mul_of_nonneg_left Real.pi_gt_d6.le scalar
  rw [ledger]
  unfold budget earned
  norm_num only [show (50000/100000:ℝ)=1/2 by norm_num,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_ofScientific,Rat.cast_natCast,Rat.cast_intCast]
  dsimp only [R] at all
  nlinarith only [all,money,pi]

theorem cell (q : Int) (S : Finset (Fin 10)) (t : Tile) (f : M.diagram.Face)
    (src : f.val=t.image J) (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D (g (rate q) S) f≤(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe q S t):ℝ):=by
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,eq⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have real:f.val={J x,J y,J z}:=by simpa [eq] using src
  obtain ⟨a,b,c⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f real
  have pay:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (recipe q S t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [real]) (by simp [real]) (by simp [real]) a b c
  rw [Pairs.B18Actual.TenPairGeometry.cost,real,Finset.sum_insert (by simp [a,b]),Finset.sum_pair c]
  simp only [Marked.B18Actual.TenMarkedQuote.named]
  conv_lhs at pay => norm_num [recipe]
  dsimp only [x,y,z] at pay ⊢
  linarith only [pay]

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortBill
