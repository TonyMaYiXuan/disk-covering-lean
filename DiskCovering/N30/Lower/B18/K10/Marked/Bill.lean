module

public import DiskCovering.N30.Lower.B18.K10.Marked.Quote
public import DiskCovering.N30.Lower.B18.K10.Stars.Kept
public import DiskCovering.N30.Lower.B18.K10.Bare.Angle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade Ears.B18Actual.TenEarCenter Ears.B18Actual.TenEarDeep Stars.B18Actual.TenStarBudget
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole
local notation "B" => Four.B18Actual.TenFourGeometry.bond M T hb
local notation "dSq" => TwoEars.Fan.Zero.sideSq D T.x T.y

theorem split_cost (r : Tariff) (Z : Finset (Fin 10)) :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f)=Ears.B18Actual.TenEarCenter.inside M ((r.owner:ℝ)/100000)+
      ∑i : Interior,((fee r Z i).angle:ℝ)/100000*
        (∑f∈Pairs.B18Actual.TenPairChart.layers M,(if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0)):=by
  let cash:=fun i : Interior=>((fee r Z i).angle:ℝ)/100000
  let base:=Bare.B18Actual.TenBareAngle.feeAt M T ((r.owner:ℝ)/100000) 0 0
  let pay:=fun (i : Interior) (f : M.diagram.Face)=>if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0
  have rate (v : Fin M.diagram.m) : coeff M T hb r Z v=base v+∑i:Interior,if I (.inr i)=v then cash i else 0:=by
    by_cases out:v∈Finset.univ\Q D <;> simp [coeff,base,Bare.B18Actual.TenBareAngle.feeAt,out,cash,neg_div]
  have entry (f : M.diagram.Face) : Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f=
      Pairs.B18Actual.TenPairGeometry.cost D base f+∑i:Interior,cash i*pay i f:=by
    have extra : (∑v∈f.val,∑i:Interior,(if I (.inr i)=v then cash i else 0)*angleAt v f)=∑i:Interior,cash i*pay i f:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq,pay,mul_ite,mul_zero]
    simp only [Pairs.B18Actual.TenPairGeometry.cost,rate,add_mul,Finset.sum_add_distrib,Finset.sum_mul,extra]
    ring
  have outer: (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D base f)=Ears.B18Actual.TenEarCenter.inside M ((r.owner:ℝ)/100000):=by
    simpa only [base,Ears.B18Actual.TenEarCenter.inside,zero_add,zero_mul,add_zero] using Bare.B18Actual.TenBareAngle.account_at M T ((r.owner:ℝ)/100000) 0 0
  simp_rw [entry]
  rw [Finset.sum_add_distrib,outer,Finset.sum_comm (s:=Pairs.B18Actual.TenPairChart.layers M) (t:=Finset.univ)]
  simp only [←Finset.mul_sum,cash,pay]

theorem total (r : Tariff) (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0) :
    Ears.B18Actual.TenEarCenter.inside M ((r.owner:ℝ)/100000)+(credit (fee r Z):ℝ)≤
      ∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f:=by
  let cash:=fun i : Interior=>((fee r Z i).angle:ℝ)/100000
  let pay:=fun (i : Interior) (f : M.diagram.Face)=>if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0
  have stars (i : Interior) : ∑f∈Pairs.B18Actual.TenPairChart.layers M,cash i*pay i f=cash i*(2*Real.pi):=by
    rw [←Finset.mul_sum]
    by_cases zero:cash i=0
    · rw [zero,zero_mul,zero_mul]
    · have keep:Stars.B18Actual.TenKeptStar.retained W i:=by
        rcases i with s|b
        · apply empty s
          by_contra absent
          exact zero (by simp [cash,fee,absent])
        · trivial
      exact congrArg (cash i*·) (Stars.B18Actual.TenKeptStar.physical M T hb i keep)
  rw [split_cost]
  change _≤ Ears.B18Actual.TenEarCenter.inside M _+∑i:Interior,cash i*∑f∈Pairs.B18Actual.TenPairChart.layers M,pay i f
  simp_rw [Finset.mul_sum]
  simp_rw [stars]
  refine add_le_add le_rfl ?_
  simp only [credit,Rat.cast_sum]
  exact Finset.sum_le_sum (fun i _=>Stars.B18Actual.TenStarZero.lower_price _)

include hb in
theorem bound (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0)
    (r : Tariff) (k : Int) (sq val : ℚ) (short : k=0 ∨ dSq≤(sq:ℝ))
    (accepted : quote C Z r k sq=some val) : Ears.B18Actual.TenEarCenter.inside M ((r.owner:ℝ)/100000)≤(val:ℝ):=by
  let F:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z
  dsimp only [quote] at accepted
  split at accepted
  next h=>
    obtain ⟨counts,forms⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨before,after,negative,twice⟩:=of_decide_eq_true counts
    obtain ⟨e,parts⟩:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.chart M T hb hm one C src Z empty before after
    have each (t : ↥F):=face M T hb r Z k F t.val (e t).val (parts t)
      ((Finset.checkAll_eq_true _ _).mp forms _ t.property)
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
    have n:(∑t:↥F,incidence t.val)=2:=(Finset.sum_coe_sort F incidence).trans twice
    have adj:(∑t:↥F,added (field r Z) B F t.val)=0:=
      (Finset.sum_coe_sort F (added (field r Z) B F)).trans (cancels (field r Z) B F)
    have edge:(∑t:↥F,diagonalCost M T hb k t.val)=2*((k:ℝ)/100000*dSq):=by
      simp only [diagonal_eq,←Finset.sum_mul,←Nat.cast_sum,n,Nat.cast_ofNat]
    have value : (∑t:↥F,(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (weights r Z k F t.val):ℝ))=(summed r Z k F:ℝ):=by
      rw [Finset.sum_coe_sort F (fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (weights r Z k F t):ℝ))]
      simp only [summed,Rat.cast_sum]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,e.sum_comp (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f.val),
      adj,add_zero,edge,value,Finset.sum_coe_sort (Pairs.B18Actual.TenPairChart.layers M) (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (coeff M T hb r Z) f)] at sum
    have low:=total M T hb r Z empty
    have price : (k:ℝ)/100000*(sq:ℝ)≤(k:ℝ)/100000*dSq:=by
      rcases short with eq|s
      · simp [eq]
      · exact mul_le_mul_of_nonpos_left s (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast negative) (by norm_num))
    rw [←Option.some.inj accepted]
    push_cast
    dsimp only [F] at sum
    linarith only [sum,low,price]
  next=>contradiction

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote
