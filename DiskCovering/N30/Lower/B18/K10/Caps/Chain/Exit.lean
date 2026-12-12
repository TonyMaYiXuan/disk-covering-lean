module

public import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Physical
meta import DiskCovering.N30.Lower.B18.K10.Caps.Chain.Physical

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainExit
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.OneDeep.Eleven Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainRates DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapChain
open scoped BigOperators

def size (i : Fin 6) := if i.val<3 then 4 else 3
def circle (i : Fin 6) : Fin 23:=![4,4,5,6,6,7] i
def check (i : Fin 6) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :=
  (ceiling (rows i) (Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))).any (fun v=>decide (v<base (rows i)))
set_option maxRecDepth 500000 in
theorem atlas (i : Fin 6) : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 (size i)).checkAll (check i)=true:=by
  revert i; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "S" => TwoEars.Fan.Zero.sideSq D T.x T.y
include T hb

theorem upper (hm : M.diagram.m=30) (i : Fin 6) (a : T.a=2) (b : T.b=size i)
    (distance : S≤(((rows i).high:ℝ)/1000)^2) :
    Ears.B18Actual.TenEarCenter.inside M (9/20)<(base (rows i):ℝ):=by
  obtain ⟨c,on,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at on
  have paid:check i c=true:=(Finset.checkAll_eq_true _ _).mp (atlas i) c on
  unfold check at paid
  cases srcCost:ceiling (rows i) (Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)) with
  | none=>simp [srcCost] at paid
  | some q=>
    have priced:=DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainPhysical.original M T hb hm _ src (rows i) distance q srcCost
    have strict:q<base (rows i):=of_decide_eq_true (by simpa [srcCost] using paid)
    have owner : (rows i).p=45000:=by fin_cases i <;> rfl
    rw [owner] at priced
    exact (show Ears.B18Actual.TenEarCenter.inside M (9/20)≤(q:ℝ) by convert priced using 1; norm_num).trans_lt (by exact_mod_cast strict)

theorem range (hm : M.diagram.m=30) : S≤(2:ℝ)^2:=by
  have h:=(DiskCovering.N30.Lower.B18.OneDeep.two_physical M hm hb T.pair).2.2
  have u:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have j : length (vsub (M.diagram.center T.x) (M.diagram.center T.y))/upperRadius≤2:=
    (div_le_iff₀ u_pos).mpr (by linarith only [h,u])
  exact pow_le_pow_left₀ (div_nonneg (length_nonneg _) u_pos.le) j 2

theorem select_case (hm : M.diagram.m=30) (b : T.b=4 ∨ T.b=3) :
    ∃i : Fin 6,T.b=size i ∧ (((rows i).low:ℝ)/1000)^2≤S ∧ S≤(((rows i).high:ℝ)/1000)^2:=by
  have lo : 0≤S:=sq_nonneg _
  have hi:=range M T hb hm
  rcases b with b|b
  · by_cases l:S≤(1.16:ℝ)^2
    · exact ⟨0,by simpa [size] using b,by simpa [rows] using lo,by convert l using 1; norm_num [rows]⟩
    by_cases h:S≤(1.38:ℝ)^2
    · exact ⟨1,by simpa [size] using b,by convert (le_of_not_ge l) using 1; norm_num [rows],
      by convert h using 1; norm_num [rows]⟩
    · exact ⟨2,by simpa [size] using b,by convert (le_of_not_ge h) using 1; norm_num [rows],
      by convert hi using 1; norm_num [rows]⟩
  · by_cases l:S≤(1:ℝ)^2
    · exact ⟨3,by simpa [size] using b,by simpa [rows] using lo,by convert l using 1; norm_num [rows]⟩
    by_cases h:S≤(1.24:ℝ)^2
    · exact ⟨4,by simpa [size] using b,by convert (le_of_not_ge l) using 1; norm_num [rows],
      by convert h using 1; norm_num [rows]⟩
    · exact ⟨5,by simpa [size] using b,by convert (le_of_not_ge h) using 1; norm_num [rows],
      by convert hi using 1; norm_num [rows]⟩

theorem baseline (one : ears D=1) (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true) :
    (Ears.B18Actual.TenEarCenterGate.plainBase:ℝ)≤Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  have paid:=Ears.B18Actual.TenEarOuter.physical_of_books M T.P T.whole hb one plain cut
  have turns:=Stars.B18Actual.TenStarZero.lower_price 830000
  unfold Ears.B18Actual.TenEarCenterGate.plainBase Ears.B18Actual.TenEarCenter.inside
  push_cast;norm_num at turns
  linarith only [paid,turns]

theorem gains (hm : M.diagram.m=30) (i : Fin 6) (first : (rows i).low≠0)
    (chord : (((rows i).low:ℝ)/1000)^2≤S) :
    ((rows i).circle:ℝ)/1000<ShellGeometry.B18Actual.TenShellMass.supply M T .univ:=by
  let k:=circle i
  let r:=Bare.Circles.B18Actual.TenBareCircleData.rows k
  have matchRow : r.1=true ∧ r.2.1=(rows i).low ∧ r.2.2.1=0 ∧ r.2.2.2=(rows i).circle:=by
    revert first
    fin_cases i <;> decide
  have span:=Ears.B18Actual.TenEarCircleSupply.distance M T (by positivity : 0≤((rows i).low:ℝ)/1000) chord
  have funds:=Bare.B18Actual.TenBareSupply.actual M T hb k none hm
    (by change (Bare.Circles.B18Actual.TenBareCircleBounds.unit r.2.1:ℝ)≤_;rw [matchRow.2.1];push_cast [Bare.Circles.B18Actual.TenBareCircleBounds.unit];exact span)
    (Or.inl ⟨matchRow.2.2.1,rfl⟩)
  change (Bare.Circles.B18Actual.TenBareCircleBounds.unit r.2.2.2:ℝ)<_ at funds
  rw [matchRow.2.2.2] at funds
  simpa only [Bare.B18Actual.TenBareSupply.supplied,Bare.B18Actual.TenBareDemand.profile,show (Bare.Circles.B18Actual.TenBareCircleData.rows k).1=true from matchRow.1,
    ite_true,Bare.B18Actual.TenBareSupply.active,ShellGeometry.B18Actual.TenShellMass.supply,Bare.Circles.B18Actual.TenBareCircleBounds.unit,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat] using funds

theorem inactive (hm : M.diagram.m=30) (one : ears D=1) (a : T.a=2) (b : T.b=4 ∨ T.b=3)
    (plain : Ears.B18Actual.TenEarOriginal.Book false) (cut : Ears.B18Actual.TenEarOriginal.Book true) (shelf : ∀c j,ShellGeometry.B18Actual.TenShellBands.Book c j) :
    ∃s,((originalWord M T.P T.ten T.whole).width) s=0:=by
  by_contra! active
  obtain ⟨i,used,left,right⟩:=select_case M T hb hm b
  have bound:=upper M T hb hm i a used right
  by_cases small:(rows i).low=0
  · have pay:=baseline M T hb one plain cut
    simp only [base,ite_eq_left small,add_zero] at bound
    linarith only [pay,bound]
  · have s:=gains M T hb hm i small left
    have mass:=ShellGeometry.B18Actual.TenShellMass.original M T hb one plain cut shelf Finset.univ (fun j _=>by have h:=active j;omega)
    have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
    simp only [base,ite_eq_right small,Ears.B18Actual.TenEarCenterGate.plainBase] at bound
    push_cast at bound
    simp only [Finset.card_univ,Fintype.card_fin] at mass
    norm_num at turn
    linarith only [s,mass,turn,bound]

end
end DiskCovering.N30.Lower.B18.K10.Caps.Chain.B18Actual.TenCapChainExit
