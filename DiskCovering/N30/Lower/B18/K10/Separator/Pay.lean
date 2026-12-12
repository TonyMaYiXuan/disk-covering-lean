module

public import DiskCovering.N30.Lower.B18.K10.Separator.Phase
meta import DiskCovering.N30.Lower.B18.K10.Separator.Phase

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPay
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides
open DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain (tick)
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "z" => fun j:Site=>M.diagram.center (I j)
local notation "W" => originalWord M T.P T.ten T.whole
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W
local notation "U" => upperRadius

private theorem huge : maximumArea≤12990381057/10^10:=by
  unfold maximumArea
  have upper : Real.sqrt 3≤(12990381057/10^10:ℝ)*4/3:=by
    rw [Real.sqrt_le_iff];norm_num
  linarith only [upper]

private theorem scale (f : Nat) (p : ℚ) (positive : 0≤p) :
    (f:ℝ)*(M.diagram.rho^2*maximumArea)+(p:ℝ)*M.diagram.rho^2≤((f:ℝ)*(12990381057/10^10)+(p:ℝ))*U^2:=by
  have spare:=mul_le_mul_of_nonneg_left huge (show 0≤(f:ℝ)*M.diagram.rho^2 by positivity)
  have rise:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2)
    (show 0≤(f:ℝ)*(12990381057/10^10)+(p:ℝ) by have hp : (0:ℝ) ≤ (p:ℝ) := Rat.cast_nonneg.mpr positive; positivity)
  linarith only [spare,rise]

include hm actual in
theorem three (v : Side 3) (ok : checks S v=true) (a p s b : Site)
    (chain : v.rods= ![(a,p),(p,s),(s,b)]) (i : Fin 57) :
    (∑e∈v.arc,value M T hb e)+cross (z a) (z b)/2+
      Caps.Quad.B18Actual.QuadSquare.chordPrice (tick i.val:ℝ)*sqDist (z a) (z b) ≤
      ((v.faces.card:ℝ)*(12990381057/10^10)+3/(tick i.val:ℝ)-7/20)*U^2:=by
  let u:=tick i.val
  have range : ∀j:Fin 57,0<tick j.val ∧ (tick j.val)^2<3 ∧ 0≤3/tick j.val-7/20:=by
    intro j; unfold DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick
    have h1 : (j.val : ℚ) + 1 ≤ 57 := by exact_mod_cast j.isLt
    have h0 : (0 : ℚ) < (j.val : ℚ) + 1 := by positivity
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_pow, div_lt_iff₀ (by norm_num)]; nlinarith
    · rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨u0,small,budget⟩:=range i
  have envelope:=Caps.Quad.B18Actual.QuadSquare.chain_abs (z a) (z p) (z s) (z b) (Rat.cast_pos.mpr u0)
    (by exact_mod_cast small : (u:ℝ)^2<3)
  have fee:=account M T hb hm C actual v ok u (7/60) u0 (DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.three_ticks i).2
  have comp:=scale M v.faces.card (3/u-7/20) budget
  rw [chain] at fee
  simp [Fin.sum_univ_succ,value,energy] at fee
  have cut: -Classification.ThreeEdge.cutArea (z a) (z p) (z s) (z b)≤_ :=
    (neg_le_abs _).trans envelope
  dsimp only [Classification.ThreeEdge.cutArea] at cut
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] at comp fee
  dsimp only [value, u] at fee comp ⊢
  simp only [div_eq_mul_inv] at fee comp cut ⊢
  linarith only [fee,cut,comp]

include hm actual in
theorem four (v : Side 4) (ok : checks S v=true) (a p s t b : Site)
    (chain : v.rods= ![(a,p),(p,s),(s,t),(t,b)]) (i : Fin 41) :
    (∑e∈v.arc,value M T hb e)+cross (z a) (z b)/2+
      DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.charge (tick i.val:ℝ)*sqDist (z a) (z b) ≤
      ((v.faces.card:ℝ)*(12990381057/10^10)+4/(tick i.val:ℝ)-1/2)*U^2:=by
  let u:=tick i.val
  have range : ∀j:Fin 41,0<tick j.val ∧ (tick j.val)^2<1 ∧ 0≤4/tick j.val-1/2:=by
    intro j; unfold DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.tick
    have h1 : (j.val : ℚ) + 1 ≤ 41 := by exact_mod_cast j.isLt
    have h0 : (0 : ℚ) < (j.val : ℚ) + 1 := by positivity
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_pow, div_lt_iff₀ (by norm_num)]; nlinarith
    · rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
  obtain ⟨u0,small,budget⟩:=range i
  have envelope:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.envelope (z a) (z p) (z s) (z t) (z b) (Rat.cast_pos.mpr u0)
    (by exact_mod_cast small : (u:ℝ)^2<1)
  have fee:=account M T hb hm C actual v ok u (1/8) u0 (DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.four_ticks i).2
  have comp:=scale M v.faces.card (4/u-1/2) budget
  rw [chain] at fee
  simp [Fin.sum_univ_succ,value,energy] at fee
  have cut: -DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.cut (z a) (z p) (z s) (z t) (z b)≤_ :=(neg_le_abs _).trans envelope
  dsimp only [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorChain.cut] at cut
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at comp fee
  dsimp only [value, u] at fee comp ⊢
  simp only [div_eq_mul_inv] at fee comp cut ⊢
  linarith only [fee,cut,comp]

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPay
