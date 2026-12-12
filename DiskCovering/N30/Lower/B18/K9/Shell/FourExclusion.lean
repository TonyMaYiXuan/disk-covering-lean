module

public import DiskCovering.N30.Lower.B18.Fans.Four.Gain
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Exclusion

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual
open Zero.B18Actual.NineDual (one_excess revised zeroRow zero_total_upper)
open Dual.B18Actual.NineDual (outside power rimBill totalFee total_upper)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry B15.PositiveCells.ShellFan
open scoped BigOperators Classical

private theorem ceiling (back : Bool) :
    0<(7.59+1/2+(∑v,coefficients back 0 v):ℚ) ∧ totalFee back 0+0.3 <
      (7.59+1/2+(∑v,coefficients back 0 v))*(2*3.141592)-18*1.5968+1.8098:=by
  cases back <;> decide +kernel

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (back : Bool) (T : Marking M P hk 2 (shapeB back)) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

include back T in
theorem receiver_limit (hm : M.diagram.m=30) (hb : M.diagram.B=18) (few : ears D≤1) :
    (∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few)<1.8098:=by
  have lower:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  have upper:=total_upper back T whole 0 hm hb
  have c:=ceiling back
  have safe : 0<(7.59+1/2+(∑v,power back 0 v):ℝ):=by
    have h : ((0:ℚ):ℝ)<((7.59+1/2+(∑v,coefficients back 0 v):ℚ):ℝ):=by exact_mod_cast c.1
    dsimp only [power]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have strict : (totalFee back 0:ℝ)+0.3<
      (7.59+1/2+(∑v,power back 0 v))*(2*3.141592)-18*1.5968+1.8098:=by
    have h : ((totalFee back 0+0.3:ℚ):ℝ)<
        (((7.59+1/2+(∑v,coefficients back 0 v))*(2*3.141592)-18*1.5968+1.8098:ℚ):ℝ):=by exact_mod_cast c.2
    dsimp only [power]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have pi:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) safe
  dsimp only [rimBill] at upper
  linarith only [lower,upper,pi,strict]

private theorem two_receivers (few : ears D≤1) {s t : Fin P.size} (different : s≠t) :
    Fans.Four.B18Actual.FourFanGain.received M P whole s few+Fans.Four.B18Actual.FourFanGain.received M P whole t few≤
      ∑v,Fans.Four.B18Actual.FourFanGain.received M P whole v few:=by
  rw [←Finset.sum_pair (f:=fun v=>Fans.Four.B18Actual.FourFanGain.received M P whole v few) different]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _=>Fans.Four.B18Actual.FourFanGain.positive M P whole v few)

include back T in
/-- At either marking of the unequal three-central-site ring, at most one
original shell receives four boundary steps, even if the outer cap is present. -/
theorem four_unique (hm : M.diagram.m=30) (hb : M.diagram.B=18) {s t : Fin P.size}
    (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) (other : Planar.B18Actual.RunGeometry.steps M P whole t=4) : s=t:=by
  by_contra different
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have A:=Fans.Four.B18Actual.FourFanGain.four M P whole s hb few four
  have B:=Fans.Four.B18Actual.FourFanGain.four M P whole t hb few other
  linarith only [A,B,two_receivers whole few different,receiver_limit back T whole hm hb few]

include back T in
/-- If four original steps and a pure-outer triangle both occur, the actual
mixed recipient of that triangle belongs to this very four-step shell. -/
theorem four_owns_ear (hm : M.diagram.m=30) (hb : M.diagram.B=18) {s t : Fin P.size}
    (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) (j : Fin (width M P whole t))
    (mark : jump M P whole t j=2) : s=t:=by
  by_contra different
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  let pay:=fun i : Fin (width M P whole t)=>if jump M P whole t i=2 then Fans.Four.B18Actual.FourFanGain.bonus else 0
  have nonneg (i : Fin (width M P whole t)) : 0≤pay i:=by dsimp only [pay];split <;> norm_num [Fans.Four.B18Actual.FourFanGain.bonus]
  have paid:=Finset.single_le_sum (s:=Finset.univ) (fun i _=>nonneg i) (Finset.mem_univ j)
  have tag : pay j=Fans.Four.B18Actual.FourFanGain.bonus:=ite_eq_left mark
  rw [tag] at paid
  have B:=paid.trans (Fans.Four.B18Actual.FourFanGain.outside M P whole t (few:=few))
  have A:=Fans.Four.B18Actual.FourFanGain.four M P whole s hb few four
  dsimp only [Fans.Four.B18Actual.FourFanGain.bonus] at B
  linarith only [A,B,two_receivers whole few different,receiver_limit back T whole hm hb few]

/-- At every four-step receiver, including the one with a cut inside it, an
empty unequal-fan shell is possible only at a junction of distinct deep sites. -/
theorem four_zero_is_port (hm : M.diagram.m=30) (hb : M.diagram.B=18) {s : Fin P.size}
    (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) (i : Fin 9)
    (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0) :
    paint 2 (shapeB back) (finRotate 9 i)≠paint 2 (shapeB back) i:=by
  intro ordinary
  let d:=paint 2 (shapeB back) i
  let r:=zeroRow back d
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have upper:=zero_total_upper back T whole hm hb i zero ordinary
  have lower:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  have localFee:=Fans.Four.B18Actual.FourFanGain.four M P whole s hb few four
  have wholeFee:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>Fans.Four.B18Actual.FourFanGain.positive M P whole j few)
    (Finset.mem_univ s)
  have c:=one_excess back d
  have safe : 0<(7.59+1/2+(∑v,power back r v):ℝ):=by
    have h : ((0:ℚ):ℝ)<((7.59+(1/2:ℚ)+(∑v,coefficients back (zeroRow back d) v):ℚ):ℝ):=by exact_mod_cast c.1
    dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have strict : (revised back d:ℝ)+1/20<
      (7.59+1/2+(∑v,power back r v))*(2*3.141592)-16*1.5968-2.63:=by
    have h : ((revised back d+1/20:ℚ):ℝ)<
        (((7.59+1/2+(∑v,coefficients back (zeroRow back d) v))*(2*3.141592)-16*1.5968-2.63:ℚ):ℝ):=by exact_mod_cast c.2
    dsimp only [power,r]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have pi:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) safe
  dsimp only [rimBill] at upper
  change _+_+(∑v,power back r v)*(2*Real.pi)≤(revised back d:ℝ) at upper
  linarith only [lower,upper,pi,strict,localFee,wholeFee]

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual
