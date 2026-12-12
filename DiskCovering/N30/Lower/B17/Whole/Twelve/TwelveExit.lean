module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses
public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePayments

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveExit

open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.OneDeep DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSpokes DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup
open scoped BigOperators Classical
noncomputable section

private theorem price {g nn ee mixed : ℕ} (degree : g≤9) (runs : g+2*ee≤12)
    (first : nn+12=2*g+ee) (second : mixed+2*g+2*ee=24) :
    1885*nn+1900*ee+1850*mixed+17*2203≤59961 := by
  have bound : ee≤6 := by omega
  interval_cases ee <;> omega

/-- The largest row on the enlarged support domain has eight spokes and two EE edges. -/
theorem mass_gap {g nn ee mixed : ℕ} (degree : g≤9) (runs : g+2*ee≤12)
    (first : nn+12=2*g+ee) (second : mixed+2*g+2*ee=24) :
    (377/2000:ℝ)*nn+(19/100:ℝ)*ee+(37/200:ℝ)*mixed+17*(2203/10000:ℝ)+1/100 <
      (1912107/1000000:ℝ)*Real.pi := by
  have cap : 1885*(nn:ℝ)+1900*(ee:ℝ)+1850*(mixed:ℝ)+17*2203≤59961 := by
    exact_mod_cast price degree runs first second
  linarith only [cap,Real.pi_gt_d6]

/-- The full twelve-shell, one-deep original model, with arbitrary original ears and owner order. -/
theorem excluded {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=12)
    (whole : originalBlock M.root=M.diagram.interiorSites) (shape : Classification.OriginalShape.Shape M P) : False := by
  obtain ⟨z,single,counts,width,window⟩:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger.physical M P hm hb whole shape hk
  dsimp only at counts
  obtain ⟨five,upper,_,first,second⟩:=counts
  let A:=labels M P hk z
  have matched : A.card=(neighbors M.diagram.center z).card:=labels_card M P hk whole single
  have large : 5≤A.card:=matched.symm ▸ five
  have ⟨short,global⟩:=short_of_chain A large (fromModel M P hk single hm hb whole)
  have extras : (ee A).card=OneDeep.EdgeGroups.total M.diagram P z .exterior:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.actual_ee M P hk z
  rw [matched,extras] at global
  have lower:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.lower M P whole shape (by omega) single window
    (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta_range M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q_range M P z)
  have deep : z∈deepSites M.diagram.center := by rw [single];simp
  have each (o : Fin M.diagram.B) :
      DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
    by_cases non : (B16.OneDeep.edges M.diagram P o).Nonempty
    · let S:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.held M P hk o
      have eq : S.card=(B16.OneDeep.edges M.diagram P o).card:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.actual_size M P hk o
      have pos : 0<S.card:=eq.symm ▸ Finset.card_pos.mpr non
      have small : S.card≤4:=eq.symm ▸ width o
      have ok:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.eligible A S (Finset.card_pos.mp pos) small
        (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.actual_interval M P hk hm hb whole o) short (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.actual_four M P hk deep o)
      rw [show DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.cls A S=physical M P z o from DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveClasses.actual_class M P hk z o] at ok
      exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePayments.pay M P single o ok
    · exact DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.empty_owner M P z o (Finset.not_nonempty_iff_eq_empty.mp non)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun o _=>each o)
  rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.pooled M P hb z] at sum
  have limit:=mass_gap upper global first second
  linarith only [lower,sum,limit]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveExit
