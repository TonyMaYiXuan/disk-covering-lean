module

public import DiskCovering.N29.Lower.B17.MarkedChartData
meta import DiskCovering.N29.Lower.B17.MarkedChartData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

theorem sample_checks : samples.length=8 ∧ samples.all check=true ∧
    (samples.map (fun u => (u.role.val,u.oldMark,u.newMark))).Nodup := by native_decide

noncomputable section
def residual {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) :=
  let z := scaledSite d l
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d l a)≤E ∧ A<length (pairAt d l b) ∧
    ∃ j : Slot,ChartDomain w z a b j ∧ unpaid w z a b j ∧ ∀ u∈samples,¬fits w z a b j u

theorem outside_samples {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (hu : r≤(Root.cap:ℝ))
    {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true) (H : defect T.word d T.label) :
    residual T.word d T.label := by
  obtain ⟨a,b,ne,near,far,j,C,debt⟩ := original_domain T L coarse hu special H
  obtain ⟨row,mem,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,e,_⟩ := of_decide_eq_true match_
  have occ : roles T.word=true := e ▸ List.all_eq_true.mp original_roles row mem
  refine ⟨a,b,ne,near,far,j,C,debt,?_⟩
  intro u mem fits
  exact fund ne near occ C fits (List.all_eq_true.mp sample_checks.2.1 u mem) debt

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
