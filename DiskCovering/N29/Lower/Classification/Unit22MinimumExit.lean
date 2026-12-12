module

public import DiskCovering.N29.Lower.Classification.Unit22FanBranch
public import DiskCovering.N29.Lower.B17.AngleWholeExit
public import DiskCovering.N29.Lower.B17.FarCycleExit
public import DiskCovering.N29.Lower.B17.Fan.RoleProbe

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.Unit22Placement
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}

theorem ordinary (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (i : ℕ) (hit : B17.B17Unit22.words[i]?=some T.word) (hr : B17.Valence.B17Unit22.ValenceBudget.Refit.remaining T.word i=true)
    (_valence : B17.Valence.B17Unit22.ValenceBudget.Sample.Required T.word (B17.B17Unit22.TipChain.scaled d T.label) i)
    (_angles : B17.B17Unit22.OuterStar.Signed T.word (B17.B17Unit22.TipChain.scaled d T.label))
    (_cost : B17.Fan.B17Unit22.FanCorners.remaining T.word (B17.B17Unit22.TipChain.scaled d T.label))
    (_circle : B17.B17Unit22.SecondMetric.required T.word d T.label r i) : False :=
  B17.B17Unit22.ValenceBudget.AngleRate.Whole.original T L coarse cap hit hr

theorem radial (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (i : ℕ) (_hit : B17.B17Unit22.words[i]?=some T.word)
    (hswitch : B17.Fan.B17Unit22.FanFine.isRadial T.word i=true) (face : B17.B17Unit22.MarkedLedger.Chart.Bisector.required T.word d T.label i) :
    False := B17.B17Unit22.FarCycle.original T L cap hswitch face

theorem excluded (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) :
    False := by
  classical
  obtain ⟨i,hi,hr⟩ := T.fan_remainder L coarse cap
  rcases hr with analytic | ⟨hit,out⟩
  · have reduced := B17.B17Unit22.ProviderProfile.original T L cap hi analytic
    have general := B17.B17Unit22.VariableRadius.original T L cap hi reduced
    have frontier := B17.B17Unit22.VariableRadius.FrontierLedger.original T L cap hi general
    have rods := B17.B17Unit22.VariableRadius.RodSweep.original T L cap hi frontier
    have bands := B17.B17Unit22.VariableRadius.RadialBox.OwnerSplit.original T L cap hi rods
    have propagated := B17.B17Unit22.VariableRadius.RadialBox.Propagation.original T L cap hi bands
    have central := B17.Valence.B17Unit22.ValenceBudget.Sample.original T L cap hi bands
    have priced := B17.Valence.B17Unit22.ValenceBudget.Paid.original T L coarse cap hi propagated central
    have reused := B17.Valence.B17Unit22.ValenceBudget.Reuse.original T L coarse cap hi priced
    have blended := B17.Valence.B17Unit22.ValenceBudget.Blend.original T L coarse cap hi reused
    have funded := B17.Valence.B17Unit22.ValenceBudget.Grid.original T L coarse cap hi blended
    have refitted := B17.Valence.B17Unit22.ValenceBudget.Refit.original T L coarse cap hi funded
    exact ordinary T L coarse cap i hi refitted central
      (B17.B17Unit22.OuterStar.signed_prices T L cap hi bands)
      (B17.Fan.B17Unit22.FanCorners.actual_remaining T L cap hi analytic)
      (B17.B17Unit22.SecondMetric.original T L L.count_le cap hi reduced)
  · exact radial T L cap i hi hit
      (B17.B17Unit22.MarkedLedger.Chart.Bisector.original T L cap hit <|
        B17.B17Unit22.MarkedLedger.Chart.certified hit <|
        B17.B17Unit22.MarkedLedger.Chart.actual_grid T L cap hit <|
        B17.B17Unit22.MarkedLedger.Chart.feasible_original T L cap hit
        (B17.B17Unit22.MarkedLedger.Chart.outside_samples T L coarse cap hit
          (B17.B17Unit22.MarkedLedger.original_face T L cap hit
            (B17.B17Unit22.RadialExtra.original_net T L cap hi hit out))))

end DiskCovering.N29.Lower.Classification.Unit22Placement
