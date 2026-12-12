module

public import DiskCovering.N27.Lower.Residual.PhaseBatch
public import DiskCovering.N27.Lower.Residual.MomentPhaseBatch
public import DiskCovering.Exact.Interval.GapAngleBox

@[expose] public section

/-! The actual deficit vector is built from the SAME normalized frame as
the source anchors. Closed cap bounds, positive mass and normalization are
proved here. A numerical reference circle is not an additional actual
configuration. -/
namespace DiskCovering.N27.Lower.Residual.DeficitPhaseBatch
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.PhaseLeaf DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry

def budgetBounds (B : ℕ) (cap : ℚ) : DiskCovering.Exact.Interval.Bounds :=
  ⟨(B : ℚ)*cap-2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi,
    (B : ℚ)*cap-2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.lo⟩

def check (B : ℕ) (cap normalizedCap : ℚ) : Bool := decide
  (0 ≤ cap ∧ 0 ≤ normalizedCap ∧
    2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi*DiskCovering.N27.Lower.Residual.PathDomain.gapCap ≤ cap ∧
    0 < (budgetBounds B cap).lo ∧
    cap ≤ normalizedCap*(budgetBounds B cap).lo)

noncomputable section

def gap {B : ℕ} (turn : Fin B → ℝ) (i : Fin B) : ℝ :=
  2*Real.pi*DiskCovering.N27.Lower.Residual.PhaseFrame.gaps turn i
def budget (B : ℕ) (cap : ℚ) : ℝ := (B : ℝ)*(cap : ℝ)-2*Real.pi
def deficit {B : ℕ} (cap : ℚ) (turn : Fin B → ℝ) (i : Fin B) : ℝ :=
  (cap : ℝ)-gap turn i
def normalized {B : ℕ} (cap : ℚ) (turn : Fin B → ℝ) (i : Fin B) : ℝ :=
  deficit cap turn i/budget B cap

def Domain {B : ℕ} (cap : ℚ) (g : Fin B → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ (cap : ℝ)) ∧ ∑ i, g i = 2*Real.pi

def angle {B : ℕ} (g : Fin B → ℝ) (i : Fin B) : ℝ :=
  DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g 0 i.val

theorem angle_gap {n : ℕ} (turn : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    angle (gap turn) i = 2*Real.pi*(turn i-turn 0) := by
  have hsum : angle (gap turn) i = 2*Real.pi*DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt (DiskCovering.N27.Lower.Residual.PhaseFrame.gaps turn) i.val := by
    unfold angle DiskCovering.Exact.Interval.GapAngleBox.segmentSumR DiskCovering.N27.Lower.Residual.PhaseFrame.prefixAt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (if 0 ≤ k.val ∧ k.val < i.val then gap turn k else 0) = _
    by_cases hk : k.val < i.val <;> simp [hk, gap]
  rw [hsum, DiskCovering.N27.Lower.Residual.PhaseFrame.prefix_gaps]

theorem angle_gap_turns {n : ℕ} (x : DiskCovering.N27.Lower.Residual.PhaseLeaf.RVec n) (i : Fin (n+1)) :
    angle (gap (DiskCovering.N27.Lower.Residual.SourcePhysical.turns x)) i = 2*Real.pi*DiskCovering.N27.Lower.Residual.SourcePhysical.turns x i := by
  rw [angle_gap]
  simp only [DiskCovering.N27.Lower.Residual.SourcePhysical.turns, Fin.cases_zero, sub_zero]

theorem angles_sub {B : ℕ} (g : Fin B → ℝ) {i j : Fin B} (hij : i < j) :
    angle g j-angle g i = DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g i.val j.val := by
  unfold angle DiskCovering.Exact.Interval.GapAngleBox.segmentSumR
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (if 0 ≤ k.val ∧ k.val < j.val then g k else 0)-
      (if 0 ≤ k.val ∧ k.val < i.val then g k else 0) =
    (if i.val ≤ k.val ∧ k.val < j.val then g k else 0)
  have hij' : i.val < j.val := hij
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := lt_trans hi hij'
    have hn : ¬ i.val ≤ k.val := by omega
    simp [hi, hj, hn]
  · by_cases hj : k.val < j.val
    · have hik : i.val ≤ k.val := by omega
      simp [hi, hj, hik]
    · simp [hi, hj]

theorem gap_sum {n : ℕ} (hn : 0 < n) (turn : Fin (n+1) → ℝ) :
    ∑ i, gap turn i = 2*Real.pi := by
  simp only [gap, ← Finset.mul_sum, DiskCovering.N27.Lower.Residual.PhaseFrame.gaps_sum hn, mul_one]

theorem budget_contains (B : ℕ) (cap : ℚ) :
    DiskCovering.Exact.Interval.Contains (budgetBounds B cap) (budget B cap) := by
  have hp := DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains
  constructor <;> dsimp [budgetBounds, budget, DiskCovering.Exact.Interval.Contains] at * <;>
    push_cast <;> linarith

theorem check_sound {n : ℕ} (hn : 0 < n) (cap H : ℚ)
    (hc : check (n+1) cap H = true) (turn : Fin (n+1) → ℝ)
    (hturn : SourcePathDomain.Cyclic.Domain turn) :
    Domain cap (gap turn) ∧ 0 < budget (n+1) cap ∧
    (∀ i, 0 ≤ normalized cap turn i ∧ normalized cap turn i ≤ (H : ℝ)) ∧
    (∑ i, normalized cap turn i = 1) := by
  have hv : 0 ≤ cap ∧ 0 ≤ H ∧
      2*DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi*DiskCovering.N27.Lower.Residual.PathDomain.gapCap ≤ cap ∧
      0 < (budgetBounds (n+1) cap).lo ∧
      cap ≤ H*(budgetBounds (n+1) cap).lo := of_decide_eq_true hc
  have hpi := DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains
  have hgapCap : (0 : ℝ) ≤ DiskCovering.N27.Lower.Residual.PathDomain.gapCap := by norm_num [DiskCovering.N27.Lower.Residual.PathDomain.gapCap, DiskCovering.N27.Lower.Residual.PathDomain.scale]
  have hcapBound : 2*Real.pi*(DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ (cap : ℝ) := by
    have hf : (2 : ℝ)*(DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds.hi : ℝ)*(DiskCovering.N27.Lower.Residual.PathDomain.gapCap : ℝ) ≤ cap := by
      exact_mod_cast hv.2.2.1
    have hp := mul_le_mul_of_nonneg_right hpi.2 hgapCap
    linarith
  have hg (i : Fin (n+1)) : 0 ≤ gap turn i ∧ gap turn i ≤ (cap : ℝ) := by
    refine ⟨mul_nonneg (by positivity) (hturn i).1, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hturn i).2 (by positivity : (0 : ℝ) ≤ 2*Real.pi)).trans hcapBound
  have hD : 0 < budget (n+1) cap :=
    (Rat.cast_pos.mpr hv.2.2.2.1).trans_le (budget_contains (n+1) cap).1
  have hHR : (0 : ℝ) ≤ H := Rat.cast_nonneg.mpr hv.2.1
  have hcapD : (cap : ℝ) ≤ (H : ℝ)*budget (n+1) cap := by
    have hfirst : (cap : ℝ) ≤ (H : ℝ)*((budgetBounds (n+1) cap).lo : ℝ) := by
      exact_mod_cast hv.2.2.2.2
    exact hfirst.trans (mul_le_mul_of_nonneg_left (budget_contains (n+1) cap).1 hHR)
  have hy (i : Fin (n+1)) : 0 ≤ normalized cap turn i ∧ normalized cap turn i ≤ (H : ℝ) := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hg i).2) hD.le
    · apply (div_le_iff₀ hD).2
      change (cap : ℝ)-gap turn i ≤ (H : ℝ)*budget (n+1) cap
      exact (sub_le_self _ (hg i).1).trans hcapD
  have hsum : (∑ i, deficit cap turn i) = budget (n+1) cap := by
    simp only [deficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, gap_sum hn, budget]
  have hmass : ∑ i, normalized cap turn i = 1 := by
    simp only [normalized, ← Finset.sum_div, hsum, div_self (ne_of_gt hD)]
  exact ⟨⟨hg, gap_sum hn turn⟩, hD, hy, hmass⟩

/-- This establishes the non-path part of every actual moment domain.
Only positive-price segment paths remain for the path-moment family. -/
theorem framed_normalized {n : ℕ} (hn : 0 < n) (cap H : ℚ)
    (hc : check (n+1) cap H = true) {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count=n+1) (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1))
    (checkedFrame : frame.check=true) :
    let turn := DiskCovering.N27.Lower.Residual.SourcePhysical.turns (CompetitorGeometry.FramedIncidence.coordinates C hcount frame)
    Domain cap (gap turn) ∧ 0 < budget (n+1) cap ∧
    (∀ i, 0 ≤ normalized cap turn i ∧ normalized cap turn i ≤ (H : ℝ)) ∧
    (∑ i, normalized cap turn i = 1) := by
  exact check_sound hn cap H hc _
    (CompetitorGeometry.FramedIncidence.normalizedDomain (C:=C) (hcount:=hcount) checkedFrame)




end
end DiskCovering.N27.Lower.Residual.DeficitPhaseBatch
