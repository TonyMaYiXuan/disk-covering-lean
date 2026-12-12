module

public import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
public import DiskCovering.N30.Lower.Candidate.TopologyData
meta import DiskCovering.Energy.Harmonic.TargetVarianceAnalysis
meta import DiskCovering.N30.Lower.Candidate.TopologyData

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate
open Energy.Harmonic (harmonic_flow_upper harmonic_variance_lower_bound targetVarianceGap target_variance_flow_gap weightedRodLength weightedRodLength_pos_of_targetVarianceGap)
open Energy.Graph (divergence weightedForce)
open Geometry.Basic (length length_nonneg vsub)

open scoped BigOperators

abbrev Rod := Fin 104
abbrev Node := Fin 70

theorem rodRange : ∀ e : Rod, let p := rods.getD e.val (70,70)
    p.1 < 30 ∧ 30 ≤ p.2 ∧ p.2 < 70 := by native_decide

def rod (e : Rod) : Node × Node :=
  let p := rods.getD e.val (70,70)
  (⟨p.1, Nat.lt_trans (rodRange e).1 (by decide)⟩, ⟨p.2, (rodRange e).2.2⟩)

def anchors : Finset Node := Finset.univ.filter (fun v => 54 ≤ v.val)

theorem rod_ratio {x r : ℝ} (_hx : 0 ≤ x) (hr : 0 < r) (hu : x^2 ≤ 5/2*r^2) :
    x ≤ 19/12*r := by
  by_contra! h
  have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ 19/12*r) h
  nlinarith only [hu,hsq,sq_nonneg r]

theorem variance_coefficient {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (hu : x^2 ≤ 5/2*r^2) :
    (3/20)*(x+r)^2 ≤ r^2 := by
  have hl := mul_le_mul_of_nonneg_right (rod_ratio hx hr hu) hr.le
  nlinarith only [hu, hl]

/-- The uniform Hessian lower bound supplies `hgap` after integration from the KKT root.
All rod lengths here use the single original 70-node network; test and actual free
vertices may have different positions. -/
theorem stability (w : Rod → ℝ) (a z : Node → Point) {r ρ delta : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ delta) (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1)
    (hang : ∀ v ∈ anchors, a v = z v)
    (hfree : ∀ v ∉ anchors, divergence (fun e => (rod e).1) (fun e => (rod e).2)
      (weightedForce rod w a) v = (0,0))
    (hbox : ∀ e, (length (vsub (a (rod e).1) (a (rod e).2)))^2 ≤ 5/2*r^2)
    (hgap : delta/12000 ≤ targetVarianceGap rod w a r (3/20))
    (hactual : ∀ e, length (vsub (z (rod e).1) (z (rod e).2)) ≤ ρ) :
    r + delta/(48000*r) ≤ ρ := by
  have hc e := variance_coefficient (length_nonneg _) hr (hbox e)
  have hflow := harmonic_flow_upper rod w a z anchors hw hang hfree hactual
  have hvar := target_variance_flow_gap rod w a hr hw hsum hc
  have hzero : 0 ≤ targetVarianceGap rod w a r (3/20) := by linarith
  have hpos := weightedRodLength_pos_of_targetVarianceGap rod w a hr (by norm_num : (3/20 : ℝ) < 1)
    hw hsum hzero
  have hle := harmonic_variance_lower_bound rod w a z anchors hr hw hsum hang hfree hc hzero hpos hactual
  have hweight : weightedRodLength rod w a ≤ 2*r := by
    unfold weightedRodLength
    calc
      _ ≤ ∑ e, w e * (2*r) := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (hw e)
        have h := rod_ratio (length_nonneg _) hr (hbox e)
        linarith
      _ = 2*r := by rw [← Finset.sum_mul, hsum, one_mul]
  have hprod := mul_le_mul_of_nonneg_left hweight (sub_nonneg.mpr hle)
  apply (le_sub_iff_add_le').mp
  apply (div_le_iff₀ (by positivity : 0 < 48000*r)).mpr
  nlinarith only [hprod, hflow, hvar, hgap]

end DiskCovering.N30.Lower.Candidate
