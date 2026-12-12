module

public import DiskCovering.N28.Lower.Candidate.ChordBoundsData
public import DiskCovering.N28.Lower.Candidate.Response
public import DiskCovering.Energy.Analytic.DirectResidual
public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! On the actual angle domain, sum each rod response by parts around the
anchor cycle. Subtracting a constant from the 16 antiderivative coefficients
does not change a closed-cycle sum. The median minimizes their total absolute
value. The finite witness only has to exhibit a choice with norm ≤119/100. -/
namespace DiskCovering.N28.Lower.Candidate.ChordBudget
open Root (rootLowerQ rootUpperQ radius_bracket radius_pos)
open DiskCovering.Energy.Analytic (weightedRodLength_pos_of_variance_gap)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Energy.Harmonic (harmonic_variance_lower_bound targetVarianceGap)
open scoped BigOperators
open DiskCovering.N28.Lower.Candidate.Response DiskCovering.Energy.Harmonic.DirichletResponse DiskCovering.Energy.Analytic.DirectResidual

noncomputable section

def anchorsAt (θ : Fin 16 → ℝ) (j : Fin 16) : Point := (Real.cos (θ j),Real.sin (θ j))
def cap : ℝ := 455374341/10^9

private theorem vector_by_parts (e : Fin 113) (q : Fin 16 → Point) :
    combination (fun j => (diff e j : ℝ)) q =
      combination (fun j => (flowQ e j : ℝ)) (fun j => vsub (q j) (q (finRotate 16 j))) := by
  have hs (f : Fin 16 → ℝ) : (∑ j, (diff e j : ℝ)*f j) =
      ∑ j, (flowQ e j : ℝ)*(f j - f (finRotate 16 j)) := by
    have hp : (∑ j, (flowQ e ((finRotate 16).symm j) : ℝ)*f j) =
        ∑ j, (flowQ e j : ℝ)*f (finRotate 16 j) := by
      simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp (finRotate 16).symm
        (fun j => (flowQ e j : ℝ)*f (finRotate 16 j))
    simp_rw [(transport_table e).1,Rat.cast_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
    rw [hp]
  exact Prod.ext (hs fun j => (q j).1) (hs fun j => (q j).2)

def proposal (q : Fin 16 → Point) (v : Fin 71) := combination (fun j => (fullQ v j : ℝ)) q

private theorem proposed_rod (q : Fin 16 → Point) (e : Fin 113)
    (hc : ∀ j, length (vsub (q j) (q (finRotate 16 j))) ≤ cap) :
    length (vsub (proposal q (rods e).1) (proposal q (rods e).2)) ≤ (119/100)*cap := by
  have he : vsub (proposal q (rods e).1) (proposal q (rods e).2) =
      combination (fun j => (diff e j : ℝ)) q := by
    apply Prod.ext <;> simp [proposal,combination,diff,vsub,sub_mul,Finset.sum_sub_distrib]
  rw [he,vector_by_parts]
  refine (combination_length _ _).trans ?_
  have hh : (∑ j, |(flowQ e j : ℝ)|) ≤ 119/100 := by
    have hcast : (((∑ j, |flowQ e j| : ℚ) : ℝ)) ≤ ((119/100 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (transport_table e).2
    push_cast at hcast
    exact hcast
  calc
    _ ≤ ∑ j, |(flowQ e j : ℝ)| * cap := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
    _ = (∑ j, |(flowQ e j : ℝ)|) * cap := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by norm_num [cap])

theorem full_error (v : Fin 71) :
    (∑ j, |fullResponse exactMatrix (DiskCovering.N28.Lower.Candidate.Response.index v) j-(fullQ v j : ℝ)|) ≤ 2/10^22 := by
  by_cases hv : v.val < 55
  · let i : Fin 55 := ⟨v.val,hv⟩
    have he : DiskCovering.N28.Lower.Candidate.Response.index v = Fin.natAdd 16 i := by apply Fin.ext; simp [DiskCovering.N28.Lower.Candidate.Response.index,i,hv]
    rw [he]
    have h := (Exact.Matrix.HarmonicResponse.row_sum_le (exactMatrix-responseQ.map ((↑):ℚ → ℝ)) i).trans dyadic_error
    simpa only [fullResponse,Fin.addCases_right,fullQ,dite_eq_left hv,Matrix.sub_apply,Matrix.map_apply,i] using h
  · let i : Fin 16 := ⟨v.val-55,by omega⟩
    have he : DiskCovering.N28.Lower.Candidate.Response.index v = Fin.castAdd 55 i := by apply Fin.ext; simp [DiskCovering.N28.Lower.Candidate.Response.index,i,hv]
    rw [he]
    have hh j : (i = j) ↔ v.val = 55+j.val := by
      rw [Fin.ext_iff]; change v.val-55=j.val ↔ _; omega
    have hz (j : Fin 16) :
        fullResponse exactMatrix (Fin.castAdd 55 i) j = (fullQ v j : ℝ) := by
      by_cases hj : v.val = 55+j.val <;> simp [fullResponse,fullQ,hv,hh,hj]
    norm_num [hz]

private theorem node_close (θ : Fin 16 → ℝ) (v : Fin 71) :
    length (vsub (harmonicNodes θ v) (proposal (anchorsAt θ) v)) ≤ 2/10^22 := by
  have hunit (j : Fin 16) : length (anchorsAt θ j) ≤ 1 := by
    have hh := length_sq (anchorsAt θ j)
    rw [show sqNorm (anchorsAt θ j) = 1 from Real.cos_sq_add_sin_sq _] at hh
    nlinarith only [hh, length_nonneg (anchorsAt θ j)]
  have he : vsub (harmonicNodes θ v) (proposal (anchorsAt θ) v) =
      combination (fun j => fullResponse exactMatrix (DiskCovering.N28.Lower.Candidate.Response.index v) j-(fullQ v j : ℝ)) (anchorsAt θ) := by
    apply Prod.ext <;> simp [harmonicNodes,realization,proposal,combination,
      anchorsAt,vsub,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  exact (combination_residual_bound _ _ hunit).trans (full_error v)

theorem harmonic_rod (θ : Fin 16 → ℝ) (e : Fin 113)
    (hc : ∀ j, length (vsub (anchorsAt θ j) (anchorsAt θ (finRotate 16 j))) ≤ cap) :
    length (vsub (harmonicNodes θ (rods e).1) (harmonicNodes θ (rods e).2)) ≤ 11/20 := by
  let a := (rods e).1
  let b := (rods e).2
  let q := anchorsAt θ
  have ht := length_vsub_triangle (harmonicNodes θ a) (proposal q a) (harmonicNodes θ b)
  have hu := length_vsub_triangle (proposal q a) (proposal q b) (harmonicNodes θ b)
  have hb := node_close θ b
  rw [length_vsub_swap] at hb
  have ha := node_close θ a
  have hp := proposed_rod q e hc
  change length (vsub (proposal q a) (proposal q b)) ≤ _ at hp
  change length (vsub (harmonicNodes θ a) (harmonicNodes θ b)) ≤ _
  norm_num [cap] at hp
  linarith only [ht,hu,hb,ha,hp]

/-- Sufficient cyclic chord condition for real unwrapped owner gaps,
including the last-to-first gap where the angle lifts differ by 2π. -/
theorem chords_of_gaps (θ g : Fin 16 → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ cap)
    (hcycle : ∀ j, anchorsAt θ (finRotate 16 j) =
      (Real.cos (θ j+g j), Real.sin (θ j+g j))) :
    ∀ j, length (vsub (anchorsAt θ j) (anchorsAt θ (finRotate 16 j))) ≤ cap := by
  intro j
  have hj := (hg j).2
  have hπ : g j ≤ Real.pi := by
    have hp := Real.pi_gt_three
    norm_num [cap] at hj
    linarith
  rw [hcycle j]
  have h : length (vsub (anchorsAt θ j) (Real.cos (θ j+g j),Real.sin (θ j+g j))) =
      2*Real.sin (g j/2) := by
    simpa [anchorsAt,Geometry.Wheel.RelativeBoundaryAngle.unitPoint,Geometry.Wheel.PolarChordDistance.polarPoint] using
      Geometry.Circle.CircleTriangleSine.unit_chord_length (Q:=θ j) (hg j).1 hπ
  rw [h]
  have hsin := Real.sin_le (show 0 ≤ g j / 2 by linarith [(hg j).1])
  linarith

theorem harmonic_penalty (θ : Fin 16 → ℝ) (e : Fin 113)
    (hc : ∀ j, length (vsub (anchorsAt θ j) (anchorsAt θ (finRotate 16 j))) ≤ cap) :
    (2/25 : ℝ) * (length (vsub (harmonicNodes θ (rods e).1)
      (harmonicNodes θ (rods e).2)) + radius)^2 ≤ radius^2 := by
  have hlo : (9/40 : ℝ) ≤ radius := by
    have hh := radius_bracket.1
    norm_num [rootLowerQ] at hh
    linarith
  have hhi : radius ≤ (113/500 : ℝ) := by
    have hh := radius_bracket.2
    norm_num [rootUpperQ] at hh
    linarith
  have hr := harmonic_rod θ e hc
  have hx := length_nonneg (vsub (harmonicNodes θ (rods e).1) (harmonicNodes θ (rods e).2))
  have h0 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9/40) hlo
  have h1 := mul_self_le_mul_self (add_nonneg hx radius_pos.le)
    (add_le_add hr hhi)
  nlinarith only [h0,h1]

theorem lower_of_variance (z : Fin 71 → Point) (θ : Fin 16 → ℝ) (ρ : ℝ)
    (hanchors : ∀ v ∈ boundaryNodes, harmonicNodes θ v = z v)
    (hc : ∀ j, length (vsub (anchorsAt θ j) (anchorsAt θ (finRotate 16 j))) ≤ cap)
    (hvariance : 0 ≤ targetVarianceGap rods criticalWeight (harmonicNodes θ) radius (2/25))
    (hrods : ∀ e, length (vsub (z (rods e).1) (z (rods e).2)) ≤ ρ) : radius ≤ ρ :=
  harmonic_variance_lower_bound rods criticalWeight (harmonicNodes θ) z boundaryNodes radius_pos
    (fun e => (weight_positive e).le) weight_sum hanchors (free_balance θ)
    (fun e => harmonic_penalty θ e hc) hvariance
    (weightedRodLength_pos_of_variance_gap rods criticalWeight _ radius_pos (by norm_num)
      weight_positive weight_sum hvariance) hrods

end
end DiskCovering.N28.Lower.Candidate.ChordBudget
