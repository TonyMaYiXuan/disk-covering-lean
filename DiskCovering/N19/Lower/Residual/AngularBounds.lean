module

public import DiskCovering.N19.Lower.Residual.AngularBoundsData
public import DiskCovering.N19.Lower.Energy.Scalar.B14Anchors
public import DiskCovering.N19.Lower.Classification.HexagonTurns
public import DiskCovering.N19.Lower.Energy.Scalar.Foundation
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
The half-hexagon parameter domain follows from the actual six owner arcs.
Any three distinct edges have total positive turn in (77/200,123/200).
The only numerical anchor is the same-radius F(527/15000), checked by a
small rational DAG.  The original 19 labels and radius are unchanged.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.AngularBounds

open Classification.Model Classification.HexagonTurns
open DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
open scoped BigOperators
noncomputable section

theorem F_anchor : F (527 / 15000) ≤ 204949 / 1000000 := by
  have hratio := DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData.r14.2
  rw [DiskCovering.N19.Lower.Energy.Scalar.B14Anchors.v14_eq] at hratio
  have hs := DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData.sinUpper_contains.1
  norm_num [DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData.b14] at hratio
  norm_num at hs
  have hinv : 1 / (T (527 / 15000) - 1) ≤
      Real.sin (Real.pi * (204949 / 1000000)) := by
    simp only [one_div]
    linarith
  have h := Real.arcsin_le_arcsin hinv
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi * (204949 / 1000000))
    (by nlinarith [Real.pi_pos] :
      Real.pi * (204949 / 1000000) ≤ Real.pi / 2)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith)

theorem cos_lower_angle : Real.cos (2 * Real.pi * (77 / 200)) < -3 / 4 := by
  have h := DiskCovering.N19.Lower.Residual.Hexagon.AngularBoundsData.cosLowerAngle_contains.2
  have he : (2 : ℝ) * Real.pi * (77 / 200) = Real.pi * (77 / 100) := by ring
  rw [he]
  norm_num at h
  linarith

theorem sum_three_F {ρ : ℝ} (raw : RawCircle ρ) (hhex : HexagonFamily raw)
    (s : Finset (Fin raw.k)) (hs : s.card = 3) :
    (∑ j ∈ s, F (raw.arc (raw.supportOwner j))) < 123 / 200 := by
  classical
  let a : Fin raw.k → ℝ := fun j => raw.arc (raw.supportOwner j)
  let mean : ℝ := (∑ j ∈ s, a j) / 3
  have hsum0 : 0 ≤ ∑ j ∈ s, a j :=
    Finset.sum_nonneg (fun j _ => (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _).1)
  have hsumA : (∑ j ∈ s, a j) ≤ 3 * A := by
    have h := Finset.sum_le_sum (s := s) (fun j _ => (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw
      (raw.supportOwner j)).2)
    simpa only [Finset.sum_const, hs, nsmul_eq_mul, Nat.cast_ofNat] using h
  have hmean : mean ∈ Set.Icc 0 A := ⟨by dsimp [mean]; linarith,
    by dsimp [mean]; linarith⟩
  have hinj := DiskCovering.N19.Lower.Energy.Scalar.B14Finite.owner_injective raw (hhex.2.2.2.trans hhex.2.2.1.symm)
  have hcard : (s.image raw.supportOwner).card = 3 :=
    (Finset.card_image_of_injective s hinj).trans hs
  have harc := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw (s.image raw.supportOwner)
    (by rw [hcard, hhex.1]; norm_num)
  rw [Finset.sum_image hinj.injOn, hcard, hhex.1] at harc
  have hanchor : (527 / 15000 : ℝ) ≤ mean := by
    have hA := DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual.A_precise
    dsimp [mean, a]
    norm_num at harc
    linarith
  have ha : (527 / 15000 : ℝ) ∈ Set.Icc 0 A :=
    ⟨by norm_num, hanchor.trans hmean.2⟩
  have hj := DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual.F_concave.le_map_sum
    (t := s) (w := fun _ : Fin raw.k => (1 / 3 : ℝ)) (p := a)
    (fun _ _ => by norm_num)
    (by simp only [Finset.sum_const, hs, nsmul_eq_mul]; norm_num)
    (fun j _ => DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _)
  have harg : (∑ j ∈ s, (1 / 3 : ℝ) • a j) = mean := by
    simp only [smul_eq_mul, ← Finset.mul_sum, mean]
    ring
  rw [harg] at hj
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have hf := DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual.F_antitone ha hmean hanchor
  have hv := F_anchor
  change (∑ j ∈ s, F (a j)) < 123 / 200
  linarith

theorem sum_three_lt {ρ : ℝ} (raw : RawCircle ρ) (hhex : HexagonFamily raw)
    (s : Finset (Fin raw.k)) (hs : s.card = 3) :
    (∑ j ∈ s, signedEdge raw j) < 123 / 200 := by
  exact (Finset.sum_le_sum (s := s) (fun j _ => signedEdge_le_F raw j)).trans_lt
    (sum_three_F raw hhex s hs)

theorem sum_three_mem {ρ : ℝ} (raw : RawCircle ρ) (hhex : HexagonFamily raw)
    (s : Finset (Fin raw.k)) (hs : s.card = 3) :
    (∑ j ∈ s, signedEdge raw j) ∈ Set.Ioo (77 / 200 : ℝ) (123 / 200) := by
  classical
  refine ⟨?_, sum_three_lt raw hhex s hs⟩
  let rest : Finset (Fin raw.k) := Finset.univ \ s
  have hrest : rest.card = 3 := by
    dsimp only [rest]
    simp [Finset.card_sdiff, hhex.2.2.1, hs]
  have hr := sum_three_lt raw hhex rest hrest
  have he : (∑ j ∈ rest, signedEdge raw j) +
      (∑ j ∈ s, signedEdge raw j) = 1 := by
    dsimp only [rest]
    rw [Finset.sum_sdiff (Finset.subset_univ s)]
    rw [sum_signedEdge, winding_one DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual raw hhex.2.2.1]
    norm_num
  linarith

theorem edge_lt_dmax {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j < 43 / 200 := by
  have h := signedEdge_lt DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual raw j
  linarith

theorem radial_lower {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    121 / 200 < DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycleRadius raw j := by
  have hmono := DiskCovering.N19.Lower.Energy.Scalar.TriangleProfiles.T_monotone
    ⟨le_rfl, DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_pos.le⟩
    (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j))
    (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw (raw.supportOwner j)).1
  rw [DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_zero] at hmono
  have hs : (721 / 200 : ℝ) < Real.sqrt 13 := by
    nlinarith [Real.sqrt_nonneg (13 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  linarith [DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycle_physical raw j]

/-- The shared three-step diagonal is a true unit-rod chord.  Its angular
range forces both original normalized radii into the certificate root. -/
theorem radii_upper {r s d : ℝ} (hr : 121 / 200 < r) (hs : 121 / 200 < s)
    (hd : d ∈ Set.Icc (77 / 200 : ℝ) (123 / 200))
    (hchord : r^2 + s^2 - 2*r*s*Real.cos (2*Real.pi*d) ≤ 4) :
    r < 151 / 100 ∧ s < 151 / 100 := by
  have hc : Real.cos (2*Real.pi*d) < -3 / 4 := by
    by_cases hhalf : d ≤ 1 / 2
    · have hm := Real.cos_le_cos_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos] : 0 ≤ 2*Real.pi*(77/200))
        (by nlinarith [Real.pi_pos] : 2*Real.pi*d ≤ Real.pi)
        (mul_le_mul_of_nonneg_left hd.1 (by positivity : 0 ≤ 2 * Real.pi))
      exact hm.trans_lt cos_lower_angle
    · have hd' : (77 / 200 : ℝ) ≤ 1-d := by linarith [hd.2]
      have hm := Real.cos_le_cos_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos] : 0 ≤ 2*Real.pi*(77/200))
        (by nlinarith [Real.pi_pos] : 2*Real.pi*(1-d) ≤ Real.pi)
        (by nlinarith [Real.pi_pos] : 2*Real.pi*(77/200) ≤ 2*Real.pi*(1-d))
      have he : Real.cos (2*Real.pi*(1-d)) = Real.cos (2*Real.pi*d) := by
        rw [show 2*Real.pi*(1-d) = -(2*Real.pi*d) + 2*Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_neg]
      rw [he] at hm
      exact hm.trans_lt cos_lower_angle
  have hp : 0 < r*s := mul_pos (by linarith) (by linarith)
  have hl : r^2+s^2+(3/2)*r*s < 4 := by
    nlinarith [mul_pos hp (show 0 < -3/4-Real.cos (2*Real.pi*d) by linarith)]
  constructor
  · by_contra h
    have hr' : 151/100 ≤ r := le_of_not_gt h
    have hprod : (151/100 : ℝ)*(121/200) ≤ r*s :=
      mul_le_mul hr' hs.le (by norm_num) (by linarith)
    have hr2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 151/100)
      (by linarith : 0 ≤ r)).mpr hr'
    have hs2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 121/200)
      (by linarith : 0 ≤ s)).mpr hs.le
    nlinarith
  · by_contra h
    have hs' : 151/100 ≤ s := le_of_not_gt h
    have hprod : (121/200 : ℝ)*(151/100) ≤ r*s :=
      mul_le_mul hr.le hs' (by norm_num) (by linarith)
    have hr2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 121/200)
      (by linarith : 0 ≤ r)).mpr hr.le
    have hs2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 151/100)
      (by linarith : 0 ≤ s)).mpr hs'
    nlinarith

end
end DiskCovering.N19.Lower.Residual.Hexagon.AngularBounds
