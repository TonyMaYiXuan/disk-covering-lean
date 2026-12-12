module

public import DiskCovering.N11.Lower.Residual.Geometry
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Simplex.QuarticSimplex
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
The actual old OrderedDomain uses Fin 10 even for B=9.  This adapter uses
only Fin B and never constrains, sums, or evaluates the unused tenth angle.
It supplies the telescoping and phase identities needed by both new
residual envelopes.
-/

namespace DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed.OrderedGap11

open scoped BigOperators
open DiskCovering.N11.Lower.Residual.ResidualGeometry
noncomputable section

variable (data : CaseData) (hB : data.boundaryCount ≤ 10) (θ : Angle)

def index (i : Fin data.boundaryCount) : Fin 10 := i.castLE hB

def angle (i : Fin data.boundaryCount) : ℝ := θ (index data hB i)

/-- The endpoint at B is 2π, including the B=9 case. -/
def angleLine (n : ℕ) : ℝ :=
  if h : n < data.boundaryCount then θ ⟨n, lt_of_lt_of_le h hB⟩ else 2*Real.pi

def gaps (i : Fin data.boundaryCount) : ℝ := gap data θ (index data hB i)

theorem angleLine_index (i : Fin data.boundaryCount) :
    angleLine data hB θ i.val = angle data hB θ i := by
  simp [angleLine, angle, index, i.isLt]
  congr 1

theorem gaps_eq_difference (i : Fin data.boundaryCount) :
    gaps data hB θ i =
      angleLine data hB θ (i.val+1)-angleLine data hB θ i.val := by
  by_cases hi : i.val+1 < data.boundaryCount
  · have hi10 : i.val+1 < 10 := lt_of_lt_of_le hi hB
    simp [gaps, gap, angleAt, angleLine, index, i.isLt, hi, hi10]
    congr 1
  · simp [gaps, gap, angleLine, index, i.isLt, hi]
    congr 1

theorem gaps_bounds (hθ : OrderedDomain data θ)
    (i : Fin data.boundaryCount) :
    0 ≤ gaps data hB θ i ∧ gaps data hB θ i ≤ (Energy.Analytic.GapSimplex.gapCap : ℝ) := by
  simpa [gaps, Energy.Analytic.GapSimplex.gapCap, Candidate.CandidateInput.gapCap] using
    hθ.2 (index data hB i) i.isLt

theorem gaps_sum (hBpos : 0 < data.boundaryCount)
    (hθ : OrderedDomain data θ) :
    ∑ i, gaps data hB θ i = 2*Real.pi := by
  let f : ℕ → ℝ := fun n => angleLine data hB θ (n+1)-angleLine data hB θ n
  have hconvert : (∑ i : Fin data.boundaryCount, gaps data hB θ i) =
      ∑ n ∈ Finset.range data.boundaryCount, f n := by
    calc
      _ = ∑ i : Fin data.boundaryCount, f i.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [gaps_eq_difference]
      _ = _ := Fin.sum_univ_eq_sum_range f data.boundaryCount
  have hz : angleLine data hB θ 0 = 0 := by
    simp [angleLine, hBpos, hθ.1]
  have hend : angleLine data hB θ data.boundaryCount = 2*Real.pi := by
    simp [angleLine]
  rw [hconvert, Finset.sum_range_sub, hend, hz]
  ring

def slack : ℝ := (data.boundaryCount : ℝ)*(Energy.Analytic.GapSimplex.gapCap : ℝ)-2*Real.pi

def coord (i : Fin data.boundaryCount) : ℝ :=
  Energy.Analytic.GapSimplex.coordinate (Energy.Analytic.GapSimplex.gapCap : ℝ) (slack data) (gaps data hB θ) i

def coordNat (i : ℕ) : ℝ :=
  ((Energy.Analytic.GapSimplex.gapCap : ℝ)-
    (angleLine data hB θ (i+1)-angleLine data hB θ i))/(slack data)

theorem coordNat_index (i : Fin data.boundaryCount) :
    coordNat data hB θ i.val = coord data hB θ i := by
  simp only [coordNat, coord, Energy.Analytic.GapSimplex.coordinate, gaps_eq_difference]

theorem coord_nonneg (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) (i : Fin data.boundaryCount) :
    0 ≤ coord data hB θ i := by
  apply Energy.Analytic.GapSimplex.coordinate_nonneg
  · exact Energy.Analytic.GapSimplex.slack_pos _ hfamily
  · intro j
    exact (gaps_bounds data hB θ hθ j).2

theorem coord_sum (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) : ∑ i, coord data hB θ i = 1 := by
  have hBpos : 0 < data.boundaryCount := by omega
  exact Energy.Analytic.GapSimplex.coordinate_sum _ (2*Real.pi) _ _
    (Energy.Analytic.GapSimplex.slack_pos _ hfamily) rfl (gaps_sum data hB θ hBpos hθ)

def rationalCap (B : ℕ) : ℚ :=
  Energy.Analytic.GapSimplex.gapCap/((B : ℚ)*Energy.Analytic.GapSimplex.gapCap-2*Energy.Analytic.GapSimplex.piUpper)

theorem coord_cap (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) (i : Fin data.boundaryCount) :
    coord data hB θ i ≤ (rationalCap data.boundaryCount : ℝ) := by
  have hslack : 0 < slack data := Energy.Analytic.GapSimplex.slack_pos _ hfamily
  have hlo : 0 < (data.boundaryCount : ℝ)*(Energy.Analytic.GapSimplex.gapCap : ℝ)-
      2*(Energy.Analytic.GapSimplex.piUpper : ℝ) := by
    rcases hfamily with h | h <;> rw [h] <;>
      norm_num [Energy.Analytic.GapSimplex.gapCap, Energy.Analytic.GapSimplex.piUpper]
  have hcap : 0 ≤ (Energy.Analytic.GapSimplex.gapCap : ℝ) := by
    norm_num [Energy.Analytic.GapSimplex.gapCap]
  have hden : (data.boundaryCount : ℝ)*(Energy.Analytic.GapSimplex.gapCap : ℝ)-
      2*(Energy.Analytic.GapSimplex.piUpper : ℝ) ≤ slack data := by
    dsimp [slack]
    linarith [Energy.Analytic.GapSimplex.pi_bounds.2]
  have hrat : (Energy.Analytic.GapSimplex.gapCap : ℝ)/slack data ≤
      (rationalCap data.boundaryCount : ℝ) := by
    simp only [rationalCap, Rat.cast_div, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_left hcap hlo hden
  exact Energy.Analytic.GapSimplex.rational_cap_weaken _ _ _ _ hslack
    (fun j => (gaps_bounds data hB θ hθ j).1) hrat i

private theorem segment_sum {B : ℕ} (f : ℕ → ℝ) (i j : ℕ)
    (hj : j ≤ B) :
    (∑ h : Fin B, if i ≤ h.val ∧ h.val < j then f h.val else 0) =
      ∑ h ∈ Finset.Ico i j, f h := by
  calc
    _ = ∑ h ∈ Finset.range B, if i ≤ h ∧ h < j then f h else 0 :=
      Fin.sum_univ_eq_sum_range _ B
    _ = ∑ h ∈ (Finset.range B).filter (fun h => i ≤ h ∧ h < j), f h := by
      rw [← Finset.sum_filter]
    _ = ∑ h ∈ Finset.Ico i j, f h := by
      congr 1
      ext h
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega

def segmentMass (i j : Fin data.boundaryCount) : ℝ :=
  ∑ h : Fin data.boundaryCount,
    if i.val ≤ h.val ∧ h.val < j.val then coord data hB θ h else 0

theorem angle_difference (hslack : 0 < slack data)
    (i j : Fin data.boundaryCount) (hij : i.val ≤ j.val) :
    angle data hB θ j-angle data hB θ i =
      ((j.val-i.val : ℕ) : ℝ)*(Energy.Analytic.GapSimplex.gapCap : ℝ)-
        slack data*segmentMass data hB θ i j := by
  have hmass : segmentMass data hB θ i j =
      ∑ h ∈ Finset.Ico i.val j.val, coordNat data hB θ h := by
    unfold segmentMass
    simp_rw [← coordNat_index]
    exact segment_sum _ _ _ j.isLt.le
  have hline_sum :
      (∑ h ∈ Finset.Ico i.val j.val, angleLine data hB θ (h+1)) -
        (∑ h ∈ Finset.Ico i.val j.val, angleLine data hB θ h) =
          angleLine data hB θ j.val-angleLine data hB θ i.val := by
    rw [← Finset.sum_sub_distrib, Finset.sum_Ico_sub _ hij]
  have hcap_sum :
      (∑ h ∈ Finset.Ico i.val j.val, (Energy.Analytic.GapSimplex.gapCap : ℝ)) =
        ((j.val-i.val : ℕ) : ℝ)*(Energy.Analytic.GapSimplex.gapCap : ℝ) := by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hmass]
  simp only [coordNat, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [hline_sum, hcap_sum]
  rw [angleLine_index data hB θ i, angleLine_index data hB θ j]
  field_simp [hslack.ne']
  ring

def sign (i j h : Fin data.boundaryCount) : ℝ :=
  if i.val ≤ h.val ∧ h.val < j.val then -1 else 1

theorem signed_mass (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) (i j : Fin data.boundaryCount) :
    (∑ h, sign data i j h*coord data hB θ h) =
      1-2*segmentMass data hB θ i j := by
  have hterm (h : Fin data.boundaryCount) :
      sign data i j h*coord data hB θ h = coord data hB θ h-
        2*(if i.val ≤ h.val ∧ h.val < j.val then coord data hB θ h else 0) := by
    unfold sign
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [coord_sum data hB θ hfamily hθ]
  rfl

def phaseCenter (i j : Fin data.boundaryCount) : ℝ :=
  Real.pi+(((j.val-i.val : ℕ) : ℝ)-(data.boundaryCount : ℝ)/2)*
    (Energy.Analytic.GapSimplex.gapCap : ℝ)

def phaseVertex (i j h : Fin data.boundaryCount) : ℝ :=
  (slack data/2)*sign data i j h

theorem phase_identity
    (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) (i j : Fin data.boundaryCount)
    (hij : i.val ≤ j.val) :
    angle data hB θ j-angle data hB θ i = phaseCenter data i j+
      ∑ h, coord data hB θ h*phaseVertex data i j h := by
  have hs := signed_mass data hB θ hfamily hθ i j
  have hd := angle_difference data hB θ (Energy.Analytic.GapSimplex.slack_pos _ hfamily) i j hij
  have hsum : (∑ h, coord data hB θ h*phaseVertex data i j h) =
      (slack data/2)*(1-2*segmentMass data hB θ i j) := by
    unfold phaseVertex
    have ht (h : Fin data.boundaryCount) :
        coord data hB θ h*(slack data/2*sign data i j h) =
          (slack data/2)*(sign data i j h*coord data hB θ h) := by ring
    simp_rw [ht, ← Finset.mul_sum]
    rw [hs]
  rw [hsum, hd]
  unfold phaseCenter slack
  ring

theorem phase_abs_le
    (hfamily : data.boundaryCount = 9 ∨ data.boundaryCount = 10)
    (hθ : OrderedDomain data θ) (i j : Fin data.boundaryCount) :
    |∑ h, coord data hB θ h*phaseVertex data i j h| ≤ slack data/2 := by
  apply Energy.Simplex.QuarticSimplex.phase_abs_le _ _
    (coord_nonneg data hB θ hfamily hθ) (coord_sum data hB θ hfamily hθ)
  intro h
  have hR : 0 ≤ slack data/2 := (div_pos (Energy.Analytic.GapSimplex.slack_pos _ hfamily) (by norm_num)).le
  unfold phaseVertex sign
  split_ifs <;> simp [abs_of_nonneg hR]


end
end DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed.OrderedGap11
