module

public import DiskCovering.N30.Lower.Classification.TwoFanRoleData
public import DiskCovering.Energy.Graph.Force
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Geometry.Radial.BoundaryPhase
meta import DiskCovering.N30.Lower.Classification.TwoFanRoleData
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Energy.Analytic.GapSimplex
meta import DiskCovering.Geometry.Radial.BoundaryPhase

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open DiskCovering.Geometry.UnitDiskVoronoi Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section
abbrev I := Fin 9
def H : ℚ := 79/625
def span : ℚ := 9*H-1
def steps (i j : I) : ℤ := (((i.val+17-j.val)%9:ℕ):ℤ)-4
def delta (i j : I) : ℚ := (steps i j:ℚ)*(H-1/9)
def minor (i j : I) : ℚ := 1-((steps i j:ℚ)*0.0962)^2/2
def base (i : I) : ℝ := (i.val:ℝ)/9
def weights (g : I→ℝ) := Energy.Analytic.GapSimplex.coordinate (H:ℝ) (span:ℝ) (fun i=>g i/(2*Real.pi))
def deviation (g : I→ℝ) (i : I) := ∑ j,weights g j*(delta i j:ℝ)

theorem mass {g : I→ℝ} (sum : ∑ i,g i=2*Real.pi) : ∑ j,weights g j=1 := by
  apply Energy.Analytic.GapSimplex.coordinate_sum (total:=1)
  · norm_num [span,H]
  · norm_num [span,H]
  · rw [←Finset.sum_div,sum,div_self (by positivity)]

theorem positive {g : I→ℝ} (cap : ∀ i,g i≤0.794) (j : I) : 0≤weights g j := by
  apply div_nonneg _ (by norm_num [span,H])
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (by positivity)).mpr
  norm_num [H]
  linarith only [cap j,Real.pi_gt_d6]

theorem shift {g : I→ℝ} (sum : ∑ i,g i=2*Real.pi) (φ : ℝ) : ∃ c : ℝ,∀ i,
    (φ+anglePrefix g i)/(2*Real.pi)-c=base i+deviation g i := by
  let p:=fun i=>(φ+anglePrefix g i)/(2*Real.pi)
  refine ⟨p 0-deviation g 0,?_⟩
  intro i
  change p i-(p 0-deviation g 0)=base i+deviation g i
  induction i using Fin.induction with
  | zero=>simp [base]
  | succ i ih=>
    have stepQ : ∀ j : Fin 8,∀ k : I,delta j.succ k-delta j.castSucc k=(H-1/9)-(if k=j.castSucc then span else 0):=by native_decide
    have stepR (k : I) : (delta i.succ k:ℝ)-(delta i.castSucc k:ℝ)=((H:ℝ)-1/9)-(if k=i.castSucc then (span:ℝ) else 0):=by
      by_cases h:k=i.castSucc
      · have hq := congrArg ((↑) : ℚ → ℝ) (stepQ i k)
        simpa only [h, ite_true, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hq
      · have hq := congrArg ((↑) : ℚ → ℝ) (stepQ i k)
        simpa only [ite_eq_right h, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hq
    have d : deviation g i.succ-deviation g i.castSucc=g i.castSucc/(2*Real.pi)-1/9:=by
      unfold deviation
      rw [←Finset.sum_sub_distrib]
      have term (k : I) :
          weights g k * ((delta i.succ k : ℝ) - (delta i.castSucc k : ℝ)) =
          weights g k * ((H : ℝ) - 1/9) -
            (if k = i.castSucc then weights g k * (span : ℝ) else 0) := by
        rw [stepR, mul_sub, mul_ite, mul_zero]
      simp only [← mul_sub, term, Finset.sum_sub_distrib, ← Finset.sum_mul,
        mass sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul]
      unfold weights Energy.Analytic.GapSimplex.coordinate
      field_simp [show (span:ℝ)≠0 by norm_num [span,H]]
      ring
    have inc : p i.succ=p i.castSucc+g i.castSucc/(2*Real.pi):=by dsimp [p];rw [DiskCovering.N30.Lower.Classification.TwoFanProjection.prefix_step];ring
    change p i.succ-(p 0-deviation g 0)=((i.val+1:ℕ):ℝ)/9+deviation g i.succ
    change p i.castSucc-(p 0-deviation g 0)=(i.val:ℝ)/9+deviation g i.castSucc at ih
    push_cast;linarith only [ih,d,inc]

theorem angular {g : I→ℝ} (cap : ∀i,g i≤0.794) (sum : ∑ i,g i=2*Real.pi) (i : I) :
    (∑ j,weights g j*(minor i j:ℝ))≤Real.cos (2*Real.pi*deviation g i) := by
  let a:=fun j=>2*Real.pi*(delta i j:ℝ)
  have dom (j : I) : a j∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    have all : ∀ i j : I,-(1/4:ℚ)≤delta i j ∧ delta i j≤1/4:=by native_decide
    have lo : -(1/4:ℝ) ≤ (delta i j:ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
        (Rat.cast_le.mpr (all i j).1 : ((-(1/4:ℚ) : ℚ):ℝ) ≤ (delta i j:ℝ))
    have hi : (delta i j:ℝ) ≤ 1/4 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
        (Rat.cast_le.mpr (all i j).2 : (delta i j:ℝ) ≤ ((1/4:ℚ):ℝ))
    exact ⟨by dsimp [a];linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le],
      by dsimp [a];linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]⟩
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun j _=>positive cap j) (mass sum) (fun j _=>dom j)
  simp only [smul_eq_mul] at J
  have M : (∑ j,weights g j*a j)=2*Real.pi*deviation g i:=by
    unfold deviation; rw [Finset.mul_sum]; apply Finset.sum_congr rfl;intro j _;dsimp [a];ring
  rw [M] at J
  have point (j : I) : (minor i j:ℝ)≤Real.cos (a j):=by
    have coef : |2*Real.pi*((H:ℝ)-1/9)|≤0.0962:=by
      rw [abs_le]
      constructor <;> norm_num [H] <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have coefSq : (2*Real.pi*((H:ℝ)-1/9))^2 ≤ (0.0962:ℝ)^2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0962)])
    have sand:=mul_le_mul_of_nonneg_left coefSq (sq_nonneg (steps i j:ℝ))
    have lower:=Real.one_sub_sq_div_two_le_cos (x:=a j)
    dsimp [a,minor,delta] at lower ⊢
    push_cast at lower ⊢
    nlinarith only [lower,sand]
  exact (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (point j) (positive cap j))).trans J

theorem angular_floor {g : I→ℝ} (cap : ∀i,g i≤0.794) (sum : ∑ i,g i=2*Real.pi) (i : I) :
    0.925≤Real.cos (2*Real.pi*deviation g i) := by
  have low : ∀ j : I,(0.925:ℚ)≤minor i j:=by
    have all : ∀ i j : I,(0.925:ℚ)≤minor i j:=by native_decide
    exact all i
  have K:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_left
    (show (0.925:ℝ) ≤ (minor i j:ℝ) by
      simpa only [Rat.cast_ofScientific] using
        (Rat.cast_le.mpr (low j) : ((0.925:ℚ):ℝ) ≤ (minor i j:ℝ))) (positive cap j))
  rw [←Finset.sum_mul,mass sum,one_mul] at K
  exact K.trans (angular cap sum i)
end
end DiskCovering.N30.Lower.Classification.EighteenFan
