module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Load
public import DiskCovering.N30.Lower.Classification.EighteenFan.Physical
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Five.Load
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan.Five
open TwoFan.Prices.Radial TwoFan.Radial.Prices
open scoped BigOperators
abbrev Role := Fin 10
def beta (r : Role) : ℚ := if r=0 then 0 else 13/50
def cut (r : Role) (j : I) : ℚ := if j=repeated r then beta r else 0
def moved (r : Role) (i j : I) : ℚ := (1-beta r)*delta i j
def axis (r : Role) (i : I) : ℚ := (i.val:ℚ)/9+beta r*delta i (repeated r)
def wrapped (r : Role) (i : I) := if axis r i<0 then axis r i+1 else axis r i
def supply (r : Role) : ℚ := if r=0 then 1.16333 else 0.943532
noncomputable section
def residualWeight (r : Role) (g : I→ℝ) (j : I) := (weights g j-(cut r j:ℝ))/(1-(beta r:ℝ))

theorem beta_lt (r : Role) : (beta r:ℝ)<1:=by by_cases h:r=0 <;> norm_num [beta,h]

theorem lower_cut (r : Role) {g : I→ℝ} (cap : ∀ i,g i≤(gapCap r i:ℝ))
    (uniform : ∀ i,g i≤0.794) (j : I) : (cut r j:ℝ)≤weights g j:=by
  by_cases he:j=repeated r
  · subst j
    by_cases hr:r=0
    · simpa [cut,beta,hr] using positive uniform (repeated r)
    · have small : g (repeated r)≤0.566:=by have h:=cap (repeated r); norm_num [gapCap,hr] at h ⊢; exact h
      simp only [cut,beta,ite_eq_right hr]
      unfold weights Energy.Analytic.GapSimplex.coordinate
      apply (le_div_iff₀ (by norm_num [span,H])).mpr
      have gc : g (repeated r)/(2*Real.pi)≤0.0902:=by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith only [small,Real.pi_gt_d6]
      norm_num [H,span]; linarith only [gc]
  · simpa [cut,he] using positive uniform j

theorem weight_nonneg (r : Role) {g : I→ℝ} (cap : ∀ i,g i≤(gapCap r i:ℝ))
    (uniform : ∀ i,g i≤0.794) (j : I) : 0≤residualWeight r g j :=
  div_nonneg (sub_nonneg.mpr (lower_cut r cap uniform j)) (sub_nonneg.mpr (beta_lt r).le)

private theorem cut_sum (r : Role) : (∑ j : I,(cut r j:ℝ))=(beta r:ℝ):=by
  simp only [cut,apply_ite (Rat.cast : ℚ→ℝ),Rat.cast_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
theorem weight_sum (r : Role) {g : I→ℝ} (hs : ∑ j,g j=2*Real.pi) : (∑ j,residualWeight r g j)=1:=by
  unfold residualWeight
  rw [←Finset.sum_div,Finset.sum_sub_distrib,mass hs,cut_sum,div_self (sub_ne_zero.mpr (beta_lt r).ne')]

theorem center (r : Role) (g : I→ℝ) (i : I) :
    base i+deviation g i-(axis r i:ℝ)=∑ j,residualWeight r g j*(moved r i j:ℝ):=by
  have prod (j : I) : residualWeight r g j*(moved r i j:ℝ)=(weights g j-(cut r j:ℝ))*(delta i j:ℝ):=by
    dsimp [residualWeight,moved]
    push_cast
    field_simp [sub_ne_zero.mpr (beta_lt r).ne']
  simp_rw [prod,sub_mul]
  rw [Finset.sum_sub_distrib]
  have singled : (∑ j,(cut r j:ℝ)*(delta i j:ℝ))=(beta r:ℝ)*(delta i (repeated r):ℝ):=by
    simp only [cut,apply_ite (Rat.cast : ℚ→ℝ),Rat.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [singled];dsimp [base,deviation,axis];push_cast; ring

theorem cosine_minor (r : Role) {g : I→ℝ} (cap : ∀ i,g i≤(gapCap r i:ℝ)) (uniform : ∀ i,g i≤0.794)
    (sum : ∑ i,g i=2*Real.pi) (i : I) (v : I→ℝ)
    (prices : ∀ j,v j≤Real.cos (2*Real.pi*(moved r i j:ℝ))) :
    (∑ j,residualWeight r g j*v j)≤Real.cos (2*Real.pi*(base i+deviation g i-(axis r i:ℝ))) := by
  let x:=fun j=>2*Real.pi*(moved r i j:ℝ)
  have dom : ∀ j,x j∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    have grid : ∀ r : Role,∀ i j : I,-(1/4:ℚ)≤moved r i j ∧ moved r i j≤1/4:=by native_decide
    intro j
    have lo : -(1/4:ℝ)≤(moved r i j:ℝ):=by have h:=Rat.cast_le (K:=ℝ).mpr (grid r i j).1; push_cast at h; exact h
    have hi : (moved r i j:ℝ)≤1/4:=by have h:=Rat.cast_le (K:=ℝ).mpr (grid r i j).2; push_cast at h; exact h
    exact ⟨by dsimp [x];linarith only [mul_le_mul_of_nonneg_left lo Real.pi_pos.le],
      by dsimp [x];linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]⟩
  have J:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t:=Finset.univ)
    (fun j _=>weight_nonneg r cap uniform j) (weight_sum r sum) (fun j _=>dom j)
  simp only [smul_eq_mul] at J
  have yr : (∑ j,residualWeight r g j*x j)=2*Real.pi*(base i+deviation g i-(axis r i:ℝ)):=by
    rw [center,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;dsimp [x];ring
  rw [yr] at J
  exact (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (prices j) (weight_nonneg r cap uniform j))).trans J

end
end DiskCovering.N30.Lower.Classification.EighteenFan.Five
