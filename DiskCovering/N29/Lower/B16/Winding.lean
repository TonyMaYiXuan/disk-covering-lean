module

public import DiskCovering.N29.Lower.Classification.FullAnnulusPhysical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenWind
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcGap arcTurnCap cycleNext positiveOwners switchPoint)
open Geometry.Basic (cross dot sqNorm)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

def eps : ℚ := 1/1000000000000
def realPart : ℚ := 185615530061/1000000000000
def imagPart : ℚ := 167937860531/1000000000000
def diagonal : ℚ := -1/40-4*eps

theorem tangent {x : ℝ} (hi : x≤11/100) : x≤Real.sin x+(1-Real.cos x)/20 := by
  by_cases h : x≤0
  · linarith only [Real.le_sin h,Real.cos_le_one x]
  · have hp := le_of_not_ge h
    have sh := Real.sin_ge_sub_cube (by linarith : 0≤x/2)
    have square : (x/2)^2≤(11/200:ℝ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have small := mul_le_mul_of_nonneg_right square (by linarith : 0≤x/2)
    have sl : 49*x/100≤Real.sin (x/2) := by nlinarith only [sh,small,hp]
    have s2 := pow_le_pow_left₀ (by positivity : 0≤49*x/100) sl 2
    have cos : Real.cos x=1-2*(Real.sin (x/2))^2 := by
      simpa only [show 2*(x/2)=x by ring] using Real.cos_two_mul_eq_one_sub (x/2)
    rw [cos]
    nlinarith only [Real.sin_ge_sub_cube hp,s2,mul_le_mul_of_nonneg_right hi (sq_nonneg x)]

def w (x : ℝ) := (diagonal:ℝ)+2*(realPart:ℝ)*Real.cos x-2*(imagPart:ℝ)*Real.sin x

private theorem coeff {a b v : ℝ} (diff : |a-b|≤(eps:ℝ)) (unit : |v|≤1) :
    |(a-b)*v|≤(eps:ℝ) := by
  rw [abs_mul]
  simpa using mul_le_mul diff unit (abs_nonneg _) (by norm_num [eps] : 0≤(eps:ℝ))

theorem centered {θ : ℝ} (hi : θ-Real.pi/4≤11/100) : w θ≤-(θ-Real.pi/4)/2 := by
  let h := Real.sqrt 2/2
  let R := (h/20+h)/4
  let I := (h-h/20)/4
  have lower : (1414213562373095/10^15:ℝ)≤Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have upper : Real.sqrt 2≤(1414213562373096/10^15:ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have d₁ : |(realPart:ℝ)-R|≤(eps:ℝ) := by
    rw [abs_le];constructor <;> dsimp [R,h] <;> norm_num [realPart,eps] <;> linarith only [lower,upper]
  have d₂ : |(imagPart:ℝ)-I|≤(eps:ℝ) := by
    rw [abs_le];constructor <;> dsimp [I,h] <;> norm_num [imagPart,eps] <;> linarith only [lower,upper]
  have lo := tangent hi
  rw [Real.sin_sub,Real.cos_sub,Real.sin_pi_div_four,Real.cos_pi_div_four] at lo
  have cr := (abs_le.mp (coeff d₁ (Real.abs_cos_le_one θ))).2
  have ci := (abs_le.mp (coeff d₂ (Real.abs_sin_le_one θ))).1
  unfold w;dsimp [I,R,h] at cr ci;norm_num [diagonal,eps] at cr ci ⊢
  linarith only [lo,cr,ci]

def form {b : ℕ} (z : Fin b→Point) : ℝ :=
  ∑ i, ((diagonal:ℝ)*sqNorm (z i)+2*(realPart:ℝ)*dot (z i) (z (cycleNext (cycleNext i)))-
    2*(imagPart:ℝ)*cross (z i) (z (cycleNext (cycleNext i))))

private theorem twice (a b : ℝ) (p : Point) : rotatePoint b (rotatePoint a p)=rotatePoint (a+b) p := by
  apply Prod.ext <;> simp [rotatePoint,mul_add,Real.sin_add,Real.cos_add] <;> ring

theorem zero_budget_closed {b : ℕ} (size : b=16) (z : Fin b→Point) (g : Fin b→ℝ)
    (unit : ∀ i,sqNorm (z i)=1) (go : ∀ i,z (cycleNext i)=rotatePoint (g i) (z i))
    (sum : (∑ i,g i)=1) (cap : ∀ i,g i≤(arcTurnCap:ℝ)) : form z≤0 := by
  subst b
  let phase := fun i => 2*Real.pi*(g i+g (cycleNext i))
  have perm : (∑ i,g (cycleNext i))=∑ i,g i := by
    simpa only [DiskCovering.N29.Lower.Classification.AnnularPrice.cycle_rotate] using Equiv.sum_comp (finRotate 16) g
  have total : (∑ i,phase i)=4*Real.pi := by
    simp only [phase,←Finset.mul_sum,Finset.sum_add_distrib,perm,sum];ring
  have up (i) : phase i-Real.pi/4≤11/100 := by
    have h := mul_le_mul_of_nonneg_left (add_le_add (cap i) (cap (cycleNext i))) (show 0≤2*Real.pi by positivity)
    dsimp [phase];norm_num [arcTurnCap] at h
    linarith only [h,Real.pi_lt_d4]
  have point (i) : z (cycleNext (cycleNext i))=rotatePoint (g i+g (cycleNext i)) (z i) := by
    rw [go (cycleNext i),go i,twice]
  have det (i) : cross (z i) (z (cycleNext (cycleNext i)))=Real.sin (phase i) := by
    rw [point]
    have aux : cross (z i) (rotatePoint (g i+g (cycleNext i)) (z i))=Real.sin (phase i)*sqNorm (z i) := by
      dsimp [phase,rotatePoint,cross,sqNorm];ring
    simpa [unit] using aux
  have gram (i) : dot (z i) (z (cycleNext (cycleNext i)))=Real.cos (phase i) := by
    rw [point]
    have aux : dot (z i) (rotatePoint (g i+g (cycleNext i)) (z i))=Real.cos (phase i)*sqNorm (z i) := by
      dsimp [phase,rotatePoint,dot,sqNorm];ring
    simpa [unit] using aux
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => centered (up i))
  have zero : (∑ i,-(phase i-Real.pi/4)/2)=0 := by
    rw [←Finset.sum_div]
    simp only [neg_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,total]
    ring
  rw [zero] at bound
  unfold form; simp only [unit,mul_one,gram,det]
  change (∑ i,w (phase i))≤0
  linarith only [bound]

theorem zero_budget {b : ℕ} (size : b=16) (z : Fin b→Point) (g : Fin b→ℝ)
    (unit : ∀ i,sqNorm (z i)=1) (go : ∀ i,z (cycleNext i)=rotatePoint (g i) (z i))
    (sum : (∑ i,g i)=1) (cap : ∀ i,g i<(arcTurnCap:ℝ)) : form z≤0 :=
  zero_budget_closed size z g unit go sum (fun i => (cap i).le)

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} (D : PhysicalDiagram d mark r)
    (hb : (positiveOwners d).card=16) : form (switchPoint D.turns)≤0 := by
  let g := fun i => arcGap D.turns (cycleNext i)
  apply zero_budget hb _ g (fun i => boundaryPoint_sqNorm _)
    (fun i => by
      change switchPoint D.turns (cycleNext i) = rotatePoint (g i) (switchPoint D.turns i)
      rw [D.arcs.closed_arcs.switch_next (cycleNext i), D.arcs.closed_arcs.switch_next i]
      exact D.arcs.closed_arcs.arc_transport (cycleNext i))
    _ (fun i => D.arcs.gap_capped _)
  rw [show (∑ i,g i)=∑ i,arcGap D.turns i by
    simpa only [g,DiskCovering.N29.Lower.Classification.AnnularPrice.cycle_rotate] using Equiv.sum_comp (finRotate _) (arcGap D.turns)]
  exact D.arcs.degree_one

end
end DiskCovering.N29.Lower.B16.Classification.SixteenWind
