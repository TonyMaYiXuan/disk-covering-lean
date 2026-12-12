module

public import DiskCovering.N26.Lower.B16.Ring.Metric

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Metric
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Candidate Candidate.Response DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators

def lowerAngle (M : Array (Array ℤ)) (i : Anchor) : ℚ :=
  15/32 - (∑ j : Anchor,(matrixGet D0 M i j:ℚ))/(16*D0)
def upperAngle (M : Array (Array ℤ)) (i : Anchor) : ℚ :=
  15/32 + (∑ j : Anchor,(matrixGet D0 M j i:ℚ))/(16*D0)

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces} (T : RealizationOf D fs)

def gauge (θ : Anchor → ℝ) : ℝ := 15/32-(∑ i,θ i/(2*Real.pi))/16
def phase (θ : Anchor → ℝ) (i : Anchor) : ℝ := θ i/(2*Real.pi)+gauge θ

theorem average (θ : Anchor → ℝ) : ∑ i,phase θ i=15/2 := by
  simp [phase,gauge,Finset.sum_add_distrib]; ring

theorem pin_band (cap : R≤workingUpper) {θ : Anchor → ℝ} (ord : PhysicalGaps θ)
    (pins : ∀j,q T j=unitAt (θ j)) (i : Anchor) :
    (lowerAngle (closed fs) i:ℝ)≤phase θ i ∧ phase θ i≤(upperAngle (closed fs) i:ℝ) := by
  have pair (a b : Anchor) : (D0:ℝ)*(phase θ b-phase θ a)≤(cost fs a b:ℝ) := by
    simpa only [phase,add_sub_add_right_eq_sub] using valid T cap ord pins a b
  have L := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Anchor) _ => pair i j)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Anchor) _ => pair j i)
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,average,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at L H
  unfold lowerAngle upperAngle
  push_cast
  dsimp only [cost,D0] at L H ⊢
  constructor <;> linarith only [L,H]

theorem rotate_pin {θ : Anchor → ℝ} (points : ∀j,q T j=unitAt (θ j)) (i : Anchor) :
    rotatePoint (gauge θ) (q T i)=boundaryPoint (phase θ i) := by
  have eq : unitAt (θ i)=boundaryPoint (θ i/(2*Real.pi)) := by
    have mul : 2*Real.pi*(θ i/(2*Real.pi))=θ i := by field_simp [Real.pi_ne_zero]
    simp [unitAt,boundaryPoint,mul]
  simp only [points,eq,rotatePoint_boundaryPoint,phase]

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Metric
