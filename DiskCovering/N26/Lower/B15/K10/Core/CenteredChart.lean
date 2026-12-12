module

public import DiskCovering.N26.Lower.B15.RimLast.ChartPath
public import DiskCovering.N26.Lower.B15.K10.Core.PinEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.Geometry.UnitDiskVoronoi RimLast.Residual.B15RimLast Macro.Residual.B15Macro.Angles DiskCovering.N26.Lower.Residual.FanTopology DiskCovering.N26.Lower.Candidate
open scoped BigOperators
noncomputable section

def offset (x : Fin 15 → ℝ) := (7-∑ i,x i)/15
def centered (x : Fin 15 → ℝ) (i : Fin 15) := x i+offset x

theorem centered_diff (x : Fin 15 → ℝ) (i j : Fin 15) :
    centered x j-centered x i=x j-x i := by simp only [centered]; ring

theorem centered_sum (x : Fin 15 → ℝ) : (∑ i,centered x i)=7 := by
  simp only [centered,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,offset]
  ring

/-- Sum every original difference bound against a fixed row or column.
The constant 7 fixes a single joint rotation for all fifteen pins. -/
theorem center_bounds (x : Fin 15 → ℝ) (M : Fin 15 → Fin 15 → ℚ)
    (bound : ∀ i j, x j-x i≤(M i j:ℝ)) (i : Fin 15) :
    (7-∑ j,(M i j:ℝ))/15 ≤ centered x i ∧
    centered x i ≤ (7+∑ j,(M j i:ℝ))/15 := by
  have row := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound i j)
  have col := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j i)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at row col
  dsimp [centered,offset]
  constructor <;> linarith only [row,col]

/-- Rotation applied to every witness, site and pin of the same physical chart. -/
def point {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}
    (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D fs) (k : Nat) (θ : Fin 15 → ℝ) (v : Nat) : Point :=
  rotatePoint (offset (fun i => θ i/(2*Real.pi))) (RimLast.Residual.B15RimLast.ChartPath.point T k v)

theorem actual {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}
    (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D fs) (k : Nat) (cap : R≤workingUpper) :
    ∃ θ : Fin 15 → ℝ, PhysicalGaps θ ∧ (∀ i,chartPin T i=unitAt (θ i)) ∧
      (∀ i : Fin 15, point T k θ i.val=unitAt (2*Real.pi*centered (fun a => θ a/(2*Real.pi)) i)) ∧
      (∀ a b, DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.allowed fs (RimLast.Residual.B15RimLast.ChartPath.label k a) (RimLast.Residual.B15RimLast.ChartPath.label k b)=true →
        length (vsub (point T k θ a) (point T k θ b))≤workingUpper) := by
  obtain ⟨θ,geom,pins⟩ := chart_angles T cap
  refine ⟨θ,geom,pins,?_,?_⟩
  · intro i
    rw [point,RimLast.Residual.B15RimLast.ChartPath.at_pin,pins]
    let shift := offset (fun a => θ a/(2*Real.pi))
    have angle : 2*Real.pi*centered (fun a => θ a/(2*Real.pi)) i=2*Real.pi*shift+θ i := by
      dsimp only [centered,shift]
      field_simp [Real.pi_ne_zero]
      ring
    rw [angle]
    ext <;> simp [rotatePoint,unitAt,shift,Real.cos_add,Real.sin_add]
  · intro a b ok
    have rod := RimLast.Residual.B15RimLast.ChartPath.edge T k a b cap ok
    simp only [point,length,rotatePoint_vsub,sqNorm_rotatePoint]
    exact rod

end
end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart
