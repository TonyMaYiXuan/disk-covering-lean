module

public import DiskCovering.N24.Lower.B16.PhaseTaylor

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseRange
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseTaylor DiskCovering.N24.Lower.B16.PhaseDomain DiskCovering.N24.Lower.B16.PhaseNetwork
noncomputable section

def point (y : Axis → ℝ) (k : ℕ) := if k=0 then 0 else if h : k<16 then y ⟨k-1,by omega⟩ else 1

private theorem point_port (y : Axis → ℝ) (i : Port) : point y i.val=θ y i := by
  cases i using Fin.cases with
  | zero => simp [point,θ]
  | succ j => simp [point,θ,show j.val+1<16 by omega]

private theorem step (y : Axis → ℝ) (k : Fin 16) :
    point y (k.val+1)-point y k.val=gap y k.val := by
  fin_cases k <;> norm_num [point, gap, entry]
  ring

private theorem span_le (y : Axis → ℝ) (h : ∀ k : Fin 16,gap y k.val∈Set.Icc (0:ℝ) (cap:ℝ))
    (i d : ℕ) (hd : i+d≤16) : point y (i+d)-point y i≤(d:ℝ)*cap := by
  induction d with
  | zero => simp
  | succ k ih =>
    let j : Fin 16 := ⟨i+k,by omega⟩
    have s := (h j).2
    rw [←step] at s
    have h₀ := ih (by omega)
    change point y (i+k+1)-point y (i+k)≤_ at s
    rw [← Nat.add_assoc]
    push_cast
    norm_num [cap] at s h₀ ⊢
    linarith only [s, h₀]

private theorem span_ge (y : Axis → ℝ) (h : ∀ k : Fin 16,gap y k.val∈Set.Icc (0:ℝ) (cap:ℝ))
    (i d : ℕ) (hd : i+d≤16) : 0≤point y (i+d)-point y i := by
  induction d with
  | zero => simp
  | succ k ih =>
    let j : Fin 16 := ⟨i+k,by omega⟩
    have s := (h j).1
    rw [←step] at s
    change 0≤point y (i+k+1)-point y (i+k) at s
    rw [← Nat.add_assoc]
    linarith only [s, ih (by omega)]

/-- The backward path includes the closing responsibility interval. -/
theorem in_range (y : Axis → ℝ) (h : ∀ k : Fin 16,gap y k.val∈Set.Icc (0:ℝ) (cap:ℝ)) : InRange y := by
  rintro ⟨i,j⟩ hij
  change i<j at hij
  have ij : i.val≤j.val := (Fin.lt_def.mp hij).le
  have di : i.val+(j.val-i.val)=j.val := by omega
  have e16 : j.val+(16-j.val)=16 := by omega
  have b := span_le y h i.val (j.val-i.val) (by omega)
  have a := span_ge y h i.val (j.val-i.val) (by omega)
  have b₀ := span_le y h 0 i.val (by omega)
  have b₁ := span_le y h j.val (16-j.val) (by omega)
  have a₀ := span_ge y h 0 i.val (by omega)
  have a₁ := span_ge y h j.val (16-j.val) (by omega)
  simp only [di,e16,Nat.zero_add] at b a b₀ b₁ a₀ a₁
  have z : point y 0=0 := by simp [point]
  have o : point y 16=1 := by norm_num [point]
  rw [z] at b₀ a₀
  rw [o] at b₁ a₁
  change (lo (j.val-i.val):ℝ)≤θ y j-θ y i ∧ θ y j-θ y i≤(hi (j.val-i.val):ℝ)
  rw [←point_port,←point_port]
  dsimp [lo,hi]
  have L : 16-(j.val-i.val)=16-j.val+i.val := by omega
  push_cast [L]
  constructor
  · apply max_le a
    push_cast [Nat.cast_sub (by omega : j.val≤16)]
    push_cast [Nat.cast_sub (by omega : j.val≤16)] at b₁
    norm_num [cap] at b₀ b₁ ⊢
    nlinarith only [b₀,b₁]
  · have db : point y j.val - point y i.val ≤ ((j.val - i.val : ℕ) : ℝ)*(9861/125000) := by
      have capValue : (cap : ℝ) = 9861 / 125000 := by norm_num [cap]
      rwa [capValue] at b
    exact le_min (by linarith only [a₀,a₁]) db

theorem original {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) : InRange (x D hb) := by
  apply in_range
  intro k
  rw [original_gap]
  refine ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le, ?_⟩
  norm_num [cap]
  exact DiskCovering.N24.Lower.B16.PathExclusion.original_gap_cap D hu _

theorem network_energy {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16) (net : Net) :
    E net (x D hb)=boundaryEnergy net (DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb) := by
  rw [E_boundary]
  have eq (k : Port) : θ (x D hb) k = DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb k - DiskCovering.N24.Lower.B16.PathExclusion.switchTurn D hb 0 := by
    cases k using Fin.cases <;> simp [θ,x]
  unfold boundaryEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  simp only [eq,sub_sub_sub_cancel_right]

end
end DiskCovering.N24.Lower.B16.PhaseRange
