module

public import DiskCovering.N29.Lower.B18.Star
public import DiskCovering.N29.Lower.B18.Cap

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm)
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree Set
open scoped BigOperators Classical

open Geometry.Wheel.RelativeBoundaryAngle Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

private theorem fixed_budget {ι : Type*} [Fintype ι] (Z : ι→Point)
    (hZ : ∀ i,0<length (Z i))
    (cover : ∀ k (p : Point),sqNorm p=(testRadius k : ℝ)^2 → ∃ i,sqDist p (Z i)≤1) :
    (∑ k,(price k : ℝ))*Real.pi ≤ ∑ i,fixedMass (length (Z i)) := by
  have single (k : Fin 40) : Real.pi ≤ ∑ i,beta (testRadius k) (length (Z i)) := by
    have ht := (test_radius_bounds k).1
    have h := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths Z (testRadius k : ℝ) 1
      (by linarith) hZ (fun p hp => by simpa using cover k p hp)
    simpa only [beta,← Finset.sum_mul,one_mul] using mul_le_mul_of_nonneg_right h Real.pi_pos.le
  calc
    _ = ∑ k,(price k : ℝ)*Real.pi := Finset.sum_mul ..
    _ ≤ ∑ k,(price k : ℝ)*(∑ i,beta (testRadius k) (length (Z i))) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (single k)
        (by exact_mod_cast (prices_valid.1 k).2.2.le))
    _ = _ := by simp only [fixedMass,Finset.mul_sum]; rw [Finset.sum_comm]

theorem moving_budget_of_density {ι : Type*} [Fintype ι] (S : ι → Point) (X : Point) {b c : ℝ}
    (hcpos : 0<c) (density : 0≤densityMinimum b c (49/100))
    (hx : length X ≤ 49/100) (hs : ∀ i,0<length (Geometry.Basic.vsub (S i) X))
    (hc : ∀ u,sqNorm u = 1 → ∃ i,sqDist (Geometry.Basic.vadd X u) (S i) ≤ 1) :
    Real.pi ≤ ∑ i,capMass b c (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) := by
  let phase (i : ι) := Geometry.CentralPatch.DiskRayCone.phase (Geometry.Basic.vsub (S i) X)
  let angle (i : ι) := Real.arccos (length (Geometry.Basic.vsub (S i) X)/2)
  let F := primitive b c X
  have hx2 : sqNorm X ≤ (49/100 : ℝ)^2 := by
    rw [← length_sq]; exact pow_le_pow_left₀ (length_nonneg X) hx 2
  have hm : Monotone F := primitive_monotone hcpos
    (by norm_num : (0:ℝ)≤49/100) hx2 density
  have he i : capMass b c (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) =
      (F (phase i+angle i)-F (phase i-angle i))/2 := by
    by_cases h2 : length (Geometry.Basic.vsub (S i) X) ≤ 2
    · exact capMass_eq_halfMass (hs i) (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hs i)) h2
    · have hz : angle i=0 := Real.arccos_of_one_le (by linarith)
      rw [capMass_zero (le_of_lt (lt_of_not_ge h2)),hz]; simp
  simp_rw [he]
  apply Geometry.Circle.WeightedCircularCaps.pi_le_sum_halfMass Finset.univ phase angle F hm (primitive_period _ _ _)
    (fun i _ => ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun i _ => ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩)
  intro θ _ _
  obtain ⟨i,hi⟩ := hc _ (Geometry.Wheel.RelativeBoundaryAngle.unitPoint_sqNorm θ)
  exact ⟨i,Finset.mem_univ _,DiskCovering.N29.Lower.Classification.NineDisk.footprint_radians (hs i) θ hi⟩


theorem moving_budget {ι : Type*} [Fintype ι] (S : ι → Point) (X : Point)
    (hx : length X ≤ 49/100) (hs : ∀ i,0<length (Geometry.Basic.vsub (S i) X))
    (hc : ∀ u,sqNorm u = 1 → ∃ i,sqDist (Geometry.Basic.vadd X u) (S i) ≤ 1) :
    Real.pi ≤ ∑ i,capMass (-2) 1 (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) :=
  moving_budget_of_density S X (by norm_num)
    (by norm_num [densityMinimum,minimumPoint,max_def,min_def]) hx hs hc

/-- The same physical point pays its fixed circles and (when marked) its
translated harmonic circle at one common pair (t,s). The arithmetic also
allows fewer than six marked disks without padding the set of neighbours. -/
theorem exclude_low {ι μ ν : Type*} [Fintype ι] [Fintype μ] [Fintype ν]
    (A : ι→Point) (B : μ→Point) (O : ν→Point) (X : Point)
    (ha : Fintype.card ι≤6) (hs : Fintype.card ι+Fintype.card μ=10)
    (ho : Fintype.card ν=18) (hx : length X≤49/100)
    (hA : ∀ i,151/100≤length (A i)) (hB : ∀ i,151/100≤length (B i))
    (hO : ∀ i,351/100≤length (O i))
    (moving : ∀ u,sqNorm u=1 → ∃ i,sqDist (Geometry.Basic.vadd X u) (A i)≤1)
    (fixed : ∀ k (p : Point),sqNorm p=(testRadius k : ℝ)^2 →
      ∃ i : ι ⊕ (μ ⊕ ν),sqDist p (Sum.elim A (Sum.elim B O) i)≤1)
    (C : FiniteCaps) : False := by
  let Z : ι ⊕ (μ ⊕ ν)→Point := Sum.elim A (Sum.elim B O)
  have hpos (i) : 0<length (Z i) := by
    rcases i with i | (i|i)
    · change 0<length (A i); linarith [hA i]
    · change 0<length (B i); linarith [hB i]
    · change 0<length (O i); linarith [hO i]
  have hf := fixed_budget Z hpos fixed
  simp only [Fintype.sum_sum_type,Z,Sum.elim_inl,Sum.elim_inr] at hf
  have hm := moving_budget A X hx (fun i => by
    have h := length_vsub_triangle (A i) X (0,0)
    rw [length_vsub_zero,length_vsub_zero] at h; linarith [hA i]) moving
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤(lam : ℝ) by norm_num [lam])
  rw [Finset.mul_sum] at hm'
  let M := fun i => movingMass (length (A i)) (length (Geometry.Basic.vsub (A i) X)) (sqNorm X)
  change (lam : ℝ)*Real.pi ≤ ∑ i,M i at hm'
  have h₁ : ∑ i,(fixedMass (length (A i))+M i) ≤ ∑ _i : ι,(markedCap : ℝ) :=
    Finset.sum_le_sum (fun i _ => C.marked_bound (hA i) hx)
  have h₂ : ∑ i,fixedMass (length (B i)) ≤ ∑ _i : μ,(fixedCap : ℝ) :=
    Finset.sum_le_sum (fun i _ => C.fixed_bound (hB i))
  have h₃ : ∑ i,fixedMass (length (O i)) ≤ ∑ _i : ν,(outerCap : ℝ) :=
    Finset.sum_le_sum (fun i _ => C.outer_bound (hO i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ho] at h₁ h₂ h₃
  have hi : (lam : ℝ)+(∑ k,(price k : ℝ))=1 := by exact_mod_cast prices_valid.2
  have hh := add_le_add hm' hf
  rw [← add_mul,hi,one_mul] at hh
  have ha' : (Fintype.card ι : ℝ)≤6 := by exact_mod_cast ha
  have hs' : (Fintype.card ι : ℝ)+(Fintype.card μ : ℝ)=10 := by exact_mod_cast hs
  norm_num [markedCap,fixedCap,outerCap] at h₁ h₂ h₃
  linarith only [hh,h₁,h₂,h₃,hs',ha',Real.pi_gt_d4]

end

end DiskCovering.N29.Lower.B18.Classification.Eighteen
