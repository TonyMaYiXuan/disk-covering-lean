module

public import DiskCovering.N29.Lower.B18.Prices
public import DiskCovering.N29.Lower.Classification.TenInnerReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm)
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree Set
open scoped BigOperators

noncomputable section

def fixedMass (t : ℝ) := ∑ k,(price k : ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta (testRadius k) t
def movingMass (t s y : ℝ) := (lam : ℝ)*capMass (-2) 1 t s y

structure FiniteCaps : Prop where
  outer : ∀ t ∈ Icc (351/100 : ℝ) (22/5), fixedMass t ≤ (outerCap : ℝ)
  fixed : ∀ t ∈ Icc (151/100 : ℝ) (351/100), fixedMass t ≤ (fixedCap : ℝ)
  near : ∀ t ∈ Icc (151/100 : ℝ) (249/100),∀ s ∈ Icc (102/100 : ℝ) 2,
    |t-s| ≤ 49/100 →
    fixedMass t + movingMass t s ((t-s)^2) ≤ (markedCap : ℝ) ∧
    fixedMass t + movingMass t s ((49/100 : ℝ)^2) ≤ (markedCap : ℝ)

theorem beta_tail {R t : ℝ} (hR : 149/100<R) (hR' : R≤451/100) (ht : 22/5≤t) :
    beta R t ≤ beta R (22/5) := by
  have hpos : 0<R := by linarith
  have ht0 : 0<t := by linarith
  have hs := pow_le_pow_left₀ hpos.le hR' 2
  have hbase : 0 ≤ (22/5)*t+1-R^2 := by nlinarith only [hs,ht]
  have hprod := mul_nonneg (sub_nonneg.mpr ht) hbase
  have he : ((22/5 : ℝ)^2+R^2-1)/(2*(22/5)*R) ≤ (t^2+R^2-1)/(2*t*R) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg hprod hpos.le]
  unfold beta Geometry.Circle.CircleDiskCapacity.width
  simpa only [one_pow] using mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.arccos_le_arccos he) Real.pi_pos.le) Real.pi_pos.le

theorem test_radius_bounds (k : Fin 40) :
    149/100 < (testRadius k : ℝ) ∧ (testRadius k : ℝ) ≤ 451/100 := by
  have lo : ((149/100 : ℚ) : ℝ) < (testRadius k : ℝ) := by exact_mod_cast (prices_valid.1 k).1
  have hi : (testRadius k : ℝ) ≤ ((451/100 : ℚ) : ℝ) := by exact_mod_cast (prices_valid.1 k).2.1
  push_cast at lo hi
  exact ⟨lo, hi⟩

theorem FiniteCaps.outer_bound (C : FiniteCaps) {t : ℝ} (ht : 351/100≤t) :
    fixedMass t ≤ (outerCap : ℝ) := by
  by_cases h : t≤22/5
  · exact C.outer t ⟨ht,h⟩
  apply le_trans _ (C.outer (22/5) ⟨by norm_num,le_rfl⟩)
  apply Finset.sum_le_sum
  intro k _
  obtain ⟨lo, hi⟩ := test_radius_bounds k
  apply mul_le_mul_of_nonneg_left (beta_tail lo hi (le_of_not_ge h))
  exact_mod_cast (prices_valid.1 k).2.2.le


theorem FiniteCaps.fixed_bound (C : FiniteCaps) {t : ℝ} (ht : 151/100≤t) :
    fixedMass t ≤ (fixedCap : ℝ) := by
  by_cases ho : 351/100≤t
  · exact (C.outer_bound ho).trans (by norm_num [fixedCap,outerCap])
  exact C.fixed t ⟨ht,le_of_not_ge ho⟩

/-- Endpoint control on the same shell centre and the same translated circle.
The nonnegative quadratic term makes the dependence on the squared eccentricity convex. -/
theorem marked_of_endpoints {F : ℝ→ℝ} {μ cap : ℝ} (hpos : 0<μ)
    (fixed : ∀ t : ℝ,249/100≤t → F t≤cap)
    (near : ∀ t∈Icc (151/100 : ℝ) (249/100),∀ s∈Icc (102/100 : ℝ) 2,
      |t-s|≤49/100 → F t+μ*capMass (-2) 1 t s ((t-s)^2)≤cap ∧
        F t+μ*capMass (-2) 1 t s ((49/100 : ℝ)^2)≤cap)
    {S X : Point} (ht : 151/100≤length S) (hx : length X≤49/100) :
    F (length S)+μ*capMass (-2) 1 (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X)≤cap := by
  let t := length S
  let s := length (Geometry.Basic.vsub S X)
  let x := length X
  have to_origin (p : Point) : Geometry.Basic.vsub p (0,0) = p := by ext <;> simp [Geometry.Basic.vsub]
  have h₁ : t ≤ s+x := by simpa only [t,s,x,to_origin] using length_vsub_triangle S X (0,0)
  have h₂ : s ≤ t+x := by
    simpa only [s,t,x,length_vsub_swap (0,0) X,to_origin] using length_vsub_triangle S (0,0) X
  have hw : |t-s| ≤ x := abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  have hst : 102/100 ≤ s := by dsimp [s]; linarith
  change F t + μ*capMass (-2) 1 t s (sqNorm X) ≤ _
  by_cases hfar : 249/100 ≤ t
  · have hz : 2≤s := by dsimp [t] at hfar; dsimp [s]; linarith
    rw [capMass_zero hz,mul_zero,add_zero]
    exact fixed t hfar
  have hbox : t ∈ Icc (151/100 : ℝ) (249/100) := ⟨ht,le_of_not_ge hfar⟩
  by_cases h2 : 2≤s
  · have htest : |t-2| ≤ 49/100 := abs_le.mpr ⟨by linarith [hbox.1],by linarith [hbox.2]⟩
    have h := (near t hbox 2 ⟨by norm_num,le_rfl⟩ htest).1
    simpa only [capMass_zero h2,capMass_zero (le_refl (2:ℝ)),mul_zero,add_zero] using h
  have hy : sqNorm X ∈ Icc ((t-s)^2) ((49/100 : ℝ)^2) := by
    rw [← length_sq]; change (t-s)^2≤x^2 ∧ x^2≤_
    obtain ⟨hl,hu⟩ := abs_le.mp hw
    exact ⟨by nlinarith only [mul_nonneg (show 0≤x-(t-s) by linarith) (show 0≤x+(t-s) by linarith)],
      pow_le_pow_left₀ (length_nonneg X) hx 2⟩
  obtain ⟨ha,hb⟩ := near t hbox s ⟨hst,le_of_not_ge h2⟩ (hw.trans hx)
  have hfinal := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b := -2) (c := 1)
    (t := t) (bound := (cap-F t)/μ)
    (by norm_num) (by linarith : 0<s) hy
    ((le_div_iff₀ hpos).mpr (by linarith only [ha, mul_comm μ (capMass (-2) 1 t s ((t-s)^2))]))
    ((le_div_iff₀ hpos).mpr (by linarith only [hb, mul_comm μ (capMass (-2) 1 t s ((49/100 : ℝ)^2))]))
  have hh := (le_div_iff₀ hpos).mp hfinal
  linarith only [hh,mul_comm μ (capMass (-2) 1 t s (sqNorm X))]


theorem FiniteCaps.marked_bound (C : FiniteCaps) {S X : Point}
    (ht : 151/100 ≤ length S) (hx : length X ≤ 49/100) :
    fixedMass (length S) + movingMass (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X) ≤ (markedCap : ℝ) := by
  apply marked_of_endpoints (F:=fixedMass) (μ:=(lam:ℝ)) (by norm_num [lam]) _ C.near ht hx
  intro t h
  exact (C.fixed_bound (by linarith)).trans (by norm_num [fixedCap,markedCap])


end

end DiskCovering.N29.Lower.B18.Classification.Eighteen
