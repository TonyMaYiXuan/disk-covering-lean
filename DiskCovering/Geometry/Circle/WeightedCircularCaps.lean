module

public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover

@[expose] public section

/-! Finite circular coverage with a nonnegative periodic density.

The density is represented by its monotone primitive.  No integral or
choice of disjoint responsibility arcs is needed.  The cover theorem
retains the actual endpoints and charges a cap crossing the angle seam
exactly once.  The primitive and its period law are continuous mathematics,
not fields of a finite certificate. -/
namespace DiskCovering.Geometry.Circle.WeightedCircularCaps
open FiniteComplex.FiniteIntervalCover
open scoped BigOperators

theorem mass_le_sum {ι : Type*} (s : Finset ι) (F : ℝ → ℝ)
    (left right : ι → ℝ) (hF : Monotone F) {L H : ℝ}
    (hwidth : ∀ i ∈ s, left i ≤ right i)
    (hcover : ∀ x, L < x → x < H →
      ∃ i ∈ s, left i ≤ x ∧ x ≤ right i) :
    F H - F L ≤ ∑ i ∈ s, (F (right i) - F (left i)) := by
  classical
  revert L H
  refine Finset.strongInductionOn s
    (p := fun t => (∀ i ∈ t, left i ≤ right i) → ∀ {L H : ℝ},
      (∀ x, L < x → x < H → ∃ i ∈ t, left i ≤ x ∧ x ≤ right i) →
        F H - F L ≤ ∑ i ∈ t, (F (right i) - F (left i))) ?_ hwidth
  intro t ih hw L H hc
  have hnonneg : 0 ≤ ∑ i ∈ t, (F (right i) - F (left i)) :=
    Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hF (hw i hi)))
  by_cases hLH : L < H
  · have ht : t.Nonempty := by
      obtain ⟨i, hi, _⟩ := hc ((L + H) / 2) (by linarith) (by linarith)
      exact ⟨i, hi⟩
    obtain ⟨i, hiMem, hleast⟩ := Set.exists_min_image
      (t : Set ι) left t.finite_toSet ht
    have hstart : left i ≤ L := by
      by_contra! hbad
      let x := (L + min H (left i)) / 2
      have hmin : L < min H (left i) := lt_min hLH hbad
      have hxL : L < x := by dsimp [x]; linarith
      have hxH : x < H := by
        have hm := min_le_left H (left i)
        dsimp [x]
        linarith
      have hxi : x < left i := by
        have hm := min_le_right H (left i)
        dsimp [x]
        linarith
      obtain ⟨j, hj, hjl, _⟩ := hc x hxL hxH
      have hm := hleast j hj
      linarith
    have hstartF := hF hstart
    have hsum := Finset.sum_erase_add t (fun j => F (right j) - F (left j)) hiMem
    have hwrest : ∀ j ∈ t.erase i, left j ≤ right j :=
      fun j hj => hw j (Finset.mem_of_mem_erase hj)
    have hrest0 : 0 ≤ ∑ j ∈ t.erase i, (F (right j) - F (left j)) :=
      Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hF (hwrest j hj)))
    by_cases hend : right i ≤ L
    · have hr := ih (t.erase i) (Finset.erase_ssubset hiMem) hwrest
        (L := L) (H := H) (by
          intro x hxL hxH
          obtain ⟨j, hj, hjl, hjh⟩ := hc x hxL hxH
          have hji : j ≠ i := by intro he; subst j; linarith
          exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hjl, hjh⟩)
      linarith [hF (hw i hiMem)]
    · by_cases hdone : H ≤ right i
      · linarith [hF hdone]
      · have hr := ih (t.erase i) (Finset.erase_ssubset hiMem) hwrest
          (L := right i) (H := H) (by
            intro x hxI hxH
            obtain ⟨j, hj, hjl, hjh⟩ := hc x (by linarith) hxH
            have hji : j ≠ i := by intro he; subst j; linarith
            exact ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hjl, hjh⟩)
        linarith
  · have h := hF (le_of_not_gt hLH)
    linarith

/-- The three neighboring copies carry precisely the original cap's mass.
`total` may differ from the geometric period. -/
theorem clipped_three_mass (F : ℝ → ℝ) {period total center radius : ℝ}
    (hperiod : ∀ x, F (x + period) = F x + total)
    (hp : 0 < period) (hc0 : 0 ≤ center) (hc1 : center ≤ period)
    (hr0 : 0 ≤ radius) (hr1 : radius ≤ period / 2) :
    (∑ k : Fin 3,
      (F (clip period (copyCenter period center k + radius)) -
        F (clip period (copyCenter period center k - radius)))) =
      F (center + radius) - F (center - radius) := by
  have hlow0 : clip period (center - period - radius) = 0 :=
    clip_of_nonpos (by linarith)
  have hhigh1 : clip period (center + period + radius) = period :=
    clip_of_ge hp.le (by linarith)
  have hlow1 : clip period (center - period + radius) =
      max 0 (center + radius - period) := by
    unfold clip
    rw [min_eq_right (by linarith : center - period + radius ≤ period)]
    congr 1
    ring
  have hmid0 : clip period (center - radius) = max 0 (center - radius) := by
    unfold clip
    rw [min_eq_right (by linarith : center - radius ≤ period)]
  have hmid1 : clip period (center + radius) = min period (center + radius) := by
    unfold clip
    exact max_eq_right (le_min hp.le (by linarith))
  have hhigh0 : clip period (center + period - radius) =
      min period (center + period - radius) := by
    unfold clip
    exact max_eq_right (le_min hp.le (by linarith))
  have hzero : F period = F 0 + total := by simpa using hperiod 0
  have hid1 : F (max 0 (center + radius - period)) +
      F (min period (center + radius)) = F (center + radius) + F 0 := by
    by_cases h : center + radius ≤ period
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have hshift := hperiod (center + radius - period)
      rw [show center + radius - period + period = center + radius by ring] at hshift
      linarith
  have hid0 : F (max 0 (center - radius)) +
      F (min period (center + period - radius)) = F (center - radius) + F period := by
    by_cases h : center ≤ radius
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      have hshift := hperiod (center - radius)
      rw [show center - radius + period = center + period - radius by ring] at hshift
      linarith
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  norm_num [Fin.sum_univ_succ, copyCenter]
  simp only [← sub_eq_add_neg]
  rw [hlow0, hlow1, hmid0, hmid1, hhigh0, hhigh1]
  linarith

theorem total_le_sum_caps {ι : Type*} (s : Finset ι)
    (center radius : ι → ℝ) (F : ℝ → ℝ) {period total : ℝ}
    (hp : 0 < period) (hF : Monotone F)
    (hperiod : ∀ x, F (x + period) = F x + total)
    (hc : ∀ i ∈ s, 0 ≤ center i ∧ center i ≤ period)
    (hr : ∀ i ∈ s, 0 ≤ radius i ∧ radius i ≤ period / 2)
    (hcover : ∀ x, 0 < x → x < period →
      ∃ i ∈ s, ∃ z : ℤ, |x - (center i + (z : ℝ) * period)| ≤ radius i) :
    total ≤ ∑ i ∈ s, (F (center i + radius i) - F (center i - radius i)) := by
  classical
  let index := s.product (Finset.univ : Finset (Fin 3))
  let left : ι × Fin 3 → ℝ := fun p =>
    clip period (copyCenter period (center p.1) p.2 - radius p.1)
  let right : ι × Fin 3 → ℝ := fun p =>
    clip period (copyCenter period (center p.1) p.2 + radius p.1)
  have hwidth (p : ι × Fin 3) (hpi : p ∈ index) : left p ≤ right p := by
    have hm := (Finset.mem_product.mp hpi).1
    exact clip_mono period (by linarith [(hr p.1 hm).1])
  have hcov : ∀ x, 0 < x → x < period →
      ∃ p ∈ index, left p ≤ x ∧ x ≤ right p := by
    intro x hx0 hx1
    obtain ⟨i, hiMem, z, hz⟩ := hcover x hx0 hx1
    rcases abs_le.mp hz with ⟨hzlo, hzhi⟩
    have hzRlo : (-2 : ℝ) < (z : ℝ) := by
      by_contra h
      push Not at h
      nlinarith [(hc i hiMem).2, (hr i hiMem).2]
    have hzRhi : (z : ℝ) < 2 := by
      by_contra h
      push Not at h
      nlinarith [(hc i hiMem).1, (hr i hiMem).2]
    have hzloI : (-2 : ℤ) < z := by exact_mod_cast hzRlo
    have hzhiI : z < (2 : ℤ) := by exact_mod_cast hzRhi
    have hzcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    have hk : ∃ k : Fin 3, (z : ℝ) * period = ((k.val : ℝ) - 1) * period := by
      rcases hzcases with hz1 | hz0 | hz1
      · exact ⟨0, by rw [hz1]; norm_num⟩
      · exact ⟨1, by rw [hz0]; norm_num⟩
      · exact ⟨2, by rw [hz1]; norm_num⟩
    obtain ⟨k, hk⟩ := hk
    have hinside : |x - copyCenter period (center i) k| ≤ radius i := by
      simpa only [copyCenter, ← hk] using hz
    exact ⟨(i, k), Finset.mem_product.mpr ⟨hiMem, Finset.mem_univ _⟩,
      clipped_contains hx0.le hx1.le hinside⟩
  have h := mass_le_sum index F left right hF (L := 0) (H := period) hwidth hcov
  have hzero : F period = F 0 + total := by simpa using hperiod 0
  rw [hzero] at h
  have hsum : (∑ p ∈ index, (F (right p) - F (left p))) =
      ∑ i ∈ s, (F (center i + radius i) - F (center i - radius i)) := by
    dsimp [index]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hiMem
    exact clipped_three_mass F hperiod hp (hc i hiMem).1 (hc i hiMem).2
      (hr i hiMem).1 (hr i hiMem).2
  rw [hsum] at h
  linarith

theorem pi_le_sum_halfMass {ι : Type*} (s : Finset ι)
    (center radius : ι → ℝ) (F : ℝ → ℝ)
    (hF : Monotone F) (hperiod : ∀ x, F (x + 2 * Real.pi) = F x + 2 * Real.pi)
    (hc : ∀ i ∈ s, 0 ≤ center i ∧ center i ≤ 2 * Real.pi)
    (hr : ∀ i ∈ s, 0 ≤ radius i ∧ radius i ≤ Real.pi)
    (hcover : ∀ x, 0 < x → x < 2 * Real.pi →
      ∃ i ∈ s, ∃ z : ℤ, |x - (center i + (z : ℝ) * (2 * Real.pi))| ≤ radius i) :
    Real.pi ≤ ∑ i ∈ s, (F (center i + radius i) - F (center i - radius i)) / 2 := by
  have h := total_le_sum_caps s center radius F (by positivity) hF hperiod hc
    (fun i hi => ⟨(hr i hi).1, by linarith [(hr i hi).2]⟩) hcover
  rw [← Finset.sum_div]
  linarith

end DiskCovering.Geometry.Circle.WeightedCircularCaps
