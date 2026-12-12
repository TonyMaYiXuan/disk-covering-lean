module

public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalPacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! The covering counterpart of finite interval packing.  Intervals may
overlap and may have zero length.  A leftmost-interval induction proves
the length inequality.  Three clipped translates then give the exact
budget for a finite cover of a circle, charging each cap only once.
No measure or numerical sampling is used. -/
namespace DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover
open scoped BigOperators

/-- A finite family of closed intervals covering the open interval
(L,H) has total length at least H-L.  Endpoints cause no extra premise. -/
theorem length_le_sum {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    {L H : ℝ} (hwidth : ∀ i ∈ s, lo i ≤ hi i)
    (hcover : ∀ x, L < x → x < H → ∃ i ∈ s, lo i ≤ x ∧ x ≤ hi i) :
    H-L ≤ ∑ i ∈ s, (hi i-lo i) := by
  classical
  revert L H
  refine Finset.strongInductionOn s
    (p := fun t => (∀ i ∈ t, lo i ≤ hi i) → ∀ {L H : ℝ},
      (∀ x, L < x → x < H → ∃ i ∈ t, lo i ≤ x ∧ x ≤ hi i) →
        H-L ≤ ∑ i ∈ t, (hi i-lo i)) ?_ hwidth
  intro t ih hw L H hc
  have hnonneg : 0 ≤ ∑ i ∈ t, (hi i-lo i) :=
    Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hw i hi))
  by_cases hLH : L < H
  · have ht : t.Nonempty := by
      obtain ⟨i,hi,_⟩ := hc ((L+H)/2) (by linarith) (by linarith)
      exact ⟨i,hi⟩
    obtain ⟨i,hiMem,hleast⟩ := Set.exists_min_image
      (t : Set ι) lo t.finite_toSet ht
    have hstart : lo i ≤ L := by
      by_contra! hbad
      let x := (L+min H (lo i))/2
      have hmin : L < min H (lo i) := lt_min hLH hbad
      have hxL : L < x := by dsimp [x]; linarith
      have hxH : x < H := by
        have hm := min_le_left H (lo i)
        dsimp [x]
        linarith
      have hxi : x < lo i := by
        have hm := min_le_right H (lo i)
        dsimp [x]
        linarith
      obtain ⟨j,hj,hjl,_⟩ := hc x hxL hxH
      have hm := hleast j hj
      linarith
    have hsum := Finset.sum_erase_add t (fun j => hi j-lo j) hiMem
    have hwrest : ∀ j ∈ t.erase i, lo j ≤ hi j :=
      fun j hj => hw j (Finset.mem_of_mem_erase hj)
    have hrest0 : 0 ≤ ∑ j ∈ t.erase i, (hi j-lo j) :=
      Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hwrest j hj))
    by_cases hend : hi i ≤ L
    · have hr := ih (t.erase i) (Finset.erase_ssubset hiMem) hwrest
        (L := L) (H := H) (by
          intro x hxL hxH
          obtain ⟨j,hj,hjl,hjh⟩ := hc x hxL hxH
          have hji : j ≠ i := by intro he; subst j; linarith
          exact ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,hjl,hjh⟩)
      linarith [hw i hiMem]
    · by_cases hdone : H ≤ hi i
      · linarith
      · have hr := ih (t.erase i) (Finset.erase_ssubset hiMem) hwrest
          (L := hi i) (H := H) (by
            intro x hxI hxH
            obtain ⟨j,hj,hjl,hjh⟩ := hc x (by linarith) hxH
            have hji : j ≠ i := by intro he; subst j; linarith
            exact ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,hjl,hjh⟩)
        linarith
  · linarith

noncomputable def clip (period x : ℝ) : ℝ := max 0 (min period x)

theorem clip_mono (period : ℝ) {x y : ℝ} (h : x ≤ y) :
    clip period x ≤ clip period y :=
  max_le_max_left 0 (min_le_min_left period h)

theorem clip_of_nonpos {period x : ℝ} (hx : x ≤ 0) : clip period x = 0 := by
  unfold clip
  exact max_eq_left ((min_le_right period x).trans hx)

theorem clip_of_ge {period x : ℝ} (hp : 0 ≤ period) (hx : period ≤ x) :
    clip period x = period := by simp [clip, min_eq_left hx, max_eq_right hp]

theorem clip_of_between {period x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ period) :
    clip period x = x := by simp [clip, min_eq_right hx1, max_eq_right hx0]

noncomputable def copyCenter (period center : ℝ) (k : Fin 3) : ℝ :=
  center+((k.val : ℝ)-1)*period

/-- After clipping the three neighboring translates to one period, their
total length is exactly the length of the original cap. -/
theorem clipped_three_lengths {period center radius : ℝ}
    (hp : 0 < period) (hc0 : 0 ≤ center) (hc1 : center ≤ period)
    (hr0 : 0 ≤ radius) (hr1 : radius ≤ period/2) :
    (∑ k : Fin 3, (clip period (copyCenter period center k+radius)-
      clip period (copyCenter period center k-radius))) = 2*radius := by
  have hlow0 : clip period (center-period-radius) = 0 :=
    clip_of_nonpos (by linarith)
  have hhigh1 : clip period (center+period+radius) = period :=
    clip_of_ge hp.le (by linarith)
  have hlow1 : clip period (center-period+radius) =
      max 0 (center+radius-period) := by
    unfold clip
    rw [min_eq_right (by linarith : center-period+radius ≤ period)]
    congr 1
    ring
  have hmid0 : clip period (center-radius) = max 0 (center-radius) := by
    unfold clip
    rw [min_eq_right (by linarith : center-radius ≤ period)]
  have hmid1 : clip period (center+radius) = min period (center+radius) := by
    unfold clip
    exact max_eq_right (le_min hp.le (by linarith))
  have hhigh0 : clip period (center+period-radius) =
      min period (center+period-radius) := by
    unfold clip
    exact max_eq_right (le_min hp.le (by linarith))
  have hid1 : max 0 (center+radius-period)+min period (center+radius) =
      center+radius := by
    by_cases h : center+radius ≤ period
    · rw [min_eq_right h,max_eq_left (by linarith)]
      ring
    · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
      ring
  have hid0 : max 0 (center-radius)+min period (center+period-radius) =
      center+period-radius := by
    by_cases h : center ≤ radius
    · rw [max_eq_left (by linarith),min_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith),min_eq_left (by linarith)]
      ring
  norm_num [Fin.sum_univ_succ, copyCenter]
  simp only [← sub_eq_add_neg]
  rw [hlow0,hlow1,hmid0,hmid1,hhigh0,hhigh1]
  linarith

theorem clipped_contains {period center radius x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ period) (h : |x-center| ≤ radius) :
    clip period (center-radius) ≤ x ∧ x ≤ clip period (center+radius) := by
  rcases abs_le.mp h with ⟨hl,hu⟩
  constructor
  · exact max_le hx0 ((min_le_right _ _).trans (by linarith))
  · exact (le_min hx1 (by linarith)).trans (le_max_right _ _)

/-- A cover of a circle by finitely many possibly overlapping caps pays
each physical cap once.  `z` describes actual equality modulo the common
period, not an independently chosen ordering of the caps. -/
theorem period_le_two_sum {ι : Type*} (s : Finset ι)
    (center radius : ι → ℝ) {period : ℝ} (hp : 0 < period)
    (hc : ∀ i ∈ s, 0 ≤ center i ∧ center i ≤ period)
    (hr : ∀ i ∈ s, 0 ≤ radius i ∧ radius i ≤ period/2)
    (hcover : ∀ x, 0 < x → x < period →
      ∃ i ∈ s, ∃ z : ℤ, |x-(center i+(z : ℝ)*period)| ≤ radius i) :
    period ≤ 2*∑ i ∈ s, radius i := by
  classical
  let index := s.product (Finset.univ : Finset (Fin 3))
  let lo : ι × Fin 3 → ℝ := fun p =>
    clip period (copyCenter period (center p.1) p.2-radius p.1)
  let hi : ι × Fin 3 → ℝ := fun p =>
    clip period (copyCenter period (center p.1) p.2+radius p.1)
  have hwidth (p : ι × Fin 3) (hpi : p ∈ index) : lo p ≤ hi p := by
    have hm := (Finset.mem_product.mp hpi).1
    exact clip_mono period (by linarith [(hr p.1 hm).1])
  have hcov : ∀ x, 0 < x → x < period → ∃ p ∈ index, lo p ≤ x ∧ x ≤ hi p := by
    intro x hx0 hx1
    obtain ⟨i,hiMem,z,hz⟩ := hcover x hx0 hx1
    rcases abs_le.mp hz with ⟨hzlo,hzhi⟩
    have hzRlo : (-2 : ℝ) < (z : ℝ) := by
      by_contra! h
      nlinarith [(hc i hiMem).2,(hr i hiMem).2,mul_le_mul_of_nonneg_right h hp.le]
    have hzRhi : (z : ℝ) < 2 := by
      by_contra! h
      nlinarith [(hc i hiMem).1,(hr i hiMem).2,mul_le_mul_of_nonneg_right h hp.le]
    have hzloI : (-2 : ℤ) < z := by exact_mod_cast hzRlo
    have hzhiI : z < (2 : ℤ) := by exact_mod_cast hzRhi
    have hzcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    have hk : ∃ k : Fin 3, (z : ℝ)*period = ((k.val : ℝ)-1)*period := by
      rcases hzcases with hz1 | hz0 | hz1
      · exact ⟨0,by rw [hz1]; norm_num⟩
      · exact ⟨1,by rw [hz0]; norm_num⟩
      · exact ⟨2,by rw [hz1]; norm_num⟩
    obtain ⟨k,hk⟩ := hk
    have hinside : |x-copyCenter period (center i) k| ≤ radius i := by
      simpa only [copyCenter,← hk] using hz
    exact ⟨(i,k),Finset.mem_product.mpr ⟨hiMem,Finset.mem_univ _⟩,
      clipped_contains hx0.le hx1.le hinside⟩
  have h := length_le_sum index lo hi (L := 0) (H := period) hwidth hcov
  have hsum : (∑ p ∈ index, (hi p-lo p)) = 2*∑ i ∈ s, radius i := by
    dsimp [index]
    rw [Finset.sum_product]
    calc
      _ = ∑ i ∈ s, 2*radius i := by
        apply Finset.sum_congr rfl
        intro i hiMem
        exact clipped_three_lengths hp (hc i hiMem).1 (hc i hiMem).2
          (hr i hiMem).1 (hr i hiMem).2
      _ = _ := by rw [Finset.mul_sum]
  rw [hsum] at h
  simpa only [sub_zero] using h

theorem pi_le_sum_of_circle_cover {ι : Type*} (s : Finset ι)
    (center radius : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ center i ∧ center i ≤ 2*Real.pi)
    (hr : ∀ i ∈ s, 0 ≤ radius i ∧ radius i ≤ Real.pi)
    (hcover : ∀ x, 0 < x → x < 2*Real.pi →
      ∃ i ∈ s, ∃ z : ℤ, |x-(center i+(z : ℝ)*(2*Real.pi))| ≤ radius i) :
    Real.pi ≤ ∑ i ∈ s, radius i := by
  have h := period_le_two_sum s center radius (by positivity) hc
    (fun i hi => ⟨(hr i hi).1,by linarith [(hr i hi).2]⟩) hcover
  linarith

end DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover
