module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.AngularBoundary

@[expose] public section

/-!
Nonzero angular weight forces every direction to meet the real polygonal
cycle.  If a direction were missed, the half-angle based at its negative
would be a single-valued potential on every edge, so the cyclic edge sum
would telescope to zero.  This is proved directly from two-dimensional
determinants; no Jordan or unproved winding-number assertion is imported.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover
open Geometry.Basic (PreparedCover blend cross dot length length_sq sqNorm sqNorm_pos vadd vsmul)

open DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
open scoped BigOperators
noncomputable section

def InCone (d p q : Point) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ d = vadd (vsmul a p) (vsmul b q)

theorem inCone_symm {d p q : Point} : InCone d p q ↔ InCone d q p := by
  constructor <;> rintro ⟨a,b,ha,hb,he⟩ <;> refine ⟨b,a,hb,ha,?_⟩
  all_goals rw [he]; apply Prod.ext <;> dsimp [vadd,vsmul] <;> ring

theorem length_scale {t : ℝ} (ht : 0 < t) (p : Point) :
    length (vsmul t p) = t*length p := by
  have he : sqNorm (vsmul t p) = t^2*sqNorm p := by dsimp [sqNorm,vsmul]; ring
  unfold length
  rw [he,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs,abs_of_pos ht]

theorem step_scale_right {t : ℝ} (ht : 0 < t) (p q : Point) :
    step p (vsmul t q) = step p q := by
  have hc : cross p (vsmul t q) = t*cross p q := by dsimp [cross,vsmul]; ring
  have hd : denominator p (vsmul t q) = t*denominator p q := by
    unfold denominator
    rw [length_scale ht]
    dsimp [dot,vsmul]
    ring
  have hquot : t*cross p q/(t*denominator p q) = cross p q/denominator p q := by
    by_cases hden : denominator p q = 0
    · simp [hden]
    · field_simp [ht.ne',hden]
  unfold step
  rw [hc,hd,hquot]

theorem step_scale_left {t : ℝ} (ht : 0 < t) (p q : Point) :
    step (vsmul t p) q = step p q := by
  calc
    step (vsmul t p) q = -step q (vsmul t p) := step_swap q _
    _ = -step q p := by rw [step_scale_right ht]
    _ = step p q := by rw [step_swap p q]; ring

theorem positive_scale_of_cross_zero {u v : Point}
    (hden : 0 < denominator u v) (hc : cross u v = 0) :
    ∃ t : ℝ, 0 < t ∧ v = vsmul t u := by
  have hu : u ≠ (0,0) := by
    intro hz
    rw [hz] at hden
    norm_num [denominator,length,sqNorm,dot] at hden
  have hnorm : 0 < sqNorm u := sqNorm_pos u hu
  have hid : (dot u v)^2 = (length u*length v)^2 := by
    have h : (dot u v)^2+(cross u v)^2 = (length u*length v)^2 := by
      rw [mul_pow,length_sq,length_sq]
      dsimp [dot,cross,sqNorm]
      ring
    simpa [hc] using h
  have hfactor : (dot u v-length u*length v)*(dot u v+length u*length v)=0 := by
    nlinarith only [hid]
  have hdot : 0 < dot u v := by
    rcases mul_eq_zero.mp hfactor with he | he
    · unfold denominator at hden
      linarith
    · unfold denominator at hden
      linarith
  let t := dot u v/sqNorm u
  refine ⟨t,div_pos hdot hnorm,?_⟩
  have hc' : u.1*v.2-u.2*v.1=0 := hc
  have hx : sqNorm u*v.1 = dot u v*u.1 := by
    dsimp [sqNorm,dot]
    linear_combination -u.2*hc'
  have hy : sqNorm u*v.2 = dot u v*u.2 := by
    dsimp [sqNorm,dot]
    linear_combination u.1*hc'
  apply Prod.ext
  · dsimp [t,vsmul]
    field_simp [hnorm.ne']
    nlinarith only [hx]
  · dsimp [t,vsmul]
    field_simp [hnorm.ne']
    nlinarith only [hy]

theorem triangleWeight_zero_of_cross_zero {u v w : Point}
    (hden : 0 < denominator u v) (hc : cross u v=0) :
    triangleWeight u v w=0 := by
  obtain ⟨t,ht,rfl⟩ := positive_scale_of_cross_zero hden hc
  have hc' : cross u (vsmul t u)=0 := by dsimp [cross,vsmul]; ring
  unfold triangleWeight
  rw [show step u (vsmul t u)=0 by simp [step,hc'],step_scale_left ht,step_swap u w]
  ring

theorem triangleWeight_zero_of_mixed {u v w : Point}
    (huv : cross u v ≠ 0) (hvw : cross v w ≠ 0) (hwu : cross w u ≠ 0)
    (hnotpos : ¬(0 < cross u v ∧ 0 < cross v w ∧ 0 < cross w u))
    (hnotneg : ¬(cross u v < 0 ∧ cross v w < 0 ∧ cross w u < 0)) :
    triangleWeight u v w=0 := by
  by_cases hab : 0 < cross u v
  · by_cases hbc : 0 < cross v w
    · have hca : cross w u < 0 := lt_of_le_of_ne
        (le_of_not_gt (fun h => hnotpos ⟨hab,hbc,h⟩)) hwu
      exact triangleWeight_two_positive hab hbc hca
    · have hbc' := lt_of_le_of_ne (le_of_not_gt hbc) hvw
      by_cases hca : 0 < cross w u
      · rw [triangleWeight_cyclic u v w,triangleWeight_cyclic v w u]
        exact triangleWeight_two_positive hca hab hbc'
      · exact triangleWeight_one_positive hab hbc'
          (lt_of_le_of_ne (le_of_not_gt hca) hwu)
  · have hab' := lt_of_le_of_ne (le_of_not_gt hab) huv
    by_cases hbc : 0 < cross v w
    · by_cases hca : 0 < cross w u
      · rw [triangleWeight_cyclic u v w]
        exact triangleWeight_two_positive hbc hca hab'
      · rw [triangleWeight_cyclic u v w]
        exact triangleWeight_one_positive hbc
          (lt_of_le_of_ne (le_of_not_gt hca) hwu) hab'
    · have hbc' := lt_of_le_of_ne (le_of_not_gt hbc) hvw
      have hca : 0 < cross w u := by
        by_contra hn
        exact hnotneg ⟨hab',hbc',lt_of_le_of_ne (le_of_not_gt hn) hwu⟩
      rw [triangleWeight_cyclic u v w,triangleWeight_cyclic v w u]
      exact triangleWeight_one_positive hca hab' hbc'

theorem cone_of_determinants {d p q : Point} (hpq : cross p q ≠ 0)
    (ha : 0 ≤ cross d q/cross p q) (hb : 0 ≤ cross p d/cross p q) :
    InCone d p q := by
  refine ⟨cross d q/cross p q,cross p d/cross p q,ha,hb,?_⟩
  apply Prod.ext <;> dsimp [vadd,vsmul] <;> field_simp [hpq] <;> dsimp [cross] <;> ring

theorem denominator_with_cut {d p q : Point} (hp : p ≠ (0,0))
    (hmiss : ¬InCone d p q) : 0 < denominator (vsmul (-1) d) p := by
  apply denominator_pos_of_segment
  intro t ht ht1 hz
  have htpos : 0 < t := by
    by_contra hn
    have he : t=0 := by linarith
    rw [he] at hz
    exact hp (by simpa [blend] using hz)
  apply hmiss
  refine ⟨(1-t)/t,0,div_nonneg (sub_nonneg.mpr ht1) htpos.le,by norm_num,?_⟩
  have hx := congrArg Prod.fst hz
  have hy := congrArg Prod.snd hz
  dsimp [blend,vsmul] at hx hy
  apply Prod.ext <;> dsimp [vadd,vsmul] <;> field_simp [htpos.ne'] <;> nlinarith

/-- A missed ray makes the angular edge weight a difference of potentials. -/
theorem step_potential_of_missing {d p q : Point}
    (havoid : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → blend t p q ≠ (0,0))
    (hmiss : ¬InCone d p q) :
    step p q = step (vsmul (-1) d) q-step (vsmul (-1) d) p := by
  let u := vsmul (-1) d
  have hp : p ≠ (0,0) := by simpa [blend] using havoid 1 (by norm_num) (by norm_num)
  have hq : q ≠ (0,0) := by simpa [blend] using havoid 0 (by norm_num) (by norm_num)
  have hup : 0 < denominator u p := denominator_with_cut hp hmiss
  have hpq : 0 < denominator p q := denominator_pos_of_segment havoid
  have hqu : 0 < denominator q u := by
    have h := denominator_with_cut hq (fun hc => hmiss (inCone_symm.mpr hc))
    have he : denominator q u = denominator u q := by dsimp [denominator,dot]; ring
    rw [he]
    exact h
  have hw : triangleWeight u p q=0 := by
    by_cases h1 : cross u p=0
    · exact triangleWeight_zero_of_cross_zero hup h1
    by_cases h2 : cross p q=0
    · rw [triangleWeight_cyclic u p q]
      exact triangleWeight_zero_of_cross_zero hpq h2
    by_cases h3 : cross q u=0
    · rw [triangleWeight_cyclic u p q,triangleWeight_cyclic p q u]
      exact triangleWeight_zero_of_cross_zero hqu h3
    apply triangleWeight_zero_of_mixed h1 h2 h3
    · rintro ⟨ha,hb,hc⟩
      apply hmiss
      have hda : cross d q = cross q u := by dsimp [u,cross,vsmul]; ring
      have hdb : cross p d = cross u p := by dsimp [u,cross,vsmul]; ring
      apply cone_of_determinants h2
      · rw [hda]; exact div_nonneg hc.le hb.le
      · rw [hdb]; exact div_nonneg ha.le hb.le
    · rintro ⟨ha,hb,hc⟩
      apply hmiss
      have hda : cross d q = cross q u := by dsimp [u,cross,vsmul]; ring
      have hdb : cross p d = cross u p := by dsimp [u,cross,vsmul]; ring
      apply cone_of_determinants h2
      · rw [hda]; exact div_nonneg_of_nonpos hc.le hb.le
      · rw [hdb]; exact div_nonneg_of_nonpos ha.le hb.le
  unfold triangleWeight at hw
  rw [step_swap u q] at hw
  change step p q = step u q-step u p
  linarith

theorem cycle_covers_all_directions {k : ℕ} (v : Fin k → Point)
    (havoid : ∀ i t, 0 ≤ t → t ≤ 1 → blend t (v i) (v (finRotate k i)) ≠ (0,0))
    (hangle : (∑ i, step (v i) (v (finRotate k i))) ≠ 0)
    (d : Point) : ∃ i, InCone d (v i) (v (finRotate k i)) := by
  classical
  by_contra hn
  push Not at hn
  have hrow (i : Fin k) := step_potential_of_missing (havoid i) (hn i)
  let φ : Fin k → ℝ := fun i => step (vsmul (-1) d) (v i)
  have hzero : (∑ i, step (v i) (v (finRotate k i)))=0 := by
    simp_rw [hrow]
    change (∑ i, (φ (finRotate k i)-φ i))=0
    rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate k) φ,sub_self]
  exact hangle hzero

theorem cone_positive_ray {d p q : Point} (hd : d ≠ (0,0)) (hc : InCone d p q) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < s ∧ d = vsmul s (blend t p q) := by
  obtain ⟨a,b,ha,hb,he⟩ := hc
  have hs : 0 < a+b := by
    by_contra hn
    have ha0 : a=0 := by linarith
    have hb0 : b=0 := by linarith
    exact hd (by simpa [ha0,hb0,vadd,vsmul] using he)
  refine ⟨a/(a+b),a+b,div_nonneg ha hs.le,(div_le_iff₀ hs).2 (by linarith),hs,?_⟩
  rw [he]
  apply Prod.ext <;> dsimp [vadd,vsmul,blend] <;> field_simp [hs.ne'] <;> ring

theorem actual_cycle_direction_cover {N : ℕ} {ρ : ℝ} (C : PreparedCover N ρ)
    (hρ : ρ < 1/3) :
    ∃ cycle : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle (innerBoundary C.center),
      3 ≤ cycle.length ∧ cycle.length ≤ (Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center).card ∧
      ∀ d : Point, sqNorm d=1 → ∃ i : Fin cycle.length, ∃ t s : ℝ,
        0 ≤ t ∧ t ≤ 1 ∧ 0 < s ∧ d = vsmul s
          (blend t (C.center (cycle.vertex i))
            (C.center (cycle.vertex (finRotate cycle.length i)))) := by
  obtain ⟨cycle,hk0,hkI,hangle⟩ := exists_actual_angular_cycle C hρ
  refine ⟨cycle,hk0,hkI,?_⟩
  intro d hd
  have hdne : d ≠ (0,0) := by intro he; simp [he,sqNorm] at hd
  obtain ⟨i,hi⟩ := cycle_covers_all_directions
    (fun i => C.center (cycle.vertex i))
    (fun i t ht ht1 => innerBoundary_avoids_origin C hρ (cycle.edge_mem i) ht ht1) hangle d
  obtain ⟨t,s,ht0,ht1,hs,he⟩ := cone_positive_ray hdne hi
  exact ⟨i,t,s,ht0,ht1,hs,he⟩

end
end DiskCovering.N20.Lower.Classification.SupportedCycle.DirectionCover
