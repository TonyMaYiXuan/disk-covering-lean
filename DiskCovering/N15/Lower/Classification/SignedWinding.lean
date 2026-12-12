module

public import DiskCovering.N15.Lower.Classification.SignedAngle
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
A nonzero angular sum on a closed finite polygon forces every positive ray
to meet one of its edges, provided the entire edges avoid zero. The proof
uses actual polar phases on the complement of a missing ray. It does not
assume a Jordan theorem, simplicity, convexity, a prescribed winding number,
or an angle-sum identity for the polygon.
-/

namespace DiskCovering.N15.Lower.Classification.SignedAngle
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Basic (blend cross dot length length_sq sqNorm vadd vsmul)

open Geometry.Basic.VectorAngle Geometry.FiniteComplex.FiniteSectorPacking Geometry.Wheel.PolarChordDistance Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators
noncomputable section

def AvoidsOrigin (u v : Point) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < length (blend s u v)

def RayHit (u v : Point) (θ : ℝ) : Prop :=
  ∃ s R : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧ blend s u v = polarPoint R θ

theorem blend_reverse (s : ℝ) (u v : Point) : blend s v u = blend (1-s) u v := by
  unfold blend
  ext <;> ring

theorem RayHit.reverse {u v : Point} {θ : ℝ} (h : RayHit u v θ) : RayHit v u θ := by
  obtain ⟨s,R,hs0,hs1,hR,he⟩ := h
  refine ⟨1-s,R,by linarith,by linarith,hR,?_⟩
  rw [blend_reverse,show 1-(1-s)=s by ring]
  exact he

theorem AvoidsOrigin.left {u v : Point} (h : AvoidsOrigin u v) : 0 < length u := by
  simpa [blend] using h 1 (by norm_num) le_rfl

theorem AvoidsOrigin.right {u v : Point} (h : AvoidsOrigin u v) : 0 < length v := by
  simpa [blend] using h 0 le_rfl (by norm_num)

/-- On the nonzero segment, collinear endpoint vectors must point in the
same direction. The excluded alternative explicitly constructs zero as a
convex combination of the two original endpoints. -/
theorem same_ray_of_avoidsOrigin {u v : Point}
    (havoid : AvoidsOrigin u v) (hc : cross u v = 0) :
    ∃ s : ℝ, 0 < s ∧ v = vsmul s u := by
  have hu := havoid.left
  have hU : 0 < sqNorm u := by
    rw [← length_sq]
    exact sq_pos_of_pos hu
  let s := dot u v / sqNorm u
  have heq : v = vsmul s u := by
    apply Prod.ext
    · change v.1 = s*u.1
      dsimp [s]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (ne_of_gt hU)).mpr
      have hid : sqNorm u*v.1 = dot u v*u.1-cross u v*u.2 := by
        unfold sqNorm dot cross
        ring
      rw [hc,zero_mul,sub_zero] at hid
      nlinarith
    · change v.2 = s*u.2
      dsimp [s]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (ne_of_gt hU)).mpr
      have hid : sqNorm u*v.2 = dot u v*u.2+cross u v*u.1 := by
        unfold sqNorm dot cross
        ring
      rw [hc,zero_mul,add_zero] at hid
      nlinarith
  have hs : 0 < s := by
    by_contra! hs
    have hden : 0 < 1-s := by linarith
    let t := -s/(1-s)
    have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hs) hden.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_one hden).mpr
      linarith
    have hpoint : blend t u v = (0,0) := by
      rw [heq]
      apply Prod.ext <;> dsimp [blend,vsmul,t] <;>
        field_simp [ne_of_gt hden] <;> ring
    have hp := havoid t ht0 ht1
    rw [hpoint] at hp
    norm_num [length,sqNorm] at hp
  exact ⟨s,hs,heq⟩

/-- A phase in a half-open full turn is uniquely determined by a nonzero
physical vector. This is the same circle parametrization used by the true
boundary-owner cycle. -/
theorem phase_unique {R a b : ℝ} (hR : 0 < R)
    (ha : a ∈ Set.Ico (0 : ℝ) (2*Real.pi))
    (hb : b ∈ Set.Ico (0 : ℝ) (2*Real.pi))
    (he : polarPoint R a = polarPoint R b) : a = b := by
  have hpi : 0 < 2*Real.pi := by positivity
  have hpi0 : 2*Real.pi ≠ 0 := ne_of_gt hpi
  have hcos : Real.cos a = Real.cos b := by
    have h := congrArg Prod.fst he
    exact mul_left_cancel₀ (ne_of_gt hR) h
  have hsin : Real.sin a = Real.sin b := by
    have h := congrArg Prod.snd he
    exact mul_left_cancel₀ (ne_of_gt hR) h
  have hunit : Geometry.UnitDiskVoronoi.boundaryPoint (a/(2*Real.pi)) =
      Geometry.UnitDiskVoronoi.boundaryPoint (b/(2*Real.pi)) := by
    have h1 : 2*Real.pi*(a/(2*Real.pi)) = a := by field_simp [hpi0]
    have h2 : 2*Real.pi*(b/(2*Real.pi)) = b := by field_simp [hpi0]
    simp only [Geometry.UnitDiskVoronoi.boundaryPoint,h1,h2,hcos,hsin]
  have ha' : a/(2*Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 hpi.le,(div_le_one hpi).mpr ha.2.le⟩
  have hb' : b/(2*Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb.1 hpi.le,(div_le_one hpi).mpr hb.2.le⟩
  rcases Geometry.UnitDiskVoronoi.boundaryPoint_eq_turn_period ha' hb' hunit with
    h | ⟨h0,h1⟩ | ⟨h1,h0⟩
  · have hh := congrArg (fun x : ℝ => x*(2*Real.pi)) h
    simpa only [div_mul_cancel₀ _ hpi0] using hh
  · have ht : b/(2*Real.pi) < 1 := (div_lt_one hpi).mpr hb.2
    rw [h1] at ht
    exact False.elim ((lt_irrefl 1) ht)
  · have ht : a/(2*Real.pi) < 1 := (div_lt_one hpi).mpr ha.2
    rw [h1] at ht
    exact False.elim ((lt_irrefl 1) ht)

private theorem positive_phase_below_cut {u v : Point} {a : ℝ}
    (hc : 0 < cross u v)
    (ha : a ∈ Set.Ico (0 : ℝ) (2*Real.pi))
    (hu : u = polarPoint (length u) a)
    (hmiss : ¬ RayHit u v 0) : a+angle u v < 2*Real.pi := by
  have hv := second_endpoint_phase hc hu
  by_contra! hbad
  rcases eq_or_lt_of_le hbad with heq | hlt
  · apply hmiss
    refine ⟨0,length v,le_rfl,by norm_num,(lengths_pos_of_cross_pos hc).2,?_⟩
    simpa [blend,← heq,polarPoint] using hv
  · have hcone : PositiveCone u v (unit (2*Real.pi)) :=
      unit_mem_positiveCone hc hu ⟨ha.2,hlt⟩
    obtain ⟨t,s,ht,hs,hpoint⟩ := positiveCone_as_open_segment hcone
    have hp : polarPoint 1 (2*Real.pi) = vsmul s (blend t u v) := by
      simpa only [unit,blend,vadd,vsmul] using hpoint
    have hx : 1 = s*(blend t u v).1 := by
      simpa only [polarPoint,vsmul,Real.cos_two_pi,mul_one] using congrArg Prod.fst hp
    have hy : 0 = s*(blend t u v).2 := by
      simpa only [polarPoint,vsmul,Real.sin_two_pi,mul_zero] using congrArg Prod.snd hp
    have hid : blend t u v = polarPoint (1/s) 0 := by
      simp only [polarPoint,Real.cos_zero,Real.sin_zero,mul_one,mul_zero]
      apply Prod.ext
      · dsimp only
        apply (eq_div_iff (ne_of_gt hs)).mpr
        nlinarith [hx]
      · dsimp only
        exact (mul_eq_zero.mp hy.symm).resolve_left (ne_of_gt hs)
    exact hmiss ⟨t,1/s,ht.1.le,ht.2.le,one_div_pos.mpr hs,hid⟩

/-- If the cut ray is absent from the entire segment, its signed angular
weight is the difference of the two physical phases in that cut interval. -/
theorem weight_eq_phase_difference {u v : Point} {a b : ℝ}
    (havoid : AvoidsOrigin u v)
    (ha : a ∈ Set.Ico (0 : ℝ) (2*Real.pi))
    (hb : b ∈ Set.Ico (0 : ℝ) (2*Real.pi))
    (hu : u = polarPoint (length u) a)
    (hv : v = polarPoint (length v) b)
    (hmiss : ¬ RayHit u v 0) : weight u v = b-a := by
  rcases lt_trichotomy (cross u v) 0 with hneg | hzero | hpos
  · have hrev : 0 < cross v u := by rw [cross_swap]; linarith
    have hmiss' : ¬ RayHit v u 0 := fun h => hmiss h.reverse
    have hupper := positive_phase_below_cut hrev hb hv hmiss'
    have hphase := second_endpoint_phase hrev hv
    have heq : a = b+angle v u := phase_unique havoid.left ha
      ⟨add_nonneg hb.1 (angle_mem_Icc v u).1,hupper⟩ (hu.symm.trans hphase)
    rw [angle_symm v u] at heq
    rw [weight_of_neg hneg]
    linarith
  · obtain ⟨s,hs,hscale⟩ := same_ray_of_avoidsOrigin havoid hzero
    have hlen : length v = s*length u := by
      rw [hscale,length_vsmul_nonneg s u hs.le]
    have hphase : v = polarPoint (length v) a := by
      calc
        v = vsmul s u := hscale
        _ = vsmul s (polarPoint (length u) a) := congrArg (vsmul s) hu
        _ = polarPoint (s*length u) a := by
          apply Prod.ext <;> simp only [vsmul,polarPoint] <;> ring
        _ = polarPoint (length v) a := by rw [hlen]
    have heq := phase_unique havoid.right hb ha (hv.symm.trans hphase)
    rw [weight_of_zero hzero,heq]
    ring
  · have hupper := positive_phase_below_cut hpos ha hu hmiss
    have hphase := second_endpoint_phase hpos hu
    have heq : b = a+angle u v := phase_unique havoid.right hb
      ⟨add_nonneg ha.1 (angle_mem_Icc u v).1,hupper⟩ (hv.symm.trans hphase)
    rw [weight_of_pos hpos]
    linarith

def rotate (θ : ℝ) (p : Point) : Point :=
  (Real.cos θ*p.1-Real.sin θ*p.2,Real.sin θ*p.1+Real.cos θ*p.2)

theorem rotate_sqNorm (θ : ℝ) (p : Point) : sqNorm (rotate θ p) = sqNorm p := by
  have hid : sqNorm (rotate θ p) =
      ((Real.cos θ)^2+(Real.sin θ)^2)*sqNorm p := by
    unfold sqNorm rotate
    ring
  rw [hid,Real.cos_sq_add_sin_sq,one_mul]

theorem rotate_length (θ : ℝ) (p : Point) : length (rotate θ p) = length p := by
  unfold length
  rw [rotate_sqNorm]

theorem rotate_cross (θ : ℝ) (u v : Point) :
    cross (rotate θ u) (rotate θ v) = cross u v := by
  have hid : cross (rotate θ u) (rotate θ v) =
      ((Real.cos θ)^2+(Real.sin θ)^2)*cross u v := by
    unfold cross rotate
    ring
  rw [hid,Real.cos_sq_add_sin_sq,one_mul]

theorem rotate_dot (θ : ℝ) (u v : Point) : dot (rotate θ u) (rotate θ v) = dot u v := by
  have hid : dot (rotate θ u) (rotate θ v) =
      ((Real.cos θ)^2+(Real.sin θ)^2)*dot u v := by
    unfold dot rotate
    ring
  rw [hid,Real.cos_sq_add_sin_sq,one_mul]

theorem rotate_weight (θ : ℝ) (u v : Point) :
    weight (rotate θ u) (rotate θ v) = weight u v := by
  simp only [weight,angle,rotate_cross,rotate_dot,rotate_length]

theorem rotate_blend (θ s : ℝ) (u v : Point) :
    rotate θ (blend s u v) = blend s (rotate θ u) (rotate θ v) := by
  unfold rotate blend
  ext <;> ring

theorem rotate_neg_cancel (θ : ℝ) (u : Point) : rotate θ (rotate (-θ) u) = u := by
  have hcircle := Real.cos_sq_add_sin_sq θ
  have heq : rotate θ (rotate (-θ) u) =
      vsmul ((Real.cos θ)^2+(Real.sin θ)^2) u := by
    apply Prod.ext <;> simp only [rotate,vsmul,Real.cos_neg,Real.sin_neg] <;> ring
  rw [heq,hcircle]
  simp [vsmul]

theorem rotate_polar (θ R a : ℝ) : rotate θ (polarPoint R a) = polarPoint R (a+θ) := by
  unfold rotate polarPoint
  rw [Real.cos_add,Real.sin_add]
  ext <;> ring

theorem avoidsOrigin_rotate (θ : ℝ) {u v : Point} (h : AvoidsOrigin u v) :
    AvoidsOrigin (rotate θ u) (rotate θ v) := by
  intro s hs0 hs1
  rw [← rotate_blend,rotate_length]
  exact h s hs0 hs1

theorem rayHit_of_rotated {θ : ℝ} {u v : Point}
    (h : RayHit (rotate (-θ) u) (rotate (-θ) v) 0) : RayHit u v θ := by
  obtain ⟨s,R,hs0,hs1,hR,he⟩ := h
  have hrot := congrArg (rotate θ) he
  rw [rotate_blend,rotate_neg_cancel,rotate_neg_cancel,rotate_polar,zero_add] at hrot
  exact ⟨s,R,hs0,hs1,hR,hrot⟩

/-- A missing ray provides one consistent polar branch at all vertices.
Every edge is a difference on that branch, so its cyclic sum is zero. -/
theorem cycle_weight_zero_of_missing_ray {n : ℕ} (v : Fin n → Point)
    (havoid : ∀ i,AvoidsOrigin (v i) (v (finRotate n i)))
    {θ : ℝ} (hmiss : ∀ i,¬ RayHit (v i) (v (finRotate n i)) θ) :
    (∑ i,weight (v i) (v (finRotate n i))) = 0 := by
  classical
  let vr : Fin n → Point := fun i => rotate (-θ) (v i)
  have hrAvoid (i : Fin n) : AvoidsOrigin (vr i) (vr (finRotate n i)) :=
    avoidsOrigin_rotate (-θ) (havoid i)
  have hrMiss (i : Fin n) : ¬ RayHit (vr i) (vr (finRotate n i)) 0 :=
    fun h => hmiss i (rayHit_of_rotated h)
  have hex (i : Fin n) : ∃ a, a ∈ Set.Ico (0 : ℝ) (2*Real.pi) ∧
      vr i = polarPoint (length (vr i)) a := exists_phase (hrAvoid i).left
  let phase : Fin n → ℝ := fun i => Classical.choose (hex i)
  have hphase (i : Fin n) : phase i ∈ Set.Ico (0 : ℝ) (2*Real.pi) ∧
      vr i = polarPoint (length (vr i)) (phase i) := Classical.choose_spec (hex i)
  have hedge (i : Fin n) :
      weight (v i) (v (finRotate n i)) = phase (finRotate n i)-phase i := by
    rw [← rotate_weight (-θ)]
    exact weight_eq_phase_difference (hrAvoid i) (hphase i).1
      (hphase (finRotate n i)).1 (hphase i).2 (hphase (finRotate n i)).2 (hrMiss i)
  simp_rw [hedge]
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ i : Fin n,phase (finRotate n i)) = ∑ i : Fin n,phase i :=
    Equiv.sum_comp (finRotate n) phase
  rw [hsum,sub_self]

theorem nonzero_cycle_meets_every_ray {n : ℕ} (v : Fin n → Point)
    (havoid : ∀ i,AvoidsOrigin (v i) (v (finRotate n i)))
    (hsum : (∑ i,weight (v i) (v (finRotate n i))) ≠ 0) :
    ∀ θ : ℝ, ∃ i : Fin n, ∃ s R : ℝ,
      0 ≤ s ∧ s ≤ 1 ∧ 0 < R ∧ blend s (v i) (v (finRotate n i)) = polarPoint R θ := by
  intro θ
  by_contra! h
  have hmiss (i : Fin n) : ¬ RayHit (v i) (v (finRotate n i)) θ := by
    rintro ⟨s,R,hs0,hs1,hR,he⟩
    exact h i s R hs0 hs1 hR he
  exact hsum (cycle_weight_zero_of_missing_ray v havoid hmiss)

end
end DiskCovering.N15.Lower.Classification.SignedAngle
