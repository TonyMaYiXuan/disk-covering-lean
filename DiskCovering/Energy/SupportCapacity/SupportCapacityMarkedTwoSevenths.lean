module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
public import DiskCovering.Energy.Analytic.ArccosConcavity

@[expose] public section

/-!
# Concavity of the marked J/M capacities

The marked domain is the actual radial sublevel set T ≤ 3 inside the physical
arc interval.  Convexity of that sublevel set is proved from the actual radial
convexity.  The arccosine endpoint is included by continuity.
-/

namespace DiskCovering.Energy.SupportCapacity.MarkedCalculus

open DiskCovering.Energy.SupportCapacity.RadialCalculus DiskCovering.Energy.SupportCapacity.CapacityCalculus

noncomputable section

def physical (r : ℝ) : Set ℝ := Set.Icc 0 (Real.arcsin r / Real.pi)
def markedDomain (r : ℝ) : Set ℝ := {a | a ∈ physical r ∧ radial r a ≤ 3}

theorem radial_convexOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConvexOn ℝ (physical r) (radial r) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (continuous_radial r).continuousOn
    (fun a ha => (hasDerivAt_radial (ne_of_gt hr)
      (interior_bounds hr hr' ha).2.2).hasDerivWithinAt)
    (fun a ha => (DiskCovering.Energy.SupportCapacity.RadialCalculus.hasDerivAt_radialFirst (ne_of_gt hr)
      (interior_bounds hr hr' ha).2.2).hasDerivWithinAt)
  intro a ha
  have hh := radialSecond_gt_twice_square hr hr' ha
  nlinarith [sq_nonneg (radialFirst r a)]

theorem radial_monotoneOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    MonotoneOn (radial r) (physical r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (continuous_radial r).continuousOn
    (fun a ha => (hasDerivAt_radial (ne_of_gt hr)
      (interior_bounds hr hr' ha).2.2).hasDerivWithinAt)
  intro a ha
  obtain ⟨hs, hc, hrad⟩ := interior_bounds hr hr' ha
  have ht := radial_lower hr hr' hc.le hrad.le
  have ht0 : 0 ≤ radial r a := by linarith
  change 0 ≤ Real.pi * Real.sin (Real.pi * a) * radial r a / radialRoot r a
  exact div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hs.le) ht0) (Real.sqrt_nonneg _)

theorem markedDomain_convex {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    Convex ℝ (markedDomain r) := by
  intro x hx y hy a b ha hb hab
  have hp := (convex_Icc (0 : ℝ) (Real.arcsin r / Real.pi)) hx.1 hy.1 ha hb hab
  have ht := (radial_convexOn hr hr').2 hx.1 hy.1 ha hb hab
  refine ⟨hp, ?_⟩
  simp only [smul_eq_mul] at ht hab ⊢
  have hx' := mul_le_mul_of_nonneg_left hx.2 ha
  have hy' := mul_le_mul_of_nonneg_left hy.2 hb
  nlinarith

theorem radial_convexOn_marked {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConvexOn ℝ (markedDomain r) (radial r) :=
  ⟨markedDomain_convex hr hr', fun _ hx _ hy _ _ ha hb hab =>
    (radial_convexOn hr hr').2 hx.1 hy.1 ha hb hab⟩

theorem convex_monotone_comp {S T : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ S f) (hg : ConvexOn ℝ T g)
    (hmono : MonotoneOn g T) (hmap : Set.MapsTo f S T) :
    ConvexOn ℝ S (fun x => g (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := hf.1 hx hy ha hb hab
  have hmid := hg.1 (hmap hx) (hmap hy) ha hb hab
  have hconv := hf.2 hx hy ha hb hab
  have hconc := hg.2 (hmap hx) (hmap hy) ha hb hab
  exact (hmono (hmap hxy) hmid hconv).trans hconc

def acosFirst (x : ℝ) : ℝ := -1 / Real.sqrt (1 - x ^ 2)

theorem hasDerivAt_acos {x : ℝ} (hx : 0 < x ∧ x < 1) :
    HasDerivAt Real.arccos (acosFirst x) x := by
  simpa [acosFirst, div_eq_mul_inv] using Real.hasDerivAt_arccos
    (show x ≠ -1 by linarith) (ne_of_lt hx.2)

def lensInner (t : ℝ) : ℝ := t / 4 + 3 / (4 * t)
def lensInnerFirst (t : ℝ) : ℝ := (1 - 3 / t ^ 2) / 4
def lensInnerSecond (t : ℝ) : ℝ := 3 / (2 * t ^ 3)

theorem lensInner_eq_fraction {t : ℝ} (ht : t ≠ 0) :
    lensInner t = (t ^ 2 + 3) / (4 * t) := by
  unfold lensInner
  field_simp [ht]

theorem hasDerivAt_lensInner {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt lensInner (lensInnerFirst t) t := by
  have hd := ((hasDerivAt_id t).div_const 4).add
    ((hasDerivAt_const t 3).div ((hasDerivAt_id t).const_mul 4)
      (mul_ne_zero (by norm_num) ht))
  convert hd using 1 <;> try rfl
  dsimp [lensInnerFirst]
  field_simp [ht]; ring

theorem hasDerivAt_lensInnerFirst {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt lensInnerFirst (lensInnerSecond t) t := by
  have hd := ((hasDerivAt_const t 1).sub
    ((hasDerivAt_const t 3).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht))).div_const 4
  convert hd using 1 <;> try rfl
  dsimp [lensInnerSecond]
  field_simp [ht]; ring

theorem lensInner_monotoneOn : MonotoneOn lensInner (Set.Icc (5 / 2 : ℝ) 3) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t ht => (hasDerivAt_lensInner (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_lensInner (by
      have : 5 / 2 < t ∧ t < 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      linarith)).hasDerivWithinAt)
  intro t ht
  have ht' : 5 / 2 < t ∧ t < 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ht
  have htpos : 0 < t := by linarith [ht'.1]
  have hsq : 0 < t ^ 2 := by positivity
  have hh : 3 / t ^ 2 ≤ (1 : ℝ) := (div_le_one hsq).mpr (by nlinarith)
  dsimp [lensInnerFirst]
  linarith

theorem lensInner_convexOn : ConvexOn ℝ (Set.Icc (5 / 2 : ℝ) 3) lensInner := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun t ht => (hasDerivAt_lensInner (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => (hasDerivAt_lensInner (by
      have : 5 / 2 < t ∧ t < 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      linarith)).hasDerivWithinAt)
    (fun t ht => (hasDerivAt_lensInnerFirst (by
      have : 5 / 2 < t ∧ t < 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ht
      linarith)).hasDerivWithinAt)
  intro t ht
  have ht' : 5 / 2 < t ∧ t < 3 := by simpa only [interior_Icc, Set.mem_Ioo] using ht
  have htpos : 0 < t := by linarith [ht'.1]
  unfold lensInnerSecond
  positivity

theorem lensInner_range {t : ℝ} (ht : t ∈ Set.Icc (5 / 2 : ℝ) 3) :
    lensInner t ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 : 0 < t := by linarith [ht.1]
  constructor
  · unfold lensInner
    positivity
  · have hh := lensInner_monotoneOn ht (show (3 : ℝ) ∈ Set.Icc (5 / 2) 3 by norm_num) ht.2
    norm_num [lensInner] at hh
    exact hh

def markedSingle (r a : ℝ) : ℝ :=
  (single r a + Real.arccos ((radial r a - 1) / 2) / Real.pi) / 2
def markedDouble (r a : ℝ) : ℝ :=
  Real.arccos (lensInner (radial r a)) / Real.pi + 1 / 6

theorem markedSingle_eq_fraction (r a : ℝ) :
    markedSingle r a = (Real.arcsin (1 / (radial r a - 1)) +
      Real.arccos ((radial r a - 1) / 2)) / (2 * Real.pi) := by
  unfold markedSingle single outer
  ring

theorem markedDouble_eq_fraction {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ physical r) :
    markedDouble r a =
      Real.arccos ((radial r a ^ 2 + 3) / (4 * radial r a)) / Real.pi + 1 / 6 := by
  have ht := closed_radial_lower hr hr' ha
  unfold markedDouble
  rw [lensInner_eq_fraction (by linarith)]

theorem markedSingle_concaveOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConcaveOn ℝ (markedDomain r) (markedSingle r) := by
  have hdom := markedDomain_convex hr hr'
  have hinner : ConvexOn ℝ (markedDomain r) (fun a => (radial r a - 1) / 2) := by
    refine ⟨hdom, ?_⟩
    intro x hx y hy a b ha hb hab
    have ht := (radial_convexOn_marked hr hr').2 hx hy ha hb hab
    simp only [smul_eq_mul] at ht hab ⊢
    linarith
  have hmap : Set.MapsTo (fun a => (radial r a - 1) / 2)
      (markedDomain r) (Set.Icc (0 : ℝ) 1) := by
    intro a ha
    have ht := closed_radial_lower hr hr' ha.1
    constructor <;> linarith [ha.2]
  have hac := Analytic.ArccosConcavity.comp_convex hinner hmap
  refine ⟨hdom, ?_⟩
  intro x hx y hy a b ha hb hab
  have hF := (single_concaveOn hr hr').2 hx.1 hy.1 ha hb hab
  have hA := hac.2 hx hy ha hb hab
  have hA' := div_le_div_of_nonneg_right hA Real.pi_pos.le
  simp only [smul_eq_mul] at hF hA' hab ⊢
  dsimp [markedSingle]
  have hA'' :
      a * (Real.arccos ((radial r x - 1) / 2) / Real.pi) +
      b * (Real.arccos ((radial r y - 1) / 2) / Real.pi) ≤
      Real.arccos ((radial r (a * x + b * y) - 1) / 2) / Real.pi := by
    calc
      _ = (a * Real.arccos ((radial r x - 1) / 2) +
        b * Real.arccos ((radial r y - 1) / 2)) / Real.pi := by ring
      _ ≤ _ := hA'
  nlinarith

theorem markedDouble_concaveOn {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7) :
    ConcaveOn ℝ (markedDomain r) (markedDouble r) := by
  have hdom := markedDomain_convex hr hr'
  have hmapT : Set.MapsTo (radial r) (markedDomain r) (Set.Icc (5 / 2 : ℝ) 3) := by
    intro a ha
    exact ⟨closed_radial_lower hr hr' ha.1, ha.2⟩
  have hinner := convex_monotone_comp (radial_convexOn_marked hr hr')
    lensInner_convexOn lensInner_monotoneOn hmapT
  have hmap : Set.MapsTo (fun a => lensInner (radial r a))
      (markedDomain r) (Set.Icc (0 : ℝ) 1) := fun _ ha => lensInner_range (hmapT ha)
  have hac := Analytic.ArccosConcavity.comp_convex hinner hmap
  refine ⟨hdom, ?_⟩
  intro x hx y hy a b ha hb hab
  have hA := hac.2 hx hy ha hb hab
  have hA' := div_le_div_of_nonneg_right hA Real.pi_pos.le
  simp only [smul_eq_mul] at hA' hab ⊢
  dsimp [markedDouble]
  have hA'' :
      a * (Real.arccos (lensInner (radial r x)) / Real.pi) +
      b * (Real.arccos (lensInner (radial r y)) / Real.pi) ≤
      Real.arccos (lensInner (radial r (a * x + b * y))) / Real.pi := by
    calc
      _ = (a * Real.arccos (lensInner (radial r x)) +
        b * Real.arccos (lensInner (radial r y))) / Real.pi := by ring
      _ ≤ _ := hA'
  nlinarith

def markedSingleFirst (r a : ℝ) : ℝ :=
  (singleFirst r a + acosFirst ((radial r a - 1) / 2) *
    (radialFirst r a / 2) / Real.pi) / 2
def markedDoubleFirst (r a : ℝ) : ℝ :=
  acosFirst (lensInner (radial r a)) * lensInnerFirst (radial r a) *
    radialFirst r a / Real.pi

theorem hasDerivAt_markedSingle {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (physical r)) (ht : radial r a < 3) :
    HasDerivAt (markedSingle r) (markedSingleFirst r a) a := by
  have hmin := closed_radial_lower hr hr' (interior_subset ha)
  have harg : 0 < (radial r a - 1) / 2 ∧ (radial r a - 1) / 2 < 1 := by
    constructor <;> linarith
  have hT := hasDerivAt_radial (ne_of_gt hr) (interior_bounds hr hr' ha).2.2
  have hA := (hasDerivAt_acos harg).comp a ((hT.sub_const 1).div_const 2)
  exact ((hasDerivAt_single hr hr' ha).add (hA.div_const Real.pi)).div_const 2

theorem hasDerivAt_markedDouble {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 2 / 7)
    (ha : a ∈ interior (physical r)) (ht : radial r a < 3) :
    HasDerivAt (markedDouble r) (markedDoubleFirst r a) a := by
  let t := radial r a
  have hmin : 5 / 2 ≤ t := closed_radial_lower hr hr' (interior_subset ha)
  have ht0 : 0 < t := by linarith
  have harg : 0 < lensInner t ∧ lensInner t < 1 := by
    constructor
    · unfold lensInner
      positivity
    · have hpoly : t ^ 2 - 4 * t + 3 < 0 := by
        have hh := mul_neg_of_pos_of_neg (show 0 < t - 1 by linarith)
          (show t - 3 < 0 from sub_neg.mpr ht)
        nlinarith
      rw [lensInner_eq_fraction (ne_of_gt ht0)]
      apply (div_lt_one (by positivity : 0 < 4 * t)).mpr
      linarith
  have hT := hasDerivAt_radial (ne_of_gt hr) (interior_bounds hr hr' ha).2.2
  have hInner := (hasDerivAt_lensInner (ne_of_gt ht0)).comp a hT
  have hA := (hasDerivAt_acos harg).comp a hInner
  convert (hA.div_const Real.pi).add_const (1 / 6) using 1 <;> try rfl
  dsimp [markedDoubleFirst, t]
  ring

end

end DiskCovering.Energy.SupportCapacity.MarkedCalculus
