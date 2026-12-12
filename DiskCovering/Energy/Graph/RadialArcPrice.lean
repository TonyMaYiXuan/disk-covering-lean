module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityThird
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

/-! Concavity of a priced pair of unequal angular caps, in the near-cap
coordinate. The cutoff and the two cap radii are parameters. -/

namespace DiskCovering.Energy.Graph.RadialArcPrice

open Set DiskCovering.Energy.SupportCapacity
noncomputable section

def capCos (d R : ℝ) : ℝ := (1 + R^2 - d^2)/(2*R)
def cap (d R : ℝ) : ℝ := Real.arccos (capCos d R)/Real.pi
def capacity (u R : ℝ) : ℝ := Real.arcsin (u/(R-u))/Real.pi
def score (u v p R : ℝ) : ℝ := capacity u R + p*(cap u R + cap v R)/2

/-- The near cap grows on the radial interval; the far cap shrinks there. -/
structure Branch (u v cut : ℝ) : Prop where
  near_pos : 0 < u
  near_lt : u < 1/3
  near_le_far : u ≤ v
  far_lt : v < 1
  cut_ge : 1-u ≤ cut
  near_square : cut^2 < 1-u^2
  far_square : 1-v^2 ≤ (1-u)^2

theorem Branch.cut_le_one {u v cut : ℝ} (b : Branch u v cut) : cut ≤ 1 := by
  by_contra! h
  nlinarith [b.near_square, sq_nonneg u, sq_nonneg (cut-1)]

theorem capCos_range {d R : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (hR : R ∈ Icc (1-d) 1) : capCos d R ∈ Icc 0 1 := by
  have hpos : 0 < R := by linarith [hR.1]
  have hd2 : 0 < 1-d^2 := by nlinarith [mul_pos (sub_pos.mpr hd') (by linarith : 0 < 1+d)]
  have hsq := mul_le_mul (show 1-R ≤ d by linarith [hR.1])
    (show 1-R ≤ d by linarith [hR.1]) (by linarith [hR.2]) hd
  constructor
  · exact div_nonneg (by nlinarith [sq_nonneg R]) (by positivity)
  · apply (div_le_iff₀ (show 0 < 2*R by positivity)).2
    nlinarith

private theorem capCos_sub {d x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    capCos d y - capCos d x = (y-x)*(x*y-(1-d^2))/(2*x*y) := by
  unfold capCos
  field_simp [hx, hy]
  ring

theorem near_cap_strictMono {u v cut : ℝ} (b : Branch u v cut) :
    StrictMonoOn (cap u) (Icc (1-u) cut) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1, b.near_lt]
  have hy0 : 0 < y := hx0.trans hxy
  have hxy' := mul_le_mul hx.2 hy.2 hy0.le (hx0.le.trans hx.2)
  have hd : capCos u y < capCos u x := by
    apply sub_neg.mp
    rw [capCos_sub hx0.ne' hy0.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by nlinarith [b.near_square]))
      (by positivity)
  have hrange (z : ℝ) (hz : z ∈ Icc (1-u) cut) :=
    capCos_range b.near_pos.le (by linarith [b.near_lt]) ⟨hz.1,hz.2.trans b.cut_le_one⟩
  apply (div_lt_div_iff_of_pos_right Real.pi_pos).2
  exact Real.strictAntiOn_arccos
    ⟨by linarith [(hrange y hy).1], (hrange y hy).2⟩
    ⟨by linarith [(hrange x hx).1], (hrange x hx).2⟩ hd

private theorem far_cos_monotone {u v cut : ℝ} (b : Branch u v cut) :
    MonotoneOn (capCos v) (Icc (1-u) cut) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by linarith [hx.1, b.near_lt]
  have hy0 : 0 < y := hx0.trans_le hxy
  have hxy' := mul_le_mul hx.1 hy.1 (by linarith [b.near_lt] : 0 ≤ 1-u) hx0.le
  apply sub_nonneg.mp
  rw [capCos_sub hx0.ne' hy0.ne']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith [b.far_square]))
    (by positivity)

theorem far_cap_antitone {u v cut : ℝ} (b : Branch u v cut) :
    AntitoneOn (cap v) (Icc (1-u) cut) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (Real.arccos_le_arccos (far_cos_monotone b hx hy hxy)) Real.pi_pos.le

theorem capacity_antitone {u : ℝ} (hu : 0 ≤ u) : AntitoneOn (capacity u) (Ioi u) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hu (sub_pos.mpr hx)
      (sub_le_sub_right hxy u))) Real.pi_pos.le

theorem arccos_concaveOn : ConcaveOn ℝ (Icc (0 : ℝ) 1) Real.arccos := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul] at hab ⊢
  have hx' : Real.arccos x ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(by linarith [Real.arccos_nonneg x, Real.pi_pos]), Real.arccos_le_pi_div_two.mpr hx.1⟩
  have hy' : Real.arccos y ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(by linarith [Real.arccos_nonneg y, Real.pi_pos]), Real.arccos_le_pi_div_two.mpr hy.1⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul, Real.cos_arccos (show -1 ≤ x by linarith [hx.1]) hx.2,
    Real.cos_arccos (show -1 ≤ y by linarith [hy.1]) hy.2] at hc
  have hm := (convex_Icc _ _) hx' hy' ha hb hab
  simp only [smul_eq_mul] at hm
  have hm0 : 0 ≤ a*Real.arccos x+b*Real.arccos y :=
    add_nonneg (mul_nonneg ha (Real.arccos_nonneg x)) (mul_nonneg hb (Real.arccos_nonneg y))
  have hle := Real.arccos_le_arccos hc
  rwa [Real.arccos_cos hm0 (by linarith [hm.2, Real.pi_pos])] at hle

private theorem far_cos_convex {u v cut : ℝ} (b : Branch u v cut) :
    ConvexOn ℝ (Icc (1-u) cut) (capCos v) := by
  have hv0 : 0 < v := b.near_pos.trans_le b.near_le_far
  have hc : 0 ≤ 1-v^2 := by nlinarith [mul_pos (sub_pos.mpr b.far_lt) (by linarith : 0 < 1+v)]
  have hinv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹) := by
    simpa only [zpow_neg, zpow_one] using (convexOn_zpow (-1) : ConvexOn ℝ (Ioi (0 : ℝ)) _)
  have h := (convexOn_id (convex_Ioi (0:ℝ))).add (hinv.smul hc)
  have hh := (h.smul (show (0:ℝ) ≤ 1/2 by norm_num)).subset
    (show Icc (1-u) cut ⊆ Ioi (0 : ℝ) from fun _ hx => by
      exact lt_of_lt_of_le (by linarith [b.near_lt]) hx.1) (convex_Icc _ _)
  refine hh.congr fun x hx => ?_
  have hx0 : x ≠ 0 := by linarith [hx.1, b.near_lt]
  simp only [Pi.add_apply, smul_eq_mul, id_eq]
  unfold capCos
  field_simp
  ring

private theorem near_inverse {u v cut R : ℝ} (b : Branch u v cut)
    (hR : R ∈ Icc (1-u) cut) :
    cap u R ∈ physicalDomain u ∧ outerRadius u (cap u R) = R := by
  have hR0 : 0 < R := by linarith [hR.1, b.near_lt]
  have hRc := mul_le_mul hR.2 hR.2 hR0.le (hR0.le.trans hR.2)
  have hR2 : R^2 ≤ 1-u^2 := by nlinarith [b.near_square]
  have hc := capCos_range b.near_pos.le (by linarith [b.near_lt])
    ⟨hR.1, hR.2.trans b.cut_le_one⟩
  let C := capCos u R
  let θ := Real.arccos C
  have hC : Real.cos θ = C := Real.cos_arccos (by linarith [hc.1]) hc.2
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθh : θ ≤ Real.pi/2 := Real.arccos_le_pi_div_two.mpr hc.1
  have hsq : 1+R^2-u^2 = 2*R*C := by
    have he : (1+R^2-u^2)/(2*R) = C := rfl
    rw [div_eq_iff (show 2*R ≠ 0 by positivity)] at he
    linarith
  have hC' : R ≤ C := by
    by_contra! hn
    have hp := mul_pos (show 0 < 2*R by positivity) (sub_pos.mpr hn)
    nlinarith
  have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin2 : (Real.sin θ)^2 ≤ u^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (C-R)]
  have hsin := nonneg_le_of_sq_le hsin0 b.near_pos.le hsin2
  have hangle := Real.arcsin_le_arcsin hsin
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hθh] at hangle
  refine ⟨⟨div_nonneg hθ0 Real.pi_pos.le, div_le_div_of_nonneg_right hangle Real.pi_pos.le⟩, ?_⟩
  have harg : Real.pi * cap u R = θ := by
    change Real.pi * (θ/Real.pi) = θ
    field_simp [Real.pi_pos.ne']
  have hrad : u^2 - Real.sin θ ^ 2 = (C-R)^2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  unfold outerRadius radialRoot
  rw [harg, hC, hrad, Real.sqrt_sq (sub_nonneg.mpr hC')]
  ring

private theorem normalized_radius {u a : ℝ} (hu : 0 < u) :
    outerRadius u a = u*radialT u a := by
  unfold radialT
  field_simp [hu.ne']

private theorem score_concave {u v cut p : ℝ} (b : Branch u v cut) (hp : 0 ≤ p) :
    ConcaveOn ℝ (Icc (cap u (1-u)) (cap u cut))
      (fun a => basicCapacity .F u a + p*(a + cap v (outerRadius u a))/2) := by
  let S := Icc (cap u (1-u)) (cap u cut)
  have hlo := near_inverse b (show 1-u ∈ Icc (1-u) cut from ⟨le_rfl,b.cut_ge⟩)
  have hhi := near_inverse b (show cut ∈ Icc (1-u) cut from ⟨b.cut_ge,le_rfl⟩)
  have hS : S ⊆ physicalDomain u :=
    fun _ hx => ⟨hlo.1.1.trans hx.1, hx.2.trans hhi.1.2⟩
  have hprops := SupportCapacity.ThirdRadius.radial_properties b.near_pos b.near_lt
  have hmono : MonotoneOn (outerRadius u) (physicalDomain u) := by
    intro x hx y hy hxy
    rw [normalized_radius b.near_pos (a := x), normalized_radius b.near_pos (a := y)]
    exact mul_le_mul_of_nonneg_left (hprops.2.monotoneOn hx hy hxy) b.near_pos.le
  have hmap : MapsTo (outerRadius u) S (Icc (1-u) cut) := by
    intro a ha
    exact ⟨hlo.2 ▸ hmono hlo.1 (hS ha) ha.1, hhi.2 ▸ hmono (hS ha) hhi.1 ha.2⟩
  have hR : ConvexOn ℝ S (outerRadius u) :=
    ((hprops.1.smul b.near_pos.le).subset hS (convex_Icc _ _)).congr
      (fun _ _ => (normalized_radius b.near_pos).symm)
  have hinner : ConvexOn ℝ S (fun a => capCos v (outerRadius u a)) := by
    refine ⟨hR.1, ?_⟩
    intro x hx y hy c d hc hd hcd
    have hxy := hR.1 hx hy hc hd hcd
    have hmid := (convex_Icc (1-u) cut) (hmap hx) (hmap hy) hc hd hcd
    exact (far_cos_monotone b (hmap hxy) hmid (hR.2 hx hy hc hd hcd)).trans
      ((far_cos_convex b).2 (hmap hx) (hmap hy) hc hd hcd)
  have hmap' : MapsTo (fun a => capCos v (outerRadius u a)) S (Icc (0:ℝ) 1) := by
    intro x hx
    exact capCos_range (b.near_pos.le.trans b.near_le_far) b.far_lt
      ⟨by linarith [(hmap hx).1, b.near_le_far], (hmap hx).2.trans b.cut_le_one⟩
  have hfar : ConcaveOn ℝ S (fun a => cap v (outerRadius u a)) := by
    refine ⟨hinner.1, ?_⟩
    intro x hx y hy c d hc hd hcd
    have h := (arccos_concaveOn.2 (hmap' hx) (hmap' hy) hc hd hcd).trans
      (Real.arccos_le_arccos (hinner.2 hx hy hc hd hcd))
    simp only [smul_eq_mul] at h ⊢
    unfold cap
    calc
      _ = (c*Real.arccos (capCos v (outerRadius u x))+
        d*Real.arccos (capCos v (outerRadius u y)))/Real.pi := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h Real.pi_pos.le
  have hf := (SupportCapacity.ThirdRadius.concaveOn_capacity (kind := .F) (by simp [SupportCapacity.ThirdRadius.Admissible])
    b.near_pos b.near_lt).subset hS (convex_Icc _ _)
  have hh := (concaveOn_id (convex_Icc (cap u (1-u)) (cap u cut))).add hfar
  refine (hf.add (hh.smul (by positivity : 0 ≤ p/2))).congr fun a _ => ?_
  simp only [Pi.add_apply, smul_eq_mul, id_eq]
  ring

private theorem score_at_cap {u v cut p R : ℝ} (b : Branch u v cut)
    (hR : R ∈ Icc (1-u) cut) :
    basicCapacity .F u (cap u R) +
      p*(cap u R+cap v (outerRadius u (cap u R)))/2 = score u v p R := by
  rw [(near_inverse b hR).2]
  have hR0 : u < R := by linarith [hR.1, b.near_lt]
  have he : radialT u (cap u R) = R/u := by unfold radialT; rw [(near_inverse b hR).2]
  unfold score capacity basicCapacity profile
  rw [he]
  congr 3
  simp only [SupportCapacity.BasicKind.shift, SupportCapacity.BasicKind.span]
  field_simp [b.near_pos.ne', (sub_pos.mpr hR0).ne']
  ring

private theorem le_of_three_scores {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f)
    {a l m h : ℝ} (ha : a ∈ S) (hl : l ∈ S) (hh : h ∈ S)
    (hlm : l < m) (hmh : m < h) (hleft : f l ≤ f m) (hright : f h ≤ f m) :
    f a ≤ f (max l (min a h)) := by
  by_cases hal : a < l
  · rw [min_eq_left (hal.le.trans (hlm.trans hmh).le), max_eq_left hal.le]
    have hs := hf.slope_anti_adjacent ha (hf.1.ordConnected.out hl hh ⟨hlm.le, hmh.le⟩) hal hlm
    have hz := (div_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hlm.le)).trans hs
    exact sub_nonneg.mp (by simpa using (le_div_iff₀ (sub_pos.mpr hal)).mp hz)
  · by_cases hah : h < a
    · rw [min_eq_right hah.le, max_eq_right (hlm.trans hmh).le]
      have hm : m ∈ S := hf.1.ordConnected.out hl hh ⟨hlm.le, hmh.le⟩
      have hs := hf.slope_anti_adjacent hm ha hmh hah
      have hz := hs.trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hright) (sub_nonneg.mpr hmh.le))
      exact sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hah)).mp hz)
    · rw [min_eq_left (le_of_not_gt hah), max_eq_right (le_of_not_gt hal)]

/-- Three checked values localize the maximum of the continuous score.
The final cap uses monotonicity of the individual components. -/
theorem score_le_bracket {u v cut p R l m h : ℝ} (b : Branch u v cut) (hp : 0 ≤ p)
    (hR : R ∈ Icc (1-u) cut) (hl : l ∈ Icc (1-u) cut) (hh : h ∈ Icc (1-u) cut)
    (hlm : l < m) (hmh : m < h)
    (hleft : score u v p l ≤ score u v p m) (hright : score u v p h ≤ score u v p m) :
    score u v p R ≤ capacity u l+p*(cap u h+cap v l)/2 := by
  have hm : m ∈ Icc (1-u) cut := ⟨hl.1.trans hlm.le, hmh.le.trans hh.2⟩
  have hmono := near_cap_strictMono b
  let f := fun a => basicCapacity .F u a+p*(a+cap v (outerRadius u a))/2
  have hi (x : ℝ) (hx : x ∈ Icc (1-u) cut) :
      cap u x ∈ Icc (cap u (1-u)) (cap u cut) :=
    ⟨hmono.monotoneOn ⟨le_rfl,b.cut_ge⟩ hx hx.1,
      hmono.monotoneOn hx ⟨b.cut_ge,le_rfl⟩ hx.2⟩
  let z := max l (min R h)
  have hlz : l ≤ z := le_max_left _ _
  have hzh : z ≤ h := max_le (hlm.trans hmh).le (min_le_right _ _)
  have hz : z ∈ Icc (1-u) cut := ⟨hl.1.trans hlz, hzh.trans hh.2⟩
  have he : max (cap u l) (min (cap u R) (cap u h)) = cap u z := by
    by_cases hRh : R ≤ h
    · rw [min_eq_left (hmono.monotoneOn hR hh hRh)]
      change max (cap u l) (cap u R) = cap u (max l (min R h))
      rw [min_eq_left hRh]
      rcases le_total R l with H|H
      · rw [max_eq_left H, max_eq_left (hmono.monotoneOn hR hl H)]
      · rw [max_eq_right H, max_eq_right (hmono.monotoneOn hl hR H)]
    · rw [min_eq_right (hmono.monotoneOn hh hR (le_of_not_ge hRh))]
      change max (cap u l) (cap u h) = cap u (max l (min R h))
      rw [min_eq_right (le_of_not_ge hRh), max_eq_right (hlm.trans hmh).le,
        max_eq_right (hmono.monotoneOn hl hh (hlm.trans hmh).le)]
  have heval (x : ℝ) (hx : x ∈ Icc (1-u) cut) : f (cap u x) = score u v p x :=
    score_at_cap b hx
  have hconc : ConcaveOn ℝ (Icc (cap u (1-u)) (cap u cut)) f := score_concave b hp
  have hbound := le_of_three_scores hconc
    (hi R hR) (hi l hl) (hi h hh) (hmono hl hm hlm) (hmono hm hh hmh)
    (by simpa only [heval l hl, heval m hm] using hleft)
    (by simpa only [heval h hh, heval m hm] using hright)
  change f (cap u R) ≤ f _ at hbound
  rw [he, heval R hR, heval z hz] at hbound
  have hc := capacity_antitone b.near_pos.le
    (show l ∈ Ioi u by change u < l; linarith [hl.1, b.near_lt])
    (show z ∈ Ioi u by change u < z; linarith [hz.1, b.near_lt]) hlz
  have hnear := hmono.monotoneOn hz hh hzh
  have hfar := far_cap_antitone b hl hz hlz
  exact hbound.trans (add_le_add hc (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hnear hfar) hp) (by norm_num)))

end
end DiskCovering.Energy.Graph.RadialArcPrice
