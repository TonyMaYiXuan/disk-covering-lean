module

public import DiskCovering.N29.Lower.Classification.MinimumCover
public import DiskCovering.N29.Root.System
public import DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.Classification.MinimumCover
meta import DiskCovering.N29.Root.System
meta import DiskCovering.Geometry.CentralPatch.CentralPatchBarrier
meta import DiskCovering.Geometry.Circle.CircleDiskCapacity

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NineDisk
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle restrictCenters sqNorm unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Set Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators Classical
noncomputable section

/-- A real footprint may consist of a single point. Physical labels that
touch the circle remain in this set even if they never own a Voronoi arc. -/
def touches {n : Nat} (c : Fin n → Point) (r : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ q : Point, sqNorm q = 1 ∧ sqDist q (c i) ≤ r^2

def others {n : Nat} (c : Fin n → Point) (r : ℝ) : Finset (Fin n) :=
  Finset.univ \ touches c r

theorem mem_touches {n : Nat} {c : Fin n → Point} {r : ℝ} {i : Fin n} :
    i ∈ touches c r ↔ ∃ q : Point, sqNorm q = 1 ∧ sqDist q (c i) ≤ r^2 := by
  simp [touches]

theorem mem_others {n : Nat} {c : Fin n → Point} {r : ℝ} {i : Fin n} :
    i ∈ others c r ↔ i ∉ touches c r := by simp [others]

theorem far {n : Nat} {c : Fin n → Point} {r : ℝ} (hr : 0 ≤ r) (i : Fin n)
    (hi : i ∈ touches c r) : 1-r ≤ length (c i) := by
  obtain ⟨q,hq,hd⟩ := mem_touches.mp hi
  have hq' : length q = 1 := by nlinarith [length_sq q,length_nonneg q]
  have hdist := length_le_radius_of_sqDist_le hr hd
  have h := length_vsub_triangle q (c i) (0,0)
  rw [length_vsub_zero, length_vsub_zero, hq'] at h
  linarith

theorem open_core {n : Nat} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    {p : Point} (hp : length p < 1-2*r) : p ∈ diskUnion c r (others c r) := by
  have h1 : length p ≤ 1 := by linarith [hc.1]
  have hu : inUnitDisk p := (unitDisk_iff p).mpr (by nlinarith [length_sq p,length_nonneg p])
  obtain ⟨i,hi⟩ := hc.2 p hu
  refine ⟨i,mem_others.mpr ?_,hi⟩
  intro ha
  have hfar := far hc.1 i ha
  have hnear := length_le_radius_of_sqDist_le hc.1 hi
  have h := length_vsub_triangle (c i) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (c i) p] at h
  linarith

/-- The whole closed disk of radius 1-2r is served by the same original
non-touching labels. Finite closedness applies also on its outer circle. -/
theorem closed_core {n : Nat} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hR : 0 < 1-2*r) {p : Point} (hp : length p ≤ 1-2*r) :
    p ∈ diskUnion c r (others c r) := by
  let S := (fun t : ℝ => vsmul t p) ⁻¹' diskUnion c r (others c r)
  have hs : IsClosed S := (diskUnion_closed _ _ _).preimage (by fun_prop [vsmul])
  have hi : Ico (0 : ℝ) 1 ⊆ S := by
    intro t ht
    apply open_core hc
    rw [length_vsmul_nonneg t p ht.1]
    exact (mul_le_mul_of_nonneg_left hp ht.1).trans_lt (by nlinarith [mul_pos (sub_pos.mpr ht.2) hR])
  have h1 : (1 : ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨by norm_num,le_rfl⟩
  have hm := (hs.closure_subset_iff.mpr hi) h1
  simpa [S,vsmul] using hm

/-- Unit-target normalization of the 5r/2 core. No new center is inserted
when changing scale; equivFin identifies each residual index with its original label. -/
def coreCenters {n : Nat} (c : Fin n → Point) (r : ℝ) :
    Fin (others c r).card → Point :=
  fun i => vsmul (1/((5/2 : ℝ)*r)) (restrictCenters c (others c r) i)

theorem core_cover {n : Nat} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) :
    covers (others c r).card (coreCenters c r) (2/5) := by
  let L := (5/2 : ℝ)*r
  have hL : 0<L := by dsimp [L]; positivity
  have hLt : L < 1-2*r := by
    have hcap : (Root.cap : ℝ) < 2/9 := by norm_num [Root.cap]
    dsimp [L]
    linarith
  refine ⟨by norm_num,?_⟩
  intro p hp
  have hp' : length p ≤ 1 := length_le_of_sq_le (by norm_num) (by simpa using (unitDisk_iff p).mp hp)
  have hlen : length (vsmul L p) ≤ 1-2*r := by
    rw [length_vsmul_nonneg L p hL.le]
    exact (mul_le_of_le_one_right hL.le hp').trans hLt.le
  obtain ⟨i,hi,hd⟩ := closed_core hc (hL.trans hLt) hlen
  let j := (others c r).equivFin ⟨i,hi⟩
  refine ⟨j,?_⟩
  have hj : coreCenters c r j = vsmul (1/L) (c i) := by simp [coreCenters,j,L,restrictCenters]
  have heq : sqDist p (vsmul (1/L) (c i)) = sqDist (vsmul L p) (c i)/L^2 := by
    unfold sqDist vsmul
    field_simp [hL.ne']
  rw [hj,heq]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
  dsimp [L]
  nlinarith only [hd]

/-- Explicit remaining obstruction, expressed in the project's original
unit-target normalization. The target of radius 5/2 is scaled by 2/5. -/
def Obstruction : Prop := ¬ feasible 9 (2/5)

theorem ten_nonboundary {n : Nat} {c : Fin n → Point} {r : ℝ}
    (obstruction : Obstruction) (hc : covers n c r) (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) :
    10 ≤ (others c r).card := by
  by_contra! h
  apply obstruction
  exact feasible_pad (by omega : (others c r).card ≤ 9) ⟨_,core_cover hc hr hU⟩

/-- Charge only actual footprints. AM-GM at d = sqrt(1-r²) uniformly bounds
the width of each such disk, including tangency. -/
theorem width_le {r d : ℝ} (hr : 0 ≤ r) (h1 : r<1) (hd : 0<d) :
    Geometry.Circle.CircleDiskCapacity.width 1 r d ≤ Real.arcsin r / Real.pi := by
  unfold Geometry.Circle.CircleDiskCapacity.width
  have he : Real.arccos (Real.sqrt (1-r^2)) = Real.arcsin r := by
    rw [← Real.cos_arcsin]
    apply Real.arccos_cos (Real.arcsin_nonneg.mpr hr)
    linarith [Real.arcsin_le_pi_div_two r,Real.pi_pos]
  rw [← he]
  apply div_le_div_of_nonneg_right (Real.arccos_le_arccos ?_) Real.pi_pos.le
  apply (le_div_iff₀ (by positivity : 0 < 2*d*1)).mpr
  have hs := Real.sq_sqrt (show 0≤1-r^2 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+r by linarith)])
  nlinarith [sq_nonneg (d-Real.sqrt (1-r^2))]

theorem footprint_budget {n : Nat} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (h1 : r<1) :
    Real.pi ≤ ((touches c r).card : ℝ)*Real.arcsin r := by
  let T := touches c r
  have hpos (i : T) : 0<length (c i.1) := by linarith [far hc.1 i.1 i.2]
  have boundary : ∀ p, sqNorm p = (1 : ℝ)^2 → ∃ i : T, sqDist p (c i.1) ≤ r^2 := by
    intro p hp
    have hp' : sqNorm p = 1 := by simpa using hp
    obtain ⟨i,hi⟩ := hc.2 p ((unitDisk_iff _).mpr hp'.le)
    exact ⟨⟨i,mem_touches.mpr ⟨p,hp',hi⟩⟩,hi⟩
  have hsum := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : T => c i.1) 1 r (by norm_num) hpos boundary
  have hs : (1 : ℝ) ≤ ∑ _i : T, Real.arcsin r / Real.pi :=
    hsum.trans (Finset.sum_le_sum fun i _ => width_le hc.1 h1 (hpos i))
  have h' : (1 : ℝ) ≤ ((touches c r).card : ℝ)*Real.arcsin r / Real.pi := by
    simpa [T,nsmul_eq_mul,mul_div_assoc] using hs
  simpa using (le_div_iff₀ Real.pi_pos).mp h'

theorem asin_upper14 : 14*Real.arcsin (Root.cap : ℝ) < Real.pi := by
  have hy := Exact.Interval.RationalTrig.sinTurnBounds_sound (1/28) (222/1000) 1 (by native_decide)
  have h := (Real.arcsin_lt_iff_lt_sin
    (show (Root.cap : ℝ) ∈ Icc (-1) 1 by norm_num [Root.cap])
    (show Real.pi/14 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos])).mpr
  have ht : 2*Real.pi*((1/28 : ℚ) : ℝ) = Real.pi/14 := by push_cast; ring
  rw [ht] at hy
  have hu : (Root.cap : ℝ) < ((222/1000 : ℚ) : ℝ) := by norm_num [Root.cap]
  linarith [h (hu.trans_le hy.1)]

theorem asin_upper7 : 7*Real.arcsin (2/5 : ℝ) < Real.pi := by
  have hy := Exact.Interval.RationalTrig.sinTurnBounds_sound (1/14) (43/100) 1 (by native_decide)
  have h := (Real.arcsin_lt_iff_lt_sin (show (2/5 : ℝ) ∈ Icc (-1) 1 by norm_num)
    (show Real.pi/7 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos])).mpr
  have ht : 2*Real.pi*((1/14 : ℚ) : ℝ) = Real.pi/7 := by push_cast; ring
  rw [ht] at hy
  have hu : (2/5 : ℝ) < ((43/100 : ℚ) : ℝ) := by norm_num
  linarith [h (hu.trans_le hy.1)]

theorem fifteen_touch {n : Nat} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hU : r ≤ (Root.cap : ℝ)) : 15 ≤ (touches c r).card := by
  have hcap : (Root.cap : ℝ) < 1 := by norm_num [Root.cap]
  have hl := footprint_budget hc (hU.trans_lt hcap)
  by_contra! h
  have ha : ((touches c r).card : ℝ) ≤ 14 := by exact_mod_cast (by omega : (touches c r).card ≤ 14)
  have hb := mul_le_mul_of_nonneg_right ha (Real.arcsin_nonneg.mpr hc.1)
  linarith [Real.arcsin_le_arcsin hU,asin_upper14]

theorem n29_touch_window {n : Nat} {c : Fin n → Point} {r : ℝ}
    (obstruction : Obstruction) (hc : covers n c r) (hr : 0<r) (hU : r ≤ (Root.cap : ℝ))
    (hn : n ≤ 29) : 15 ≤ (touches c r).card ∧ (touches c r).card ≤ 19 := by
  have hi := ten_nonboundary obstruction hc hr hU
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (touches c r))
  have hsum : (others c r).card + (touches c r).card = n := by simpa [others] using hpart
  exact ⟨fifteen_touch hc hU,by omega⟩

end
end DiskCovering.N29.Lower.Classification.NineDisk

namespace DiskCovering.N29.Lower.Classification.NineDisk
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Set Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators Classical
noncomputable section

/-- In unit-target coordinates the paper's unit test circle has radius 2/5.
The same eight outer disks cover it and the boundary of the target. -/
structure TwoCircles (c : Fin 9 → Point) (j : Fin 9) : Prop where
  outside_count : (touches c (2/5)).card = 8
  only_inside : others c (2/5) = {j}
  eccentricity : length (c j) ≤ 1/5
  target_circle : ∀ p, sqNorm p = 1 → p ∈ diskUnion c (2/5) (touches c (2/5))
  test_circle : ∀ u, sqNorm u = 1 →
    Geometry.Basic.vadd (c j) (vsmul (2/5) u) ∈ diskUnion c (2/5) (touches c (2/5))

private theorem center_bound {X : Point}
    (h : ∀ p, length p ≤ 1/5 → sqDist p X ≤ (2/5 : ℝ)^2) : length X ≤ 1/5 := by
  let t := length X
  by_cases hz : t = 0
  · change t ≤ _
    rw [hz]; norm_num
  have ht : 0<t := lt_of_le_of_ne (length_nonneg X) (Ne.symm hz)
  let a := (1/5 : ℝ)/t
  have ha : 0≤a := by dsimp [a]; positivity
  let p := vsmul (-a) X
  have hl : length p = 1/5 := by
    have hs : sqNorm p = (1/5 : ℝ)^2 := by
      rw [show sqNorm p = (-a)^2*sqNorm X from sqNorm_scale _ _, ← length_sq X]
      change (-((1/5)/t))^2*t^2 = _
      field_simp [ht.ne']
    nlinarith [length_sq p,length_nonneg p,hs]
  have hd := h p hl.le
  have he : sqDist p X = ((a+1)*t)^2 := by
    change sqDist (vsmul (-a) X) X = ((a+1)*length X)^2
    rw [mul_pow, length_sq]
    unfold sqDist sqNorm vsmul
    ring
  have hid : (a+1)*t = 1/5+t := by dsimp [a]; field_simp [ht.ne']
  rw [he,hid] at hd
  change t ≤ _
  nlinarith [sq_nonneg (t-1/5)]

private theorem test_inside {X u : Point} {t : ℝ} (hX : length X ≤ 1/5)
    (hu : sqNorm u = 1) (ht : 2/5 < t) (ht' : t ≤ 1/2) :
    inUnitDisk (Geometry.Basic.vadd X (vsmul t u)) := by
  let p := Geometry.Basic.vadd X (vsmul t u)
  have hu' : length u = 1 := by nlinarith [length_sq u,length_nonneg u]
  have hdiff : Geometry.Basic.vsub p X = vsmul t u := by ext <;> dsimp [p,Geometry.Basic.vadd,Geometry.Basic.vsub,vsmul] <;> ring
  have hh := length_vsub_triangle p X (0,0)
  rw [length_vsub_zero,length_vsub_zero,hdiff,length_vsmul_nonneg _ _ (by linarith),hu',mul_one] at hh
  apply (unitDisk_iff _).mpr
  change sqNorm p ≤ 1
  have hle : length p ≤ 1 := by linarith
  nlinarith [length_sq p,length_nonneg p,sq_nonneg (1-length p),
    mul_nonneg (sub_nonneg.mpr hle) (show 0≤1+length p by linarith [length_nonneg p])]

theorem two_circles {c : Fin 9 → Point} (hc : covers 9 c (2/5)) :
    ∃ j, TwoCircles c j := by
  have hs := footprint_budget hc (by norm_num)
  have h8 : 8 ≤ (touches c (2/5)).card := by
    by_contra! h
    have h7 : ((touches c (2/5)).card : ℝ) ≤ 7 := by exact_mod_cast (by omega : (touches c (2/5)).card ≤ 7)
    have hle := mul_le_mul_of_nonneg_right h7 (Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2/5))
    linarith [asin_upper7]
  have hz := closed_core hc (by norm_num) (p := (0,0))
    (by norm_num [length,sqNorm])
  obtain ⟨i,hi,_⟩ := hz
  have hn : 0 < (others c (2/5)).card := Finset.card_pos.mpr ⟨i,hi⟩
  have htotal : (others c (2/5)).card + (touches c (2/5)).card = 9 := by
    simpa [others] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (touches c (2/5)))
  have hone : (others c (2/5)).card = 1 := by omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hone
  have hX : length (c j) ≤ 1/5 := by
    apply center_bound
    intro p hp
    obtain ⟨k,hk,hh⟩ := closed_core hc (by norm_num) (p := p) (by linarith)
    have hkj : k=j := by simpa [hj] using hk
    simpa [hkj] using hh
  refine ⟨j,by omega,hj,hX,?_,?_⟩
  · intro p hp
    obtain ⟨k,hk⟩ := hc.2 p ((unitDisk_iff p).mpr hp.le)
    exact ⟨k,mem_touches.mpr ⟨p,hp,hk⟩,hk⟩
  · intro u hu
    let S := (fun t : ℝ => Geometry.Basic.vadd (c j) (vsmul t u)) ⁻¹' diskUnion c (2/5) (touches c (2/5))
    have hs' : IsClosed S := (diskUnion_closed _ _ _).preimage (by fun_prop [Geometry.Basic.vadd,vsmul])
    have hi' : Ioc (2/5 : ℝ) (1/2) ⊆ S := by
      intro t ht
      let p := Geometry.Basic.vadd (c j) (vsmul t u)
      obtain ⟨k,hk⟩ := hc.2 p (test_inside hX hu ht.1 ht.2)
      refine ⟨k,?_,hk⟩
      by_contra hnot
      have hkj : k=j := by simpa [hj] using (mem_others.mpr hnot : k ∈ others c (2/5))
      have hid : sqDist p (c j) = t^2*sqNorm u := by dsimp [p,sqDist,Geometry.Basic.vadd,vsmul,sqNorm]; ring
      rw [hkj,hid,hu,mul_one] at hk
      nlinarith [ht.1, mul_pos (sub_pos.mpr ht.1) (show 0 < t+2/5 by linarith [ht.1])]
    have hcl : (2/5 : ℝ) ∈ closure (Ioc (2/5) (1/2)) := by
      rw [closure_Ioc (by norm_num : (2/5 : ℝ) ≠ 1/2)]
      exact ⟨le_rfl,by norm_num⟩
    exact (hs'.closure_subset_iff.mpr hi') hcl

/-- This uses exactly the common X in both circles. At physical scale x=|X|≤1/2. -/
theorem density_lower {x z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    1/30 ≤ 1/3 - (4/5)*z + (4/5)*(2*z^2-x^2) := by
  have h := mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 1/2 + x by linarith)
  nlinarith only [h,sq_nonneg (z-1/4)]

theorem mass_contradiction {m : Fin 8 → ℝ}
    (hcover : (4/3 : ℝ)*Real.pi ≤ ∑ i,m i) (hcap : ∀ i,m i < 1/2) : False := by
  have hle : (∑ i,m i) ≤ ∑ _i : Fin 8,(1/2 : ℝ) :=
    Finset.sum_le_sum fun i _ => (hcap i).le
  norm_num at hle
  linarith [Real.pi_gt_three]

end
end DiskCovering.N29.Lower.Classification.NineDisk
