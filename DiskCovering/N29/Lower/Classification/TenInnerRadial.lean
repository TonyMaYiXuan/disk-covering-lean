module

public import DiskCovering.N29.Lower.Classification.CountWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_eq_zero_iff sqNorm_scale vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N29.Lower.Classification.NineDisk Set Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralPatchBarrier
open scoped BigOperators Classical
noncomputable section

/-- Membership is radial and retains the index of the original disk. -/
def shells {n : ℕ} (c : Fin n → Point) (r : ℝ) : Finset (Fin n) :=
  (others c r).filter (fun i => 1-3*r ≤ length (c i))
def deeps {n : ℕ} (c : Fin n → Point) (r : ℝ) : Finset (Fin n) :=
  others c r \ shells c r

theorem highest_labels {n : ℕ} {c : Fin n → Point} {r : ℝ} (W : CountWindow c r)
    (hn : n=(positiveOwners c).card+10) :
    touches c r = positiveOwners c ∧ (others c r).card=10 := by
  have hsub := W.positive_touch
  have hle := Finset.card_le_card hsub
  have hpart := W.partition
  have ht := W.inner_min
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by omega)).symm,by omega⟩

private theorem small {r : ℝ} (hU : r ≤ (Root.cap : ℝ)) : r < 2/9 :=
  hU.trans_lt (by norm_num [Root.cap])

theorem protected_circle {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hU : r ≤ (Root.cap : ℝ)) {p : Point} (hp : length p = 1-2*r) :
    p ∈ diskUnion c r (shells c r) := by
  obtain ⟨i,hi,hd⟩ := closed_core hc (by linarith [small hU]) hp.le
  have h := length_vsub_triangle p (c i) (0,0)
  rw [length_vsub_zero,length_vsub_zero,hp] at h
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,by linarith [length_le_radius_of_sqDist_le hc.1 hd]⟩,hd⟩

theorem eight_shells {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) : 8 ≤ (shells c r).card := by
  let L := 1-2*r
  have hL : 0<L := by dsimp [L]; linarith [small hU]
  let T := shells c r
  let f (i : T) := vsmul (1/L) (c i.val)
  have hf (i : T) : 0 < length (f i) := by
    rw [show f i = vsmul (1/L) (c i.val) from rfl,length_vsmul_nonneg _ _ (by positivity)]
    exact mul_pos (by positivity) (by linarith [(Finset.mem_filter.mp i.property).2,small hU])
  have hcov (p : Point) (hp : sqNorm p=(1 : ℝ)^2) : ∃ i : T,sqDist p (f i) ≤ (r/L)^2 := by
    have hp1 : length p=1 := by nlinarith [length_sq p,length_nonneg p]
    have hl : length (vsmul L p)=1-2*r := by rw [length_vsmul_nonneg _ _ hL.le,hp1,mul_one]
    obtain ⟨i,hi,hd⟩ := protected_circle hc hU hl
    refine ⟨⟨i,hi⟩,?_⟩
    have he : sqDist p (f ⟨i,hi⟩) = sqDist (vsmul L p) (c i)/L^2 := by
      dsimp [f,sqDist,vsmul]; field_simp [hL.ne']
    rw [he,div_pow,div_le_div_iff_of_pos_right (sq_pos_of_pos hL)]
    exact hd
  have hsum := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths f 1 (r/L) (by norm_num) hf hcov
  have hcap : r/L ≤ 2/5 := (div_le_iff₀ hL).mpr (by dsimp [L]; linarith [small hU])
  have h' : (1 : ℝ) ≤ ∑ _i : T, Real.arcsin (2/5 : ℝ)/Real.pi := by
    apply hsum.trans
    apply Finset.sum_le_sum
    intro i _
    exact (DiskCovering.N29.Lower.Classification.NineDisk.width_le (div_nonneg hr.le hL.le) (by linarith) (hf i)).trans
      (div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hcap) Real.pi_pos.le)
  have h'' : (1 : ℝ) ≤ ((shells c r).card : ℝ)*Real.arcsin (2/5)/Real.pi := by
    simpa [T,nsmul_eq_mul,mul_div_assoc] using h'
  have hmass := (le_div_iff₀ Real.pi_pos).mp h''
  by_contra! hn
  have h7 : ((shells c r).card : ℝ) ≤ 7 := by exact_mod_cast (by omega : (shells c r).card ≤ 7)
  have hm := mul_le_mul_of_nonneg_right h7 (Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤2/5))
  linarith [DiskCovering.N29.Lower.Classification.NineDisk.asin_upper7]

theorem deep_at_origin {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hU : r ≤ (Root.cap : ℝ)) : ∃ i ∈ deeps c r,length (c i) ≤ r := by
  have hR : 0 < 1-2*r := by linarith [small hU]
  obtain ⟨i,hi,hd⟩ := closed_core hc hR (p := (0,0)) (by simpa [length,sqNorm] using hR.le)
  have hlen := length_le_radius_of_sqDist_le hc.1 hd
  rw [length_zero_vsub] at hlen
  refine ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,hlen⟩
  intro hh
  linarith [(Finset.mem_filter.mp hh).2,small hU]

theorem eight_or_nine {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) (hn : (others c r).card=10) :
    ((shells c r).card=8 ∧ (deeps c r).card=2) ∨ ((shells c r).card=9 ∧ (deeps c r).card=1) := by
  have h₈ := eight_shells hc hr hU
  obtain ⟨i,hi,_⟩ := deep_at_origin hc hU
  have hp := Finset.card_pos.mpr (show (deeps c r).Nonempty from ⟨i,hi⟩)
  have hsum : (deeps c r).card + (shells c r).card = 10 :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (others c r))).trans hn
  omega

theorem protected_deep_core {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hU : r ≤ (Root.cap : ℝ)) {p : Point} (hp : length p ≤ 1-4*r) :
    p ∈ diskUnion c r (deeps c r) := by
  let S := (fun t : ℝ => vsmul t p) ⁻¹' diskUnion c r (deeps c r)
  have hs : IsClosed S := (diskUnion_closed _ _ _).preimage (by fun_prop [vsmul])
  have hsmall := small hU
  have hsub : Ico (0 : ℝ) 1 ⊆ S := by
    intro t ht
    have hu : length (vsmul t p) < 1-4*r := by
      rw [length_vsmul_nonneg _ _ ht.1]
      have radius : 0 < 1-4*r := by linarith
      exact (mul_le_mul_of_nonneg_left hp ht.1).trans_lt
        (by nlinarith only [mul_pos (sub_pos.mpr ht.2) radius])
    obtain ⟨i,hi,hd⟩ := closed_core hc (by linarith) (p := vsmul t p) (by linarith [hc.1])
    refine ⟨i,Finset.mem_sdiff.mpr ⟨hi,?_⟩,hd⟩
    intro hh
    have hb := length_vsub_triangle (c i) (vsmul t p) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (c i) (vsmul t p)] at hb
    linarith [(Finset.mem_filter.mp hh).2,length_le_radius_of_sqDist_le hc.1 hd]
  have he : (1 : ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨by norm_num,le_rfl⟩
  simpa [S,vsmul] using (hs.closure_subset_iff.mpr hsub) he

private theorem enclosed_center {X : Point} {a r : ℝ} (ha : 0<a) (hr : 0≤r)
    (h : ∀ p,length p ≤ a → sqDist p X ≤ r^2) : length X + a ≤ r := by
  let t := length X
  by_cases hz : t = 0
  · have hn : sqNorm X=0 := by rw [← length_sq,show length X=0 from hz]; norm_num
    have hX := (sqNorm_eq_zero_iff _).mp hn
    have ha' : length (a,0)=a := by simp [length,sqNorm,Real.sqrt_sq_eq_abs,abs_of_pos ha]
    have hbound := h (a,0) ha'.le
    rw [hX] at hbound
    change t+a≤r
    rw [hz,zero_add]
    simp [sqDist] at hbound
    by_contra! hlt
    have hs := mul_self_lt_mul_self hr hlt
    nlinarith only [hs,hbound]
  · have ht : 0<t := lt_of_le_of_ne (length_nonneg X) (Ne.symm hz)
    let v := a/t
    let p := vsmul (-v) X
    have hlen : length p=a := by
      have hnorm : sqNorm p=a^2 := by
        rw [show sqNorm p=(-v)^2*sqNorm X from sqNorm_scale _ _,← length_sq X]
        change (-(a/t))^2*t^2=a^2
        field_simp [ht.ne']
      nlinarith [length_sq p,length_nonneg p]
    have hd := h p hlen.le
    have hid : sqDist p X=((v+1)*t)^2 := by
      change sqDist (vsmul (-v) X) X=((v+1)*length X)^2
      rw [mul_pow,length_sq]; unfold sqDist vsmul sqNorm; ring
    have ha' : (v+1)*t=a+t := by dsimp [v]; field_simp [ht.ne']
    rw [hid,ha'] at hd
    change t+a ≤ r
    by_contra! hlt
    have hs := mul_self_lt_mul_self hr hlt
    nlinarith only [hs,hd]

structure OneDeep {n : ℕ} (c : Fin n → Point) (r : ℝ) (j : Fin n) : Prop where
  sole : deeps c r = {j}
  eccentricity : length (c j) ≤ 5*r-1
  moving : ∀ u,sqNorm u=1 → Geometry.Basic.vadd (c j) (vsmul r u) ∈ diskUnion c r (shells c r)

theorem one_deep {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) (hn : (deeps c r).card=1) : ∃ j,OneDeep c r j := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hn
  have hsmall := small hU
  have hx : length (c j) ≤ 5*r-1 := by
    have h := enclosed_center (X := c j) (a := 1-4*r) (by linarith) hr.le (by
      intro p hp
      obtain ⟨k,hk,hd⟩ := protected_deep_core hc hU hp
      have he : k=j := by simpa [hj] using hk
      simpa only [he] using hd)
    linarith
  refine ⟨j,hj,hx,?_⟩
  intro u hu
  let S := (fun t : ℝ => Geometry.Basic.vadd (c j) (vsmul t u)) ⁻¹' diskUnion c r (shells c r)
  have hs : IsClosed S := (diskUnion_closed _ _ _).preimage (by fun_prop [Geometry.Basic.vadd,vsmul])
  have sub : Ioc r (2*r) ⊆ S := by
    intro t ht
    let p := Geometry.Basic.vadd (c j) (vsmul t u)
    have hu' : length u=1 := by nlinarith [length_sq u,length_nonneg u]
    have he : Geometry.Basic.vsub p (c j) = vsmul t u := by ext <;> dsimp [p,Geometry.Basic.vsub,Geometry.Basic.vadd,vsmul] <;> ring
    have hb := length_vsub_triangle p (c j) (0,0)
    rw [length_vsub_zero,length_vsub_zero,he,length_vsmul_nonneg _ _ (by linarith [ht.1]),hu',mul_one] at hb
    obtain ⟨k,hk,hd⟩ := closed_core hc (by linarith) (p := p) (by linarith [ht.2])
    refine ⟨k,?_,hd⟩
    by_contra hnot
    have hk' : k ∈ deeps c r := Finset.mem_sdiff.mpr ⟨hk,hnot⟩
    have hkj : k=j := by simpa [hj] using hk'
    have id : sqDist p (c j)=t^2*sqNorm u := by dsimp [p,sqDist,Geometry.Basic.vadd,vsmul,sqNorm]; ring
    rw [hkj,id,hu,mul_one] at hd
    nlinarith [mul_pos (sub_pos.mpr ht.1) (show 0<t+r by linarith [ht.1])]
  have he : r ∈ closure (Ioc r (2*r)) := by
    rw [closure_Ioc (by linarith : r ≠ 2*r)]
    exact ⟨le_rfl,by linarith⟩
  exact (hs.closure_subset_iff.mpr sub) he

def unitCenter {n : ℕ} (c : Fin n → Point) (r : ℝ) (i : Fin n) := vsmul (1/r) (c i)

theorem unit_dist {n : ℕ} (c : Fin n → Point) {r : ℝ} (hr : 0<r) (i : Fin n) (p : Point) :
    sqDist p (unitCenter c r i) = sqDist (vsmul r p) (c i)/r^2 := by
  dsimp [sqDist,unitCenter,vsmul]
  field_simp [hr.ne']

theorem physical_scale {r : ℝ} (hr : 0<r) (hU : r≤(Root.cap : ℝ)) : (451/100 : ℝ)<1/r := by
  apply (lt_div_iff₀ hr).mpr
  have h : (451/100 : ℝ)*(Root.cap : ℝ)<1 := by norm_num [Root.cap]
  linarith

theorem unit_protected_disk {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) {p : Point} (hp : length p≤1/r-2) :
    ∃ i ∈ others c r,sqDist p (unitCenter c r i) ≤ 1 := by
  have he : r*(1/r-2) = 1-2*r := by field_simp [hr.ne']
  have hl : length (vsmul r p) ≤ 1-2*r := by
    rw [length_vsmul_nonneg _ _ hr.le,← he]
    exact mul_le_mul_of_nonneg_left hp hr.le
  obtain ⟨i,hi,hd⟩ := closed_core hc (by linarith [small hU]) hl
  refine ⟨i,hi,?_⟩
  rw [unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
  exact hd

theorem unit_shell_min {n : ℕ} {c : Fin n → Point} {r : ℝ} (hr : 0<r)
    {i : Fin n} (hi : i ∈ shells c r) : 1/r-3 ≤ length (unitCenter c r i) := by
  have h := (Finset.mem_filter.mp hi).2
  rw [unitCenter,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]
  apply (le_div_iff₀ hr).mpr
  rw [sub_mul,div_mul_cancel₀ _ hr.ne']
  linarith

theorem unit_outer_min {n : ℕ} {c : Fin n → Point} {r : ℝ} (hr : 0<r)
    {i : Fin n} (hi : i ∈ touches c r) : 1/r-1 ≤ length (unitCenter c r i) := by
  have h := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i hi
  rw [unitCenter,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div]
  apply (le_div_iff₀ hr).mpr
  rw [sub_mul,div_mul_cancel₀ _ hr.ne']
  linarith

theorem protected_unit_circle {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) {p : Point} (hp : length p=1/r-2) :
    ∃ i ∈ shells c r,sqDist p (unitCenter c r i) ≤ 1 := by
  have hl : length (vsmul r p) = 1-2*r := by
    rw [length_vsmul_nonneg _ _ hr.le,hp]; field_simp [hr.ne']
  obtain ⟨i,hi,hd⟩ := protected_circle hc hU hl
  refine ⟨i,hi,?_⟩
  rw [unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
  exact hd

theorem OneDeep.unit_eccentricity {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hr : 0<r) : length (unitCenter c r j) ≤ 5-1/r := by
  rw [unitCenter,length_vsmul_nonneg _ _ (by positivity),one_div_mul_eq_div,div_le_iff₀ hr]
  have he : (5-1/r)*r=5*r-1 := by field_simp [hr.ne']
  rw [he]; exact H.eccentricity

theorem OneDeep.unit_test_circle {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hr : 0<r) {u : Point} (hu : sqNorm u=1) :
    ∃ i ∈ shells c r,sqDist (Geometry.Basic.vadd (unitCenter c r j) u) (unitCenter c r i) ≤ 1 := by
  obtain ⟨i,hi,hd⟩ := H.moving u hu
  have he : vsmul r (Geometry.Basic.vadd (unitCenter c r j) u)=Geometry.Basic.vadd (c j) (vsmul r u) := by
    ext <;> dsimp [unitCenter,Geometry.Basic.vadd,vsmul] <;> field_simp [hr.ne']
  refine ⟨i,hi,?_⟩
  rw [unit_dist _ hr,he,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
  exact hd

/-- Half-width in radians of this actual disk on the protected circle.
Rescaling all distances by 1/r preserves the angle. -/
def guardAngle (r t : ℝ) : ℝ := Geometry.Circle.CircleDiskCapacity.width (1-2*r) r t * Real.pi

theorem seven_short {r : ℝ} (hU : r≤(Root.cap : ℝ)) :
    7*Real.arcsin (r/(1-2*r))<Real.pi := by
  have hs := small hU
  have h : r/(1-2*r) ≤ 2/5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [Real.arcsin_le_arcsin h,DiskCovering.N29.Lower.Classification.NineDisk.asin_upper7]

theorem guard_sum {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) :
    Real.pi ≤ ∑ i : shells c r,guardAngle r (length (c i.val)) := by
  let L := 1-2*r
  have hL : 0<L := by dsimp [L]; linarith [small hU]
  have hg (p : Point) (hp : sqNorm p=L^2) : ∃ i : shells c r,sqDist p (c i.val) ≤ r^2 := by
    have he : length p=L := by nlinarith [length_sq p,length_nonneg p]
    obtain ⟨i,hi,hd⟩ := protected_circle hc hU he
    exact ⟨⟨i,hi⟩,hd⟩
  have hpos (i : shells c r) : 0<length (c i.val) := by
    linarith [(Finset.mem_filter.mp i.property).2,small hU]
  have h := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : shells c r => c i.val) L r hL hpos hg
  simpa only [guardAngle,← Finset.sum_mul,one_mul,L] using mul_le_mul_of_nonneg_right h Real.pi_pos.le

theorem guard_le {n : ℕ} {c : Fin n → Point} {r : ℝ} (hr : 0<r)
    (hU : r ≤ (Root.cap : ℝ)) (i : shells c r) :
    guardAngle r (length (c i.val)) ≤ Real.arcsin (r/(1-2*r)) := by
  let L := 1-2*r
  let t := length (c i.val)
  have hL : 0<L := by dsimp [L]; linarith [small hU]
  have ht : 0<t := by dsimp [t]; linarith [(Finset.mem_filter.mp i.property).2,small hU]
  have hq : r/L<1 := (div_lt_one hL).mpr (by dsimp [L]; linarith [small hU])
  have h := DiskCovering.N29.Lower.Classification.NineDisk.width_le (div_nonneg hr.le hL.le) hq (div_pos ht hL)
  have he : Geometry.Circle.CircleDiskCapacity.width 1 (r/L) (t/L) = Geometry.Circle.CircleDiskCapacity.width L r t := by
    unfold Geometry.Circle.CircleDiskCapacity.width
    congr 2
    field_simp [ht.ne',hL.ne']
  rw [he] at h
  change Geometry.Circle.CircleDiskCapacity.width L r t*Real.pi ≤ _
  exact (le_div_iff₀ Real.pi_pos).mp h

/-- Seven other actual shells cannot replace a selected eighth shell. -/
theorem eight_individual_guard {n : ℕ} {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (hr : 0<r) (hU : r ≤ (Root.cap : ℝ)) (h8 : (shells c r).card=8)
    (i : shells c r) :
    Real.pi - 7*Real.arcsin (r/(1-2*r)) ≤ guardAngle r (length (c i.val)) := by
  let m := fun j : shells c r => guardAngle r (length (c j.val))
  let S := (Finset.univ : Finset (shells c r)).erase i
  have hcard : S.card=7 := by
    simp only [S,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_coe,h8]
  have hsub : (∑ j ∈ S,m j) ≤ ∑ _j ∈ S,Real.arcsin (r/(1-2*r)) :=
    Finset.sum_le_sum (fun j _ => guard_le hr hU j)
  rw [Finset.sum_const,hcard,nsmul_eq_mul] at hsub
  have part : (∑ j ∈ S,m j)+m i = ∑ j,m j := Finset.sum_erase_add Finset.univ m (Finset.mem_univ i)
  have mass : Real.pi ≤ ∑ j,m j := guard_sum hc hr hU
  change _ ≤ m i
  linarith

/-- Geometric alternatives at both highest owner counts. All indices and
the one-deep test circle refer to this exact same center family. -/
theorem highest_split {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (W : CountWindow c r) (hc : covers n c r) (hr : 0<r) (hU : r ≤ (Root.cap : ℝ))
    (hn : n=(positiveOwners c).card+10) :
    touches c r=positiveOwners c ∧ (others c r).card=10 ∧
      (((shells c r).card=8 ∧ (deeps c r).card=2) ∨ ((shells c r).card=9 ∧ ∃ j,OneDeep c r j)) := by
  obtain ⟨ho,hi⟩ := highest_labels W hn
  refine ⟨ho,hi,?_⟩
  rcases eight_or_nine hc hr hU hi with h | ⟨hs,hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs,one_deep hc hr hU hd⟩

end
end DiskCovering.N29.Lower.Classification.TenInnerRadial
