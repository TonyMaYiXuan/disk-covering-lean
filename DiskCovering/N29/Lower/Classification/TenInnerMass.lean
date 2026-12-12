module

public import DiskCovering.N29.Lower.Classification.OwnerFootprint
public import DiskCovering.N29.Lower.Classification.TenInnerRadial
public import DiskCovering.N29.Lower.Classification.TenInnerPrices

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.TenInnerRadial
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.N29.Lower.Classification.TenPrice Geometry.Circle.HarmonicCircleMass Set Geometry.Wheel.RelativeBoundaryAngle Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

abbrev Active {n : ℕ} (c : Fin n → Point) (r : ℝ) := (shells c r) ⊕ (DiskCovering.N29.Lower.Classification.NineDisk.touches c r)
def site {n : ℕ} {c : Fin n → Point} {r : ℝ} (v : Active c r) : Point :=
  Sum.elim (fun i => unitCenter c r i.val) (fun i => unitCenter c r i.val) v

theorem OneDeep.e49 {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hr : 0<r) (hU : r≤(Root.cap : ℝ)) :
    length (unitCenter c r j) ≤ 49/100 := by
  linarith [H.unit_eccentricity hr,physical_scale hr hU]

theorem site_min {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (hr : 0<r) (hU : r≤(Root.cap : ℝ)) (v : Active c r) : 151/100 ≤ length (site v) := by
  cases v with
  | inl i => change _ ≤ length (unitCenter c r i.val); linarith [unit_shell_min hr i.property,physical_scale hr hU]
  | inr i => change _ ≤ length (unitCenter c r i.val); linarith [unit_outer_min hr i.property,physical_scale hr hU]

/-- Every test point lies in the original target. The strict inner radius
excludes exactly the unique deep disk, leaving the same shell and outer sets. -/
theorem OneDeep.fixed_cover {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ))
    {R : ℝ} (hlo : 149/100<R) (hhi : R≤451/100) {p : Point} (hp : sqNorm p=R^2) :
    ∃ v : Active c r,sqDist p (site v) ≤ 1 := by
  have hlen : length p=R := by nlinarith [length_sq p,length_nonneg p]
  have hR : r*R ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hhi.trans (physical_scale hr hU).le) hr.le
    calc _ ≤ r*(1/r) := h
         _ = 1 := by field_simp [hr.ne']
  have htarget : inUnitDisk (vsmul r p) := by
    apply (unitDisk_iff _).mpr
    rw [sqNorm_scale,hp,← mul_pow]
    exact le_trans (pow_le_pow_left₀ (mul_nonneg hr.le (by linarith)) hR 2) (by norm_num)
  obtain ⟨i,hi⟩ := hc.2 _ htarget
  have hd : sqDist p (unitCenter c r i) ≤ 1 := by
    rw [unit_dist _ hr,div_le_iff₀ (sq_pos_of_pos hr),one_mul]
    exact hi
  by_cases ho : i∈DiskCovering.N29.Lower.Classification.NineDisk.touches c r
  · exact ⟨Sum.inr ⟨i,ho⟩,hd⟩
  by_cases hs : i∈shells c r
  · exact ⟨Sum.inl ⟨i,hs⟩,hd⟩
  have hh : i∈deeps c r := Finset.mem_sdiff.mpr ⟨DiskCovering.N29.Lower.Classification.NineDisk.mem_others.mpr ho,hs⟩
  have hij : i=j := by simpa [H.sole] using hh
  subst i
  have ht := length_vsub_triangle p (unitCenter c r j) (0,0)
  rw [length_vsub_zero,length_vsub_zero,hlen] at ht
  have hd' := length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ))
    (show sqDist p (unitCenter c r j) ≤ (1:ℝ)^2 by simpa using hd)
  linarith [H.e49 hr hU]

def fixedMass (l : Layer) (t : ℝ) := ∑ k,(price l k : ℝ)*beta (DiskCovering.N29.Lower.Classification.TenPrice.radius l k) t
def movingMass (l : Layer) (t s y : ℝ) := (lam l : ℝ)*capMass (-(27/10)) (27/10) t s y

private theorem fixed_budget {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ)) (l : Layer) :
    (∑ k,(price l k : ℝ))*Real.pi ≤ ∑ v : Active c r,fixedMass l (length (site v)) := by
  have single (k : Fin (terms l)) : Real.pi ≤ ∑ v : Active c r,beta (DiskCovering.N29.Lower.Classification.TenPrice.radius l k) (length (site v)) := by
    have ht := (table_bounds l).1 k
    have hm : (149/100 : ℝ)<(DiskCovering.N29.Lower.Classification.TenPrice.radius l k : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt.mpr ht.1 : ((_ : ℚ) : ℝ) < _)
    have hM : (DiskCovering.N29.Lower.Classification.TenPrice.radius l k : ℝ)≤451/100 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le.mpr ht.2.1 : (_ : ℝ) ≤ ((_ : ℚ) : ℝ))
    have hcut := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (site (c:=c) (r:=r)) (DiskCovering.N29.Lower.Classification.TenPrice.radius l k : ℝ) 1
      (by linarith) (fun v => by linarith [site_min hr hU v])
      (fun p hp => by simpa using H.fixed_cover hc hr hU hm hM hp)
    simpa only [beta,← Finset.sum_mul,one_mul] using mul_le_mul_of_nonneg_right hcut Real.pi_pos.le
  calc
    _ = ∑ k,(price l k : ℝ)*Real.pi := Finset.sum_mul ..
    _ ≤ ∑ k,(price l k : ℝ)*(∑ v : Active c r,beta (DiskCovering.N29.Lower.Classification.TenPrice.radius l k) (length (site v))) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (single k)
        (by exact_mod_cast ((table_bounds l).1 k).2.2.le))
    _ = _ := by simp only [fixedMass,Finset.mul_sum]; rw [Finset.sum_comm]

private theorem moving_budget {ι : Type*} [Fintype ι] (S : ι → Point) (X : Point)
    (hx : length X ≤ 49/100) (hs : ∀ i,0<length (Geometry.Basic.vsub (S i) X))
    (hc : ∀ u,sqNorm u = 1 → ∃ i,sqDist (Geometry.Basic.vadd X u) (S i) ≤ 1) :
    Real.pi ≤ ∑ i,capMass (-(27/10)) (27/10) (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) := by
  let phase (i : ι) := Geometry.CentralPatch.DiskRayCone.phase (Geometry.Basic.vsub (S i) X)
  let angle (i : ι) := Real.arccos (length (Geometry.Basic.vsub (S i) X)/2)
  let F := primitive (-(27/10)) (27/10) X
  have hx2 : sqNorm X ≤ (49/100 : ℝ)^2 := by
    rw [← length_sq]; exact pow_le_pow_left₀ (length_nonneg X) hx 2
  have hm : Monotone F := primitive_monotone (by norm_num : (0:ℝ)<27/10)
    (by norm_num : (0:ℝ)≤49/100) hx2 (by norm_num [densityMinimum,minimumPoint,max_def,min_def])
  have he i : capMass (-(27/10)) (27/10) (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X) =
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

theorem OneDeep.joint_budget {n : ℕ} {c : Fin n → Point} {r : ℝ} {j : Fin n}
    (H : OneDeep c r j) (hc : covers n c r) (hr : 0<r) (hU : r≤(Root.cap : ℝ)) (l : Layer) :
    let X := unitCenter c r j
    Real.pi ≤ (∑ i : shells c r,let S := unitCenter c r i.val
      fixedMass l (length S)+movingMass l (length S) (length (Geometry.Basic.vsub S X)) (sqNorm X)) +
      (∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,fixedMass l (length (unitCenter c r i.val))) := by
  let X := unitCenter c r j
  let S := fun i : shells c r => unitCenter c r i.val
  have hs (i : shells c r) : 0<length (Geometry.Basic.vsub (S i) X) := by
    have ht := length_vsub_triangle (S i) X (0,0)
    rw [length_vsub_zero,length_vsub_zero] at ht
    have hn : 151/100 ≤ length (S i) := site_min hr hU (Sum.inl i)
    have hx : length X ≤ 49/100 := H.e49 hr hU
    linarith
  have hin := moving_budget S X (H.e49 hr hU) hs (by
    intro u hu
    obtain ⟨i,hi,hd⟩ := H.unit_test_circle hr hu
    exact ⟨⟨i,hi⟩,hd⟩)
  have hl : 0 ≤ (lam l : ℝ) := by exact_mod_cast (table_bounds l).2.1.le
  have hpay := mul_le_mul_of_nonneg_left hin hl
  rw [Finset.mul_sum] at hpay
  have hfix := fixed_budget H hc hr hU l
  rw [Fintype.sum_sum_type] at hfix
  have hon : (lam l : ℝ)+(∑ k,(price l k : ℝ))=1 := by exact_mod_cast (table_bounds l).2.2.1
  change Real.pi ≤ (∑ i : shells c r, (fixedMass l (length (S i)) +
    movingMass l (length (S i)) (length (Geometry.Basic.vsub (S i) X)) (sqNorm X))) + _
  simp only [movingMass, Finset.sum_add_distrib]
  have hf : (∑ k,(price l k : ℝ))*Real.pi ≤
    (∑ i : shells c r,fixedMass l (length (S i))) + ∑ i : DiskCovering.N29.Lower.Classification.NineDisk.touches c r,fixedMass l (length (unitCenter c r i.val)) := hfix
  have hsum := add_le_add hpay hf
  rw [← add_mul,hon,one_mul] at hsum
  linarith

end
end DiskCovering.N29.Lower.Classification.TenInnerRadial
