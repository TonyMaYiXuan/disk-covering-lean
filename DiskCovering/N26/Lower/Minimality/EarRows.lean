module

public import DiskCovering.N26.Lower.Minimality.EarDebit

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_nonneg length_sq)

open DiskCovering.N26.Lower.Minimality.EndpointPrices Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitCircleFootprint Geometry.Radial.RadialNormalization
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open scoped BigOperators Classical
noncomputable section

namespace EarRows
variable {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)

def θ (i : Fin C.count) := Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i)))
def W (i : Fin C.count) := cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2)
def r (i : Fin C.count) := length (c (C.owner i))/workingUpper

variable (h : NormalizedCover c workingUpper)
def y (i : Fin C.count) := (owner_footprint_parameter C h i).choose

theorem y_mem (i : Fin C.count) : y C h i∈Set.Icc (0:ℝ) (27/20) :=
  (owner_footprint_parameter C h i).choose_spec.1

include h in
theorem r_mem (i : Fin C.count) : r C i∈Set.Icc ((q:ℝ)-1) (q:ℝ) := by
  have hp := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far h.covering ((C.owner_range _).2 ⟨i,rfl⟩)
  have hh := h.radial_wall (C.owner i)
  have hs := length_sq (c (C.owner i))
  have hu : length (c (C.owner i)) ≤ 1 := by
    by_contra! hn
    nlinarith [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1) hn,sq_nonneg workingUpper]
  constructor <;> dsimp only [r]
  · apply (le_div_iff₀ workingUpper_pos).2
    norm_num [q,workingUpper] at hp ⊢
    linarith
  · apply (div_le_iff₀ workingUpper_pos).2
    norm_num [q,workingUpper]
    exact hu

theorem r_sq (i : Fin C.count) :
    (r C i)^2 = (q:ℝ)^2+1-2*(q:ℝ)*Real.cos (y C h i) := by
  obtain ⟨_,_,hc,hs⟩ := (owner_footprint_parameter C h i).choose_spec
  have h₁ := congrArg (fun x : ℝ => x^2) hc
  have h₂ := congrArg (fun x : ℝ => x^2) hs
  have h₃ := congrArg (fun x : ℝ => (r C i)^2*x) (Real.sin_sq_add_cos_sq (footprint (y C h i)))
  change (r C i*Real.cos (footprint (y C h i)))^2 = ((q:ℝ)-Real.cos (y C h i))^2 at h₁
  change (r C i*Real.sin (footprint (y C h i)))^2 = Real.sin (y C h i)^2 at h₂
  nlinarith only [h₁,h₂,h₃,Real.sin_sq_add_cos_sq (y C h i)]

theorem W_eq (i : Fin C.count) : W C i=r C i*r C (C.next i)*Real.sin (θ C i)/2 := by
  dsimp only [W,θ,r]
  rw [Geometry.Basic.SignedAngle.cross_value]
  field_simp [workingUpper_pos.ne']

include h in
theorem θ_nonneg (i : Fin C.count) : 0 ≤ θ C i := (owner_angular_range C h i).1.1

/-- The neighboring-edge refunds may be attached to either physical endpoint. -/
theorem three_prices (i : Fin C.count) :
    (-1824:ℝ)/1000+11*θ C i ≤ W C i ∧
    (-1262:ℝ)/1000+11*θ C i ≤ W C i+(86/100)*y C h i ∧
    (-1262:ℝ)/1000+11*θ C i ≤ W C i+(86/100)*y C h (C.next i) := by
  let j := C.next i
  let u := r C i
  let v := r C j
  let a := y C h i
  let b := y C h j
  let s := footprint a+footprint b
  obtain ⟨_,ha,hac,has⟩ := (owner_footprint_parameter C h i).choose_spec
  obtain ⟨_,hb,hbc,hbs⟩ := (owner_footprint_parameter C h j).choose_spec
  have hrange := owner_angular_range C h i
  change θ C i∈Set.Icc (0:ℝ) (halfAngle workingUpper (c (C.owner i))+
    halfAngle workingUpper (c (C.owner j))) ∧ _ at hrange
  rw [←ha,←hb] at hrange
  have ht := (touching_endpoint_identities hac has hbc hbs).1
  change u*v*Real.sin s/2 = ((q:ℝ)*(Real.sin a+Real.sin b)-Real.sin (a+b))/2 at ht
  have hp := ear_adjacent_prices (y_mem C h i) (y_mem C h j)
  have hp' := (ear_adjacent_prices (y_mem C h j) (y_mem C h i)).2
  change _ ≤ phiAt 11 a+phiAt 11 b-Real.sin (a+b)/2 ∧ _ at hp
  change _ ≤ phiAt 11 b+phiAt 11 a-Real.sin (b+a)/2+(86/100)*b at hp'
  rw [add_comm b a] at hp'
  have u0 : 0 ≤ u := div_nonneg (length_nonneg _) workingUpper_pos.le
  have v0 : 0 ≤ v := div_nonneg (length_nonneg _) workingUpper_pos.le
  have lift (L d : ℝ) (hl : L≤d) (hend : L≤phiAt 11 a+phiAt 11 b-Real.sin (a+b)/2+d) :
      L+11*θ C i ≤ W C i+d := by
    have hh := trig_price_between (a := u*v/2) (b := 0) (t := 11) (d := d)
      (floor := L) (h := s) (x := θ C i) (by positivity) (by norm_num) hrange.2 hrange.1
      (by simpa using hl) (by dsimp [phiAt] at hend; dsimp only [s] at ht ⊢; push_cast at hend; linarith)
    rw [W_eq]
    change L+11*θ C i ≤ u*v*Real.sin (θ C i)/2+d
    linarith
  have ha0 : 0 ≤ a := (y_mem C h i).1
  have hb0 : 0 ≤ b := (y_mem C h j).1
  exact ⟨by simpa using lift (-1824/1000) 0 (by norm_num) (by linarith [hp.1]),
    lift _ _ (by linarith) hp.2,lift _ _ (by linarith) (by linarith only [hp'])⟩

theorem short_sector {u v x : ℝ} (hu : (q:ℝ)-1 ≤ u) (hv : (q:ℝ)-1 ≤ v)
    (hx : x∈Set.Icc (0:ℝ) (63/100)) : (495/100)*x ≤ u*v*Real.sin x/2 := by
  have m0 : 0 ≤ (q:ℝ)-1 := by norm_num [q]
  have prod := mul_le_mul hu hv m0 (m0.trans hu)
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound (63/100) (588/1000) 1
    (by decide +kernel)).1
  push_cast at hs
  have tg := trig_price_between (a := (((q:ℝ)-1)^2)/2) (b := 0) (t := 495/100)
    (d := 0) (floor := 0) (h := 63/100) (x := x) (by positivity) (by norm_num)
    (by linarith [Real.pi_gt_three]) hx (by simp) (by norm_num [q] at *; linarith)
  have hpos := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_gt_three])
  have prodSq : ((q:ℝ)-1)^2 ≤ u*v := by simpa only [pow_two] using prod
  calc (495/100)*x ≤ (((q:ℝ)-1)^2)/2*Real.sin x := by linarith only [tg]
    _ = ((q:ℝ)-1)^2*Real.sin x/2 := by ring
    _ ≤ u*v*Real.sin x/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right prodSq hpos) (by norm_num)

include h in
theorem short_W (i : Fin C.count) (hi : θ C i ≤ 63/100) : (495/100)*θ C i ≤ W C i := by
  rw [W_eq]
  exact short_sector (r_mem C h i).1 (r_mem C h (C.next i)).1 ⟨θ_nonneg C h i,hi⟩

/-- At most two original elementary angular increments fit into a total of
0.63 radians in a ≤25-site, 15- or 16-owner physical competitor. -/
theorem at_most_two_small {m : ℕ} {d : Fin m → Point} (C : BoundaryCycle d)
    (h : NormalizedCover d workingUpper) (hm : m≤25) (hb : C.count=15 ∨ C.count=16)
    (S : Finset (Fin C.count)) (hs : (∑ i ∈ S, θ C i) ≤ 63/100) : S.card≤2 := by
  by_contra! large
  let T := Finset.univ \ S
  have single (i : Fin C.count) (hi : i∈S) : θ C i ≤ 63/100 :=
    (Finset.single_le_sum (fun j (_ : j∈S) => θ_nonneg C h j) hi).trans hs
  have hshort := Finset.sum_le_sum (s := S) (fun i hi => short_W C h i (single i hi))
  have hord := Finset.sum_le_sum (s := T) (fun i _ => (three_prices C h i).1)
  have htot := Finset.sum_sdiff (f := θ C) (Finset.subset_univ S)
  have hall := Finset.sum_sdiff (f := W C) (Finset.subset_univ S)
  change (∑ i ∈ T,θ C i)+(∑ i ∈ S,θ C i)=_ at htot
  change (∑ i ∈ T,W C i)+(∑ i ∈ S,W C i)=_ at hall
  have total : (∑ i,θ C i)=2*Real.pi := sum_actual_angles C h
  have upper : (∑ i,W C i) ≤ (Fintype.card (VoronoiFace d):ℝ)*Geometry.UnitDiskVoronoi.VoronoiStarArea.A := sum_face_upper C h
  rw [←Finset.mul_sum] at hshort
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hord
  have nt : T.card+S.card=C.count := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Nat.sub_add_cancel]
    · simp
    · exact Finset.card_le_card (Finset.subset_univ S)
  have hf := face_count_eq C h
  rcases hb with h15|h16
  · have nf : (Fintype.card (VoronoiFace d):ℝ) ≤ 33 := by exact_mod_cast (show Fintype.card (VoronoiFace d)≤33 by omega)
    have ns : (T.card:ℝ) ≤ 12 := by exact_mod_cast (show T.card≤12 by omega)
    nlinarith only [hshort,hord,htot,hall,total,upper,hs,ns,mul_le_mul_of_nonneg_right nf area_bounds.1,
      area_bounds.2,Real.pi_gt_d20]
  · have nf : (Fintype.card (VoronoiFace d):ℝ) ≤ 32 := by exact_mod_cast (show Fintype.card (VoronoiFace d)≤32 by omega)
    have ns : (T.card:ℝ) ≤ 13 := by exact_mod_cast (show T.card≤13 by omega)
    nlinarith only [hshort,hord,htot,hall,total,upper,hs,ns,mul_le_mul_of_nonneg_right nf area_bounds.1,
      area_bounds.2,Real.pi_gt_d20]

end EarRows
end
end DiskCovering.N26.Lower.Minimality
