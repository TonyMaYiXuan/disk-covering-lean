module

public import DiskCovering.N29.Lower.Classification.OwnerCharge
public import DiskCovering.N29.Lower.Classification.OwnerArea
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators Classical
noncomputable section

private theorem working_count {n : ℕ} {e : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (hρ : ρ < 2/9) :
    C.count + 10 ≤ n := by
  have hr := cover_radius_pos h.covering
  have ht := ten_of_serves_core
    (show ServesCore e ρ (NineDisk.others e ρ) from
      fun _ hp => NineDisk.closed_core h.covering (by linarith) hp) hr hρ
  have hsub : unitBoundaryCells e ⊆ NineDisk.touches e ρ := by
    intro i hi
    obtain ⟨_,x,hx,hcell⟩ := Finset.mem_filter.mp hi
    exact NineDisk.mem_touches.mpr ⟨x,hx,cell_distance_le h.covering hcell⟩
  have hb := Finset.card_le_card hsub
  have hsum : (NineDisk.others e ρ).card+(NineDisk.touches e ρ).card=n := by
    simpa [NineDisk.others] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (NineDisk.touches e ρ))
  rw [C.count_eq_boundary_card]
  omega

private theorem price_count {n : ℕ} {e : Fin n → Point} {ρ q p c : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (hq : 1 < q) (hρ : ρ < 1/2)
    (hqρ : q*ρ = 1) (hp : q^2-1 ≤ p)
    (prices : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → -c ≤ Overlap.phi q p t) :
    2*p*Real.pi-(2*c+1)*C.count ≤ (2*(n:ℝ)-C.count-2)*(26/10) := by
  have h1 := Overlap.price_sum h C hq hρ hqρ hp prices
  have h2 := mul_le_mul_of_nonneg_left (owner_area_bound h C hρ) (sq_nonneg q)
  have hs : q^2*ρ^2=1 := by rw [← mul_pow,hqρ]; norm_num
  have hf := (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_count C) h hρ
  have hf' : ((voronoiFaces e).card:ℝ) + C.count + 2 = 2*n := by exact_mod_cast hf
  calc
    _ ≤ q^2 * ((voronoiFaces e).card*(26/10 : ℝ)*ρ^2) := h1.trans h2
    _ = (voronoiFaces e).card*(26/10 : ℝ) := by
      rw [show q^2 * ((voronoiFaces e).card*(26/10 : ℝ)*ρ^2) =
        (voronoiFaces e).card*(26/10 : ℝ)*(q^2*ρ^2) by ring,hs,mul_one]
    _ = _ := by linarith only [hf']

/-- The working radius is chosen before radial normalization. All counts,
face areas, handovers and charges in the contradiction are computed on
that one physical normalized family, which still has exactly n labels. -/
theorem at_least_28 {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (hc : covers n d r) (hu : r ≤ (Root.cap:ℝ)) : 28 ≤ n := by
  obtain ⟨_,e,_,_,_,h⟩ := strict_cover_has_fixed_radial_general_position hc
    (hu.trans_lt (by norm_num [Root.cap] : (Root.cap:ℝ) < 100/451)) (by norm_num)
  obtain ⟨C⟩ := boundaryCycle_exists h (by norm_num)
  have hp := price_count h C (q := 451/100) (p := 22) (c := 43/50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => Overlap.lower_451)
  have hb := working_count h C (by norm_num)
  by_contra! hn
  have hn' : (n:ℝ) ≤ 27 := by exact_mod_cast (by omega : n ≤ 27)
  have hb' : (C.count:ℝ) ≤ 17 := by exact_mod_cast (by omega : C.count ≤ 17)
  linarith [Real.pi_gt_d2]

theorem radius_10_49 {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (hc : covers n d r) (hn : n ≤ 29) : 10/49 ≤ r := by
  by_contra! hr
  obtain ⟨_,e,_,_,_,h⟩ := strict_cover_has_fixed_radial_general_position hc hr (by norm_num)
  obtain ⟨C⟩ := boundaryCycle_exists h (by norm_num)
  have hp := price_count h C (q := 49/10) (p := 24) (c := 14/25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => Overlap.lower_49)
  have hn' : (n:ℝ) ≤ 29 := by exact_mod_cast hn
  linarith [Real.pi_gt_d2,show 0 ≤ (C.count:ℝ) by positivity]

end
end DiskCovering.N29.Lower.Classification
