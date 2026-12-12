module

public import DiskCovering.N16.Lower.Classification.CoreFanActualWinding

@[expose] public section

/-! The same real internal fan ring carries one full turn, not merely a
nonzero winding.  The directed boundary chooses its actual orientation. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

theorem twoCore_inner_boundary_full_turn (ρ : ℝ) (s : TwoCoreInput ρ) :
    |∑ e ∈ actualDirectedBoundary (innerVoronoiFaces s.centers),
      boundaryAngleWeight s.centers e| = 2*Real.pi := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  have heq := innerVoronoiFaces_boundary_angle_sum s.cover s.general_position.distinct
    s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple hsmall
  have hw := model.actual_boundary_angle_sum s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple hsmall
  rcases hw with h | h <;> rw [heq] at h <;> rw [h] <;> simp [abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]

/-- The full turn is on the very same `s.inner_order` ring, in whichever
direction is the original directed III-face boundary. -/
theorem twoCore_actual_core_ring_full_turn (ρ : ℝ) (s : TwoCoreInput ρ) :
    ∃ (n : ℕ) (hn : n = s.I),
      let site := twoCoreInnerSite ρ s n hn
      let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
      (E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∧
        |∑ i : Fin n, signedIncrement (s.centers (site i))
          (s.centers (site (finRotate n i)))| = 2*Real.pi) ∨
      (E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) ∧
        |∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
          (s.centers (site i))| = 2*Real.pi) := by
  obtain ⟨n,hn,hw⟩ := twoCore_actual_core_ring_winding ρ s
  let site := twoCoreInnerSite ρ s n hn
  let E := actualDirectedBoundary (innerVoronoiFaces s.centers)
  have hsite := twoCoreInnerSite_injective ρ s n hn
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  have habs := twoCore_inner_boundary_full_turn ρ s
  change |∑ e ∈ E, boundaryAngleWeight s.centers e| = 2*Real.pi at habs
  refine ⟨n,hn,?_⟩
  change (E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) ∧
      |∑ i : Fin n, signedIncrement (s.centers (site i))
        (s.centers (site (finRotate n i)))| = 2*Real.pi) ∨
    (E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) ∧
      |∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
        (s.centers (site i))| = 2*Real.pi)
  rcases hw with ⟨hf,_⟩ | ⟨hr,_⟩
  · left
    change E = Finset.univ.image (fun i : Fin n => (site i,site (finRotate n i))) at hf
    refine ⟨hf,?_⟩
    have hmap : Function.Injective (fun i : Fin n => (site i,site (finRotate n i))) := by
      intro i j h
      exact hsite (congrArg Prod.fst h)
    have hweight : (∑ e ∈ E, boundaryAngleWeight s.centers e) =
        ∑ i : Fin n, signedIncrement (s.centers (site i))
          (s.centers (site (finRotate n i))) := by
      rw [hf,Finset.sum_image hmap.injOn]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (site i,site (finRotate n i)) ∈ E := by
        rw [hf]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (inner_boundary_angle_and_segment s.cover s.general_position.distinct s.normalized
        s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
        hsmall _ hi).1
    simpa only [hweight] using habs
  · right
    change E = Finset.univ.image (fun i : Fin n => (site (finRotate n i),site i)) at hr
    refine ⟨hr,?_⟩
    have hmap : Function.Injective (fun i : Fin n => (site (finRotate n i),site i)) := by
      intro i j h
      exact hsite (congrArg Prod.snd h)
    have hweight : (∑ e ∈ E, boundaryAngleWeight s.centers e) =
        ∑ i : Fin n, signedIncrement (s.centers (site (finRotate n i)))
          (s.centers (site i)) := by
      rw [hr,Finset.sum_image hmap.injOn]
      apply Finset.sum_congr rfl
      intro i _
      have hi : (site (finRotate n i),site i) ∈ E := by
        rw [hr]
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact (inner_boundary_angle_and_segment s.cover s.general_position.distinct s.normalized
        s.general_position.no_three s.general_position.no_four s.general_position.no_boundary_triple
        hsmall _ hi).1
    simpa only [hweight] using habs

/-- Sum strict normalized prices on a ring carrying at least one full
turn. This is shared by the F, Q, W and G budget calculations. -/
theorem winding_sum_strict_price {n : ℕ} (hn : 0 < n)
    (increment price : Fin n → ℝ)
    (hturn : 2*Real.pi ≤ |∑ i : Fin n, increment i|)
    (hprice : ∀ i, |increment i| < 2*Real.pi*price i) :
    1 < ∑ i : Fin n, price i := by
  have hsum := Finset.sum_lt_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => le_of_lt (hprice i))
    ⟨⟨0,hn⟩,Finset.mem_univ _,hprice ⟨0,hn⟩⟩
  have hfactor : (∑ i : Fin n, 2*Real.pi*price i) =
      2*Real.pi*(∑ i : Fin n, price i) := by rw [Finset.mul_sum]
  rw [hfactor] at hsum
  have hbound := Finset.abs_sum_le_sum_abs increment (Finset.univ : Finset (Fin n))
  have hh : 2*Real.pi < 2*Real.pi*(∑ i : Fin n, price i) :=
    lt_of_le_of_lt (le_trans hturn hbound) hsum
  by_contra hn
  have hnon : 0 ≤ (2*Real.pi)*(1 - ∑ i : Fin n, price i) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- The full-turn form for the actual two-core fan. -/
theorem full_turn_sum_strict_price {n : ℕ} (hn : 0 < n)
    (increment price : Fin n → ℝ)
    (hturn : |∑ i : Fin n, increment i| = 2*Real.pi)
    (hprice : ∀ i, |increment i| < 2*Real.pi*price i) :
    1 < ∑ i : Fin n, price i :=
  winding_sum_strict_price hn increment price (le_of_eq hturn.symm) hprice

/-- The slope-three supported-edge price gives a necessary strict upper
bound on the sum of the actual guard-owner arcs. -/
theorem full_turn_guard_arc_upper {n : ℕ} (hn : 0 < n)
    (increment arc : Fin n → ℝ)
    (hturn : |∑ i : Fin n, increment i| = 2*Real.pi)
    (hprice : ∀ i, |increment i| < 2*Real.pi*(19/40-3*arc i)) :
    (∑ i : Fin n, arc i) < ((n : ℝ)*(19/40)-1)/3 := by
  have hs := full_turn_sum_strict_price hn increment (fun i => 19/40-3*arc i) hturn hprice
  have he : (∑ i : Fin n, ((19/40 : ℝ)-3*arc i)) =
      (n : ℝ)*(19/40)-3*(∑ i : Fin n, arc i) := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    simp
  rw [he] at hs
  linarith

end
end DiskCovering.N16.Lower.Classification
