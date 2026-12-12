module

public import DiskCovering.Geometry.FiniteComplex.FiniteIntervalCover
public import DiskCovering.Geometry.Radial.RadialBoundaryRegularity

@[expose] public section

namespace DiskCovering.Geometry.Radial.FiniteIntervalCover
open FiniteComplex.FiniteIntervalCover (length_le_sum)
open scoped BigOperators

open DiskCovering.Geometry.UnitDiskVoronoi
open UnitDiskVoronoi.RadialBoundaryRegularity

/-- Each supplied arc is an actual image of its interval under boundaryPoint.
The harmless [-1,2] window permits any centered half-width at most 1/2.
The intervals can overlap and their endpoints can coincide. -/
theorem circle_length_budget {ι : Type*} [Fintype ι]
    (lo hi : ι → ℝ)
    (hbox : ∀ i, -1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 2)
    (hcover : ∀ t : ℝ, ∃ i, ∃ u ∈ Set.Icc (lo i) (hi i),
      boundaryPoint t=boundaryPoint u) :
    1 ≤ ∑ i, (hi i-lo i) := by
  classical
  let S : ℝ := ∑ i, (hi i-lo i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hbox i).2.1
  have hN (N : ℕ) : (N : ℝ) ≤ ((N : ℝ)+2)*S := by
    let lower : ι × Fin (N+2) → ℝ := fun p => lo p.1+(p.2.val : ℝ)-1
    let upper : ι × Fin (N+2) → ℝ := fun p => hi p.1+(p.2.val : ℝ)-1
    have hvalid (p : ι × Fin (N+2)) : lower p ≤ upper p := by
      dsimp [lower,upper]
      linarith [(hbox p.1).2.1]
    have hc (x : ℝ) (hx0 : 0<x) (hxN : x<(N : ℝ)) :
        ∃ p ∈ (Finset.univ : Finset (ι × Fin (N+2))), lower p ≤ x ∧ x ≤ upper p := by
      obtain ⟨i,u,hu,he⟩ := hcover x
      obtain ⟨k,hk⟩ := boundaryPoint_eq_implies_int_turn he
      have hklo : (-1:ℤ) ≤ k := by
        have hr : (-2:ℝ) < (k : ℝ) := by rw [← hk]; linarith [(hbox i).2.2,hu.2]
        have hz : (-2:ℤ) < k := by exact_mod_cast hr
        omega
      have hkhi : k ≤ (N : ℤ) := by
        have hr : (k : ℝ) < (N : ℝ)+1 := by rw [← hk]; linarith [(hbox i).1,hu.1]
        have hz : k < (N : ℤ)+1 := by exact_mod_cast hr
        omega
      let n : Fin (N+2) := ⟨(k+1).toNat, by omega⟩
      have hn : (n.val : ℝ)-1=(k : ℝ) := by
        have hz : (n.val : ℤ)=k+1 := by dsimp [n]; omega
        have hr : (n.val : ℝ)=(k : ℝ)+1 := by exact_mod_cast hz
        linarith
      refine ⟨(i,n),Finset.mem_univ _,?_,?_⟩ <;>
        dsimp only [lower,upper] <;> linarith [hu.1,hu.2]
    have h := length_le_sum Finset.univ lower upper (L := 0) (H := N) (fun p _ => hvalid p) hc
    have hs : (∑ p : ι × Fin (N+2), (upper p-lower p))=((N : ℝ)+2)*S := by
      simp only [lower,upper,show ∀ a b k : ℝ, (b+k-1)-(a+k-1)=b-a by intros; ring,
        Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Finset.mul_sum]
      push_cast
      ring
    rw [hs,sub_zero] at h
    exact h
  by_contra hn
  have hS : S<1 := lt_of_not_ge hn
  obtain ⟨N,hNg⟩ := exists_nat_gt (2*S/(1-S))
  have hmul := (div_lt_iff₀ (by linarith : 0<1-S)).mp hNg
  have hbound := hN N
  nlinarith only [hmul,hbound]

end DiskCovering.Geometry.Radial.FiniteIntervalCover
