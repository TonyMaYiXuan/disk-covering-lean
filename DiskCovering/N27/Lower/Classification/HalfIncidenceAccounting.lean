module

public import DiskCovering.N27.Lower.Classification.FifteenSupportPrice

@[expose] public section

/-! Exact half-incidence accounting.  A physical owner is paid once, a
physical shell vertex is paid once, and each shell edge receives the mean
of its two endpoint prices.  Repeated owners may occur anywhere in the
cycle.  No cyclic monotonicity of the support word is used. -/
namespace DiskCovering.N27.Classification.HalfIncidenceAccounting
open SupportAccounting
open scoped BigOperators

theorem sum_fibers {k b : ℕ} (owner : Fin k → Fin b) (f : Fin k → ℝ) :
    (∑ o ∈ used owner, ∑ i ∈ Finset.univ.filter (fun i => owner i = o), f i) =
      ∑ i : Fin k, f i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : owner i ∈ used owner := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp [hmem]

theorem sum_owner_weighted {k b : ℕ} (owner : Fin k → Fin b)
    (w : Fin b → ℝ) (f : Fin k → ℝ) :
    (∑ i : Fin k, w (owner i) * f i) =
      ∑ o ∈ used owner, w o * ∑ i ∈ Finset.univ.filter (fun i => owner i = o), f i := by
  rw [← sum_fibers owner (fun i => w (owner i) * f i)]
  apply Finset.sum_congr rfl
  intro o ho
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem sum_owner_share {k b : ℕ} (owner : Fin k → Fin b) (f : Fin b → ℝ) :
    (∑ i : Fin k, f (owner i) / multiplicity owner (owner i)) =
      ∑ o ∈ used owner, f o := by
  rw [← sum_fibers owner (fun i => f (owner i) / multiplicity owner (owner i))]
  apply Finset.sum_congr rfl
  intro o ho
  have hm : (multiplicity owner o : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (multiplicity_pos owner ho))
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => owner i = o), f o / multiplicity owner o := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = (multiplicity owner o : ℝ) * (f o / multiplicity owner o) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rfl
    _ = _ := by field_simp [hm]

theorem vertex_half_sum {k : ℕ} (next : Equiv.Perm (Fin k)) (v : Fin k → ℝ) :
    (∑ i : Fin k, (v i + v (next i)) / 2) = ∑ i : Fin k, v i := by
  rw [(Finset.sum_div Finset.univ (fun i => v i + v (next i)) 2).symm,
    Finset.sum_add_distrib, Equiv.sum_comp next v]
  ring

noncomputable def direction {k b : ℕ} (owner : Fin k → Fin b) (eta common : Fin b → ℝ)
    (endpoint : Fin k → ℝ) : ℝ :=
  ∑ o ∈ used owner, ((1 - eta o) *
    ∑ i ∈ Finset.univ.filter (fun i => owner i = o), endpoint i + eta o * common o)

noncomputable def contribution {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ) (i : Fin k) : ℝ :=
  (1 - eta (owner i)) * endpoint i +
    (eta (owner i) * common (owner i) + outer (owner i)) / multiplicity owner (owner i) +
      (vertex i + vertex (next i)) / 2

theorem contribution_sum {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ) :
    (∑ i : Fin k, contribution owner next eta common outer endpoint vertex i) =
      direction owner eta common endpoint + (∑ o ∈ used owner, outer o) +
        ∑ i : Fin k, vertex i := by
  unfold contribution
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_owner_weighted owner (fun o => 1 - eta o) endpoint,
    sum_owner_share owner (fun o => eta o * common o + outer o),
    vertex_half_sum, Finset.sum_add_distrib]
  unfold direction
  rw [Finset.sum_add_distrib]
  ring

theorem sum_limit {k b : ℕ} (owner : Fin k → Fin b) (c1 c2 : ℝ)
    (hmax : ∀ o, multiplicity owner o ≤ 2) :
    (∑ i : Fin k, if multiplicity owner (owner i) = 1 then c1 else c2) =
      ((singles owner).card : ℝ) * c1 + 2 * (repeated owner).card * c2 := by
  classical
  rw [← sum_fibers owner (fun i => if multiplicity owner (owner i) = 1 then c1 else c2)]
  have hlocal (o : Fin b) (ho : o ∈ used owner) :
      (∑ i ∈ Finset.univ.filter (fun i => owner i = o),
        if multiplicity owner (owner i) = 1 then c1 else c2) =
      (if multiplicity owner o = 1 then c1 else 0) +
        (if 2 ≤ multiplicity owner o then 2 * c2 else 0) := by
    have hpos := multiplicity_pos owner ho
    have hm := hmax o
    have he : (∑ i ∈ Finset.univ.filter (fun i => owner i = o),
        if multiplicity owner (owner i) = 1 then c1 else c2) =
        (multiplicity owner o : ℝ) * (if multiplicity owner o = 1 then c1 else c2) := by
      calc
        _ = ∑ _i ∈ Finset.univ.filter (fun i => owner i = o),
            if multiplicity owner o = 1 then c1 else c2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
    rw [he]
    rcases (show multiplicity owner o = 1 ∨ multiplicity owner o = 2 by omega) with hm | hm
    · simp [hm]
    · simp [hm]
  rw [Finset.sum_congr rfl hlocal, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [singles, repeated, Finset.sum_const, nsmul_eq_mul]
  ring

theorem paid_bound {k b : ℕ} (owner : Fin k → Fin b) (next : Equiv.Perm (Fin k))
    (eta common outer : Fin b → ℝ) (endpoint vertex : Fin k → ℝ)
    (mass c1 c2 cO : ℝ) (hk : 0 < k)
    (hmax : ∀ o, multiplicity owner o ≤ 2)
    (hbudget : Real.pi * mass ≤ direction owner eta common endpoint +
      (∑ o : Fin b, outer o) + ∑ i : Fin k, vertex i)
    (hpoint : ∀ i, contribution owner next eta common outer endpoint vertex i <
      if multiplicity owner (owner i) = 1 then c1 else c2)
    (houter : ∀ o ∉ used owner, outer o ≤ cO) :
    Real.pi * mass < ((singles owner).card : ℝ) * c1 +
      2 * (repeated owner).card * c2 +
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO := by
  classical
  have husedCount := singles_add_repeated owner
  have hstrict : (∑ i : Fin k, contribution owner next eta common outer endpoint vertex i) <
      ∑ i : Fin k, if multiplicity owner (owner i) = 1 then c1 else c2 := by
    apply Finset.sum_lt_sum
    · exact fun i hi => (hpoint i).le
    · exact ⟨⟨0, hk⟩, Finset.mem_univ _, hpoint _⟩
  rw [contribution_sum, sum_limit owner c1 c2 hmax] at hstrict
  have hout : (∑ o ∈ Finset.univ \ used owner, outer o) ≤
      ((Finset.univ \ used owner).card : ℝ) * cO := by
    calc
      _ ≤ ∑ _o ∈ Finset.univ \ used owner, cO := by
        apply Finset.sum_le_sum
        intro o ho
        exact houter o (Finset.mem_sdiff.mp ho).2
      _ = _ := by simp
  have hsplit : (∑ o : Fin b, outer o) =
      (∑ o ∈ used owner, outer o) + ∑ o ∈ Finset.univ \ used owner, outer o := by
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
    ring
  have hcard : (Finset.univ \ used owner).card + (singles owner).card +
      (repeated owner).card = b := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (used owner))
    simpa only [Finset.card_univ, Fintype.card_fin, ← husedCount, add_assoc] using hc
  have hcardR : ((Finset.univ \ used owner).card : ℝ) + (singles owner).card +
      (repeated owner).card = b := by exact_mod_cast hcard
  rw [hsplit] at hbudget
  have hco : ((Finset.univ \ used owner).card : ℝ) * cO =
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO := by
    rw [← hcardR]
    ring
  linarith

theorem paid_bound_with_extra {k b : ℕ} (owner : Fin k → Fin b)
    (next : Equiv.Perm (Fin k)) (eta common outer : Fin b → ℝ)
    (endpoint vertex : Fin k → ℝ) (mass extra c1 c2 cO : ℝ) (hk : 0 < k)
    (hmax : ∀ o, multiplicity owner o ≤ 2)
    (hbudget : Real.pi * mass ≤ direction owner eta common endpoint +
      (∑ o : Fin b, outer o) + (∑ i : Fin k, vertex i) + extra)
    (hpoint : ∀ i, contribution owner next eta common outer endpoint vertex i <
      if multiplicity owner (owner i) = 1 then c1 else c2)
    (houter : ∀ o ∉ used owner, outer o ≤ cO) :
    Real.pi * mass < ((singles owner).card : ℝ) * c1 +
      2 * (repeated owner).card * c2 +
      ((b : ℝ) - (singles owner).card - (repeated owner).card) * cO + extra := by
  have he : Real.pi * (mass - extra / Real.pi) = Real.pi * mass - extra := by
    field_simp [Real.pi_ne_zero]
  have h := paid_bound owner next eta common outer endpoint vertex
    (mass - extra / Real.pi) c1 c2 cO hk hmax
    (by rw [he]; linarith) hpoint houter
  rw [he] at h
  linarith

end DiskCovering.N27.Classification.HalfIncidenceAccounting
