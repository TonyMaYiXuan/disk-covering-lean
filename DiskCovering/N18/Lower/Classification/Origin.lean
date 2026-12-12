module

public import DiskCovering.N18.Lower.Classification.Prepared
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

/-! The geometric and finite-algebraic content of single-deep-point location.
`same_origin_budget` charges precisely two edges to one selected incident
vertex; it never selects a different origin disk for each edge. The remaining
topological and capacity hypotheses are explicit in the statement. -/

namespace DiskCovering.N18.Lower.Classification.Origin
open Root (arcCapA)
open Geometry.Basic (common_witness_covers dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub weighted_sqDist_identity)

open scoped BigOperators

/-- A face containing the origin, together with its one common rod witness,
forces a vertex disk to contain the origin. -/
theorem vertex_covers_origin {ι : Type*} (s : Finset ι)
    (c : ι → Point) (w : ι → ℝ) (p : Point) (rho : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (c i).1 = 0)
    (hy : ∑ i ∈ s, w i * (c i).2 = 0)
    (hrods : ∀ i ∈ s, sqDist p (c i) ≤ rho ^ 2) :
    ∃ i ∈ s, sqNorm (c i) ≤ rho ^ 2 := by
  obtain ⟨i, hi, hdist⟩ := common_witness_covers s w c p (0, 0) rho
    hw hsum hx hy hrods
  exact ⟨i, hi, by simpa [sqNorm, sqDist] using hdist⟩

/-- The complete variance identity used in the written location argument. -/
theorem origin_variance_identity {ι : Type*} (s : Finset ι)
    (c : ι → Point) (w : ι → ℝ) (p : Point)
    (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∑ i ∈ s, w i * (c i).1 = 0)
    (hy : ∑ i ∈ s, w i * (c i).2 = 0) :
    (∑ i ∈ s, w i * sqNorm (c i)) + sqNorm p =
      ∑ i ∈ s, w i * sqDist p (c i) := by
  have hid := weighted_sqDist_identity s w c p (0, 0) hsum hx hy
  simp only [sqDist, zero_sub, neg_sq, sqNorm] at hid ⊢
  linarith

/-- A boundary owner at radius less than one half cannot also cover zero. -/
theorem boundary_disk_not_origin {c q : Point} {rho : ℝ}
    (hr : 0 ≤ rho) (hhalf : rho < 1 / 2)
    (hq : sqNorm q = 1) (hqc : sqDist q c ≤ rho ^ 2) :
    rho ^ 2 < sqNorm c := by
  by_contra hn
  have hc : sqNorm c ≤ rho ^ 2 := le_of_not_gt hn
  have hlc := length_le_of_sq_le hr hc
  have hlqc : length (vsub q c) ≤ rho :=
    length_le_of_sq_le hr hqc
  have htri := length_vsub_triangle q c (0, 0)
  have hqone : length q = 1 := by simp [length, hq]
  have hqzero : vsub q (0, 0) = q := by ext <;> simp [vsub]
  have hczero : vsub c (0, 0) = c := by ext <;> simp [vsub]
  rw [hqzero, hczero, hqone] at htri
  linarith

/-- Once the circle vertices are excluded, a face in its inner filling gives
an actual omitted inner site. With at most one omission its identity is unique.
The hypotheses retain the original inner set and original face labels. -/
theorem unique_omitted_origin {ι : Type*} [DecidableEq ι]
    (inner circle face : Finset ι) (c : ι → Point)
    (w : ι → ℝ) (p : Point) (rho : ℝ)
    (hface : face ⊆ inner)
    (homitted : (inner \ circle).card ≤ 1)
    (hcircle : ∀ i ∈ circle, rho ^ 2 < sqNorm (c i))
    (hw : ∀ i ∈ face, 0 ≤ w i) (hsum : ∑ i ∈ face, w i = 1)
    (hx : ∑ i ∈ face, w i * (c i).1 = 0)
    (hy : ∑ i ∈ face, w i * (c i).2 = 0)
    (hrods : ∀ i ∈ face, sqDist p (c i) ≤ rho ^ 2) :
    ∃! i, i ∈ inner \ circle ∧ sqNorm (c i) ≤ rho ^ 2 := by
  obtain ⟨i, hif, hio⟩ := vertex_covers_origin face c w p rho hw hsum hx hy hrods
  have hinc : i ∉ circle := fun hi => (not_lt_of_ge hio) (hcircle i hi)
  have him : i ∈ inner \ circle := Finset.mem_sdiff.mpr ⟨hface hif, hinc⟩
  refine ⟨i, ⟨him, hio⟩, ?_⟩
  intro j hj
  exact (Finset.card_le_one.mp homitted) j hj.1 i him

theorem no_origin_face_if_no_omission {ι : Type*} [DecidableEq ι]
    (circle face : Finset ι) (c : ι → Point)
    (w : ι → ℝ) (p : Point) (rho : ℝ)
    (hface : face ⊆ circle)
    (hcircle : ∀ i ∈ circle, rho ^ 2 < sqNorm (c i))
    (hw : ∀ i ∈ face, 0 ≤ w i) (hsum : ∑ i ∈ face, w i = 1)
    (hx : ∑ i ∈ face, w i * (c i).1 = 0)
    (hy : ∑ i ∈ face, w i * (c i).2 = 0)
    (hrods : ∀ i ∈ face, sqDist p (c i) ≤ rho ^ 2) : False := by
  obtain ⟨i, hi, ho⟩ := vertex_covers_origin face c w p rho hw hsum hx hy hrods
  exact (not_lt_of_ge ho) (hcircle i (hface hi))

/-- The normalized algebraic improvement behind J: an endpoint at distance
at most one from the origin has cos(angle(x,w)) at least |w|/2. No angle
branch is silently introduced in this polynomial statement. -/
theorem origin_endpoint_dot {x w : Point}
    (hx : length x ≤ 1) (hw : 2 ≤ sqNorm w)
    (hrod : sqDist x w ≤ 1) :
    length x * sqNorm w ≤ 2 * dot x w := by
  have hs0 := length_nonneg x
  have hs2 := length_sq x
  have hid : sqDist x w = sqNorm x + sqNorm w - 2 * dot x w := by
    dsimp [sqDist, sqNorm, dot]
    ring
  have hproduct : 0 ≤ (1 - length x) * (sqNorm w - 1 - length x) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [hproduct]

/-- The two exceptional incident slots form a single set. Their cardinality,
the injective owner-resource use, and the one-circle shadow inequality are
separate hypotheses, so repeated guards cannot be charged twice. -/
theorem same_origin_budget {k : ℕ} (hk : 0 < k)
    (arc shadow : Fin k → ℝ) (incident : Finset (Fin k))
    (price bF bJ L : ℝ)
    (hcount : incident.card = 2) (hp : 0 ≤ price)
    (hresource : L ≤ ∑ i, arc i)
    (hF : ∀ i ∉ incident, shadow i + price * arc i < bF)
    (hJ : ∀ i ∈ incident, shadow i + price * arc i < bJ) :
    (∑ i, shadow i) < ((k : ℝ) - 2) * bF + 2 * bJ - price * L := by
  classical
  let bound : Fin k → ℝ := fun i => if i ∈ incident then bJ else bF
  have hterm : ∀ i, shadow i + price * arc i < bound i := by
    intro i
    by_cases hi : i ∈ incident
    · simpa [bound, hi] using hJ i hi
    · simpa [bound, hi] using hF i hi
  let i0 : Fin k := ⟨0, hk⟩
  have hsum : (∑ i : Fin k, (shadow i + price * arc i)) < ∑ i, bound i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (hterm i).le
    · exact ⟨i0, Finset.mem_univ _, hterm i0⟩
  have hbound : (∑ i, bound i) = ((k : ℝ) - 2) * bF + 2 * bJ := by
    have hsplit : (∑ i, bound i) =
        (∑ i ∈ incident, bound i) +
        ∑ i ∈ Finset.univ \ incident, bound i := by
      exact (Finset.sum_add_sum_compl incident bound).symm
    have hcard : (Finset.univ \ incident).card = k - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hcount]
    have htwo : 2 ≤ k := by
      have h := Finset.card_le_card (Finset.subset_univ incident)
      simpa [hcount] using h
    rw [hsplit]
    have hfirst : (∑ i ∈ incident, bound i) = 2 * bJ := by
      calc
        _ = ∑ _i ∈ incident, bJ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [bound, hi]
        _ = _ := by simp [hcount]
    have hsecond : (∑ i ∈ Finset.univ \ incident, bound i) =
        ((k : ℝ) - 2) * bF := by
      have heq : (∑ i ∈ Finset.univ \ incident, bound i) =
          ((Finset.univ \ incident).card : ℝ) * bF := by
        calc
          _ = ∑ _i ∈ Finset.univ \ incident, bF := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [bound, (Finset.mem_sdiff.mp hi).2]
          _ = _ := by simp
      rw [heq, hcard, Nat.cast_sub htwo]
      norm_num
    rw [hfirst, hsecond]
    ring
  rw [hbound, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hpay := mul_le_mul_of_nonneg_left hresource hp
  linarith

theorem six_cycle_origin_exclusion (arc shadow : Fin 6 → ℝ)
    (incident : Finset (Fin 6)) (hcount : incident.card = 2)
    (hresource : 1 - 5 * (arcCapA : ℝ) ≤ ∑ i, arc i)
    (hcover : 1 ≤ ∑ i, shadow i)
    (hF : ∀ i ∉ incident, shadow i + (21 / 5) * arc i < 679 / 1250)
    (hJ : ∀ i ∈ incident, shadow i + (21 / 5) * arc i < 993 / 2000) : False := by
  have h := same_origin_budget (by decide : 0 < 6) arc shadow incident
    (21 / 5) (679 / 1250) (993 / 2000) (1 - 5 * (arcCapA : ℝ))
    hcount (by norm_num) hresource hF hJ
  norm_num [arcCapA] at h
  linarith

theorem five_cycle_origin_exclusion (arc shadow : Fin 5 → ℝ)
    (incident : Finset (Fin 5)) (hcount : incident.card = 2)
    (hresource : 1 - 7 * (arcCapA : ℝ) ≤ ∑ i, arc i)
    (hcover : 1 ≤ ∑ i, shadow i)
    (hF : ∀ i ∉ incident, shadow i + (3 / 2) * arc i < 3053 / 10000)
    (hJ : ∀ i ∈ incident, shadow i + (3 / 2) * arc i < 1477 / 5000) : False := by
  have h := same_origin_budget (by decide : 0 < 5) arc shadow incident
    (3 / 2) (3053 / 10000) (1477 / 5000) (1 - 7 * (arcCapA : ℝ))
    hcount (by norm_num) hresource hF hJ
  norm_num [arcCapA] at h
  linarith

end DiskCovering.N18.Lower.Classification.Origin
