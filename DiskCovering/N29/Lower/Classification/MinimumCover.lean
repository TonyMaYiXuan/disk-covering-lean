module

public import DiskCovering.Geometry.Basic.Normalization
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (covers_radialProjection normalize_cover radialProjection radialProjection_inUnitDisk)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Set

private abbrev Config (n : ℕ) := (Fin n → Point) × ℝ

/-- Compactness is taken in the coordinate product topology. Distances in the
covering relation remain the original squared Euclidean distances. -/
theorem compact_disk : IsCompact {p : Point | inUnitDisk p} := by
  have square : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  apply square.of_isClosed_subset
  · change IsClosed {p : Point | (p.1 - 0)^2 + (p.2 - 0)^2 ≤ 1}
    apply isClosed_le _ continuous_const
    fun_prop
  · intro p hp
    change (p.1 - 0)^2 + (p.2 - 0)^2 ≤ 1 at hp
    change (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
    exact ⟨abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by linarith [sq_nonneg p.2])),
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by linarith [sq_nonneg p.1]))⟩

private def hits (n : ℕ) : Set (Config n) :=
  ⋂ p : {p : Point // inUnitDisk p}, ⋃ i : Fin n,
    {x : Config n | sqDist p.val (x.1 i) ≤ x.2^2}

private theorem closed_hits (n : ℕ) : IsClosed (hits n) := by
  apply isClosed_iInter
  intro p
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_le
  · dsimp [sqDist]
    fun_prop
  · fun_prop

private theorem mem_hits {n : ℕ} (x : Config n) :
    x ∈ hits n ↔ ∀ p : Point, inUnitDisk p → ∃ i, sqDist p (x.1 i) ≤ x.2^2 := by
  simp [hits]

private def bounded (n : ℕ) (R : ℝ) : Set (Config n) :=
  ({c : Fin n → Point | ∀ i, inUnitDisk (c i)} ×ˢ Icc 0 R) ∩ hits n

private theorem compact_bounded (n : ℕ) (R : ℝ) : IsCompact (bounded n R) := by
  have C : IsCompact {c : Fin n → Point | ∀ i, inUnitDisk (c i)} :=
    isCompact_pi_infinite (fun _ => compact_disk)
  exact (C.prod isCompact_Icc).inter_right (closed_hits n)

private theorem projected_mem {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (h : covers n c r) (hr : r ≤ R) :
    (fun i => radialProjection (c i), r) ∈ bounded n R := by
  refine ⟨⟨fun i => radialProjection_inUnitDisk _, h.1, hr⟩, ?_⟩
  exact (mem_hits _).mpr (covers_radialProjection h).2

/-- Attainment in the configuration space for this very disk budget. A
counterexample using 28 centers selects its minimum in the 28-center space. -/
theorem attained {M : ℕ} {c : Fin M → Point} {s : ℝ} (hc : covers M c s) :
    ∃ r, feasible M r ∧ r ≤ s ∧ ∀ t, feasible M t → r ≤ t := by
  let S := bounded M s
  have hn : S.Nonempty := ⟨_, projected_mem hc le_rfl⟩
  obtain ⟨x, hx, hm⟩ := (compact_bounded M s).exists_isMinOn hn
    (f := Prod.snd) continuous_snd.continuousOn
  obtain ⟨⟨_, hx0, hxs⟩, hh⟩ := hx
  refine ⟨x.2, ⟨x.1, hx0, (mem_hits x).mp hh⟩, hxs, ?_⟩
  rintro t ⟨d, hd⟩
  by_cases hts : t ≤ s
  · exact (isMinOn_iff.mp hm) _ (projected_mem hd hts)
  · exact hxs.trans (le_of_not_ge hts)

/-- Repetition of a physical center represents the same cover with more labels. -/
theorem feasible_pad {n M : ℕ} (hn : n ≤ M) {r : ℝ} (h : feasible n r) : feasible M r := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨base, _⟩ := hc.2 (0,0) (by norm_num [inUnitDisk, sqDist])
  let index (i : Fin M) : Fin n := if hi : i.val < n then ⟨i.val, hi⟩ else base
  refine ⟨fun i => c (index i), hc.1, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := hc.2 p hp
  refine ⟨j.castLE hn, ?_⟩
  simpa [index, j.isLt] using hj

/-- Two successive minima, first in radius then in the number of distinct
effective centers at the attained radius. All physical conclusions refer to d. -/
structure Minimum (M n : ℕ) (r : ℝ) (d : Fin n → Point) : Prop where
  count_pos : 0 < n
  count_le : n ≤ M
  covering : covers n d r
  privatePoints : PrivateWitnesses d r
  inside : ∀ i, inUnitDisk (d i)
  distinct : Function.Injective d
  radius_min : ∀ m ≤ M, ∀ t, feasible m t → r ≤ t
  count_min : ∀ m, feasible m r → n ≤ m

theorem minimum_from_cover {M : ℕ} {c : Fin M → Point} {s : ℝ} (hc : covers M c s) :
    ∃ (n : ℕ) (r : ℝ) (d : Fin n → Point), r ≤ s ∧ Minimum M n r d := by
  classical
  obtain ⟨r, hr, hrs, hmin⟩ := attained hc
  have existsCount : ∃ n, feasible n r := ⟨M, hr⟩
  let k := Nat.find existsCount
  have hk : feasible k r := Nat.find_spec existsCount
  have hkM : k ≤ M := Nat.find_min' existsCount hr
  obtain ⟨c', hc'⟩ := hk
  obtain ⟨n, hn, hnk, d, hd, hp, hu, hi⟩ := normalize_cover hc'
  exact ⟨n, r, d, hrs, hn, hnk.trans hkM, hd, hp, hu, hi,
    fun _ hm _ ht => hmin _ (feasible_pad hm ht),
    fun _ ht => hnk.trans (Nat.find_min' existsCount ht)⟩

end DiskCovering.N29.Lower.Classification
