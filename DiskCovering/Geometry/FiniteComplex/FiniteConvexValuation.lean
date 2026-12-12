module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-! Finite indicator relations for compact convex sets.  The one-dimensional
proof uses a common right-hand probe for the finitely many interval endpoints;
the planar result follows by applying it to vertical fibers and projections. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation

open scoped BigOperators
noncomputable section

/-- A positive displacement smaller than every positive difference between
two members of a finite set. -/
theorem exists_uniform_right_probe (S : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, ∀ t ∈ S, s < t → s + δ < t := by
  classical
  let D : Finset ℝ := ((S.product S).filter (fun p => p.1 < p.2)).image
    (fun p => p.2 - p.1)
  have hpos : ∀ x ∈ D, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨s, t⟩, hp, rfl⟩
    have hst := (Finset.mem_filter.mp hp).2
    exact sub_pos.mpr hst
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 2, by have := hpos _ (D.min'_mem hD); linarith, ?_⟩
    intro s hs t ht hst
    have hmem : t - s ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hst⟩, rfl⟩
    have hmin := Finset.min'_le D (t - s) hmem
    have hminpos := hpos _ (D.min'_mem hD)
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs t ht hst
    have hmem : t - s ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hst⟩, rfl⟩
    exact (hD ⟨t - s, hmem⟩).elim

def indicatorZ {α : Type*} (s : Set α) (x : α) : ℤ := by
  classical
  exact if x ∈ s then 1 else 0

def nonemptyIndicator {α : Type*} (s : Set α) : ℤ := by
  classical
  exact if s.Nonempty then 1 else 0

def endpointEuler (S : Finset ℝ) (δ : ℝ) (f : ℝ → ℤ) : ℤ :=
  ∑ s ∈ S, (f s - f (s + δ))

/-- Each closed interval contributes exactly one, including a singleton. -/
theorem endpointEuler_Icc (S : Finset ℝ) (δ a b : ℝ)
    (hab : a ≤ b) (ha : a ∈ S) (hb : b ∈ S) (hδ : 0 < δ)
    (hprobe : ∀ s ∈ S, ∀ t ∈ S, s < t → s + δ < t) :
    endpointEuler S δ (indicatorZ (Set.Icc a b)) = 1 := by
  classical
  have hterm : ∀ s ∈ S,
      indicatorZ (Set.Icc a b) s - indicatorZ (Set.Icc a b) (s + δ) =
        if s = b then 1 else 0 := by
    intro s hs
    by_cases hsb : s = b
    · subst s
      have hout : b + δ ∉ Set.Icc a b := by
        simp only [Set.mem_Icc, not_and]
        intro _
        linarith
      simp [indicatorZ, hab, hout]
    · by_cases hsa : s < a
      · have hright := hprobe s hs a ha hsa
        have hout1 : s ∉ Set.Icc a b := by simp only [Set.mem_Icc, not_and]; intro h; linarith
        have hout2 : s + δ ∉ Set.Icc a b := by simp only [Set.mem_Icc, not_and]; intro h; linarith
        simp [indicatorZ, hout1, hout2, hsb]
      · have hsa' : a ≤ s := le_of_not_gt hsa
        by_cases hslt : s < b
        · have hright := hprobe s hs b hb hslt
          have hin1 : s ∈ Set.Icc a b := ⟨hsa', hslt.le⟩
          have hin2 : s + δ ∈ Set.Icc a b := ⟨by linarith, hright.le⟩
          simp [indicatorZ, hin1, hin2, hsb]
        · have hbs : b < s := lt_of_le_of_ne (le_of_not_gt hslt) (Ne.symm hsb)
          have hout1 : s ∉ Set.Icc a b := by simp only [Set.mem_Icc, not_and]; intro _; linarith
          have hout2 : s + δ ∉ Set.Icc a b := by simp only [Set.mem_Icc, not_and]; intro _; linarith
          simp [indicatorZ, hout1, hout2, hsb]
  unfold endpointEuler
  rw [Finset.sum_congr rfl hterm]
  simp [hb]

/-- A finite pointwise relation among indicators of compact convex subsets
of the real line remains true when each indicator is replaced by the
indicator of nonemptiness. -/
theorem finite_compact_convex_indicator_relation_R {α : Type*} [Fintype α]
    (J : α → Set ℝ) (w : α → ℤ)
    (hc : ∀ a, Convex ℝ (J a)) (hk : ∀ a, IsCompact (J a))
    (hzero : ∀ y, (∑ a, w a * indicatorZ (J a) y) = 0) :
    (∑ a, w a * nonemptyIndicator (J a)) = 0 := by
  classical
  let S : Finset ℝ := (Finset.univ.image fun a => sInf (J a)) ∪
    (Finset.univ.image fun a => sSup (J a))
  obtain ⟨δ, hδ, hprobe⟩ := exists_uniform_right_probe S
  have hval : ∀ a, endpointEuler S δ (indicatorZ (J a)) =
      nonemptyIndicator (J a) := by
    intro a
    by_cases hne : (J a).Nonempty
    · have heq : J a = Set.Icc (sInf (J a)) (sSup (J a)) :=
        eq_Icc_of_connected_compact ((hc a).isConnected hne) (hk a)
      have hle : sInf (J a) ≤ sSup (J a) := by
        obtain ⟨x, hx⟩ := hne
        rw [heq] at hx
        exact le_trans hx.1 hx.2
      have ha : sInf (J a) ∈ S := by
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      have hb : sSup (J a) ∈ S := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      simp only [nonemptyIndicator, hne, ite_true]
      rw [heq]
      exact endpointEuler_Icc S δ _ _ hle ha hb hδ hprobe
    · have hempty : J a = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      simp [hempty, endpointEuler, indicatorZ, nonemptyIndicator]
  have hlinear : (∑ a, w a * endpointEuler S δ (indicatorZ (J a))) = 0 := by
    calc
      (∑ a, w a * endpointEuler S δ (indicatorZ (J a))) =
          ∑ s ∈ S, ((∑ a, w a * indicatorZ (J a) s) -
            (∑ a, w a * indicatorZ (J a) (s + δ))) := by
              simp only [endpointEuler, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
              exact Finset.sum_comm
      _ = 0 := by simp [hzero]
  simpa only [hval] using hlinear

def verticalFiber (K : Set Point) (x : ℝ) : Set ℝ :=
  Prod.snd '' (K ∩ {p | p.1 = x})

theorem mem_verticalFiber {K : Set Point} {x y : ℝ} :
    y ∈ verticalFiber K x ↔ (x, y) ∈ K := by
  constructor
  · rintro ⟨p, ⟨hp, hpx⟩, hpy⟩
    have hp' : p = (x, y) := Prod.ext hpx hpy
    simpa [hp'] using hp
  · intro h
    exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩

theorem compact_verticalFiber {K : Set Point} (hk : IsCompact K) (x : ℝ) :
    IsCompact (verticalFiber K x) := by
  have hclosed : IsClosed {p : Point | p.1 = x} :=
    isClosed_eq continuous_fst continuous_const
  exact (hk.inter_right hclosed).image continuous_snd

theorem convex_verticalFiber {K : Set Point} (hc : Convex ℝ K) (x : ℝ) :
    Convex ℝ (verticalFiber K x) := by
  have hline : Convex ℝ {p : Point | p.1 = x} := by
    intro p hp q hq a b _ _ hab
    change (a • p + b • q).1 = x
    change p.1 = x at hp
    change q.1 = x at hq
    change a * p.1 + b * q.1 = x
    rw [hp, hq]
    calc
      a * x + b * x = (a + b) * x := by ring
      _ = x := by rw [hab]; ring
  simpa [verticalFiber] using (hc.inter hline).linear_image (LinearMap.snd ℝ ℝ ℝ)

theorem verticalFiber_nonempty_iff {K : Set Point} {x : ℝ} :
    (verticalFiber K x).Nonempty ↔ x ∈ Prod.fst '' K := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), mem_verticalFiber.mp hy, rfl⟩
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p.2, mem_verticalFiber.mpr ?_⟩
    have heq : (x, p.2) = p := Prod.ext hpx.symm rfl
    simpa [heq] using hp

/-- The planar valuation is obtained by slicing twice, with no topological
or non-degeneracy assumption on intersections of the sets. -/
theorem finite_compact_convex_indicator_relation_plane {α : Type*} [Fintype α]
    (K : α → Set Point) (w : α → ℤ)
    (hc : ∀ a, Convex ℝ (K a)) (hk : ∀ a, IsCompact (K a))
    (hzero : ∀ p, (∑ a, w a * indicatorZ (K a) p) = 0) :
    (∑ a, w a * nonemptyIndicator (K a)) = 0 := by
  classical
  let P : α → Set ℝ := fun a => Prod.fst '' K a
  have hprojzero : ∀ x, (∑ a, w a * indicatorZ (P a) x) = 0 := by
    intro x
    have hslice : ∀ y, (∑ a, w a * indicatorZ (verticalFiber (K a) x) y) = 0 := by
      intro y
      simpa only [indicatorZ, mem_verticalFiber] using hzero (x, y)
    have h := finite_compact_convex_indicator_relation_R
      (fun a => verticalFiber (K a) x) w
      (fun a => convex_verticalFiber (hc a) x)
      (fun a => compact_verticalFiber (hk a) x) hslice
    simpa only [nonemptyIndicator, indicatorZ, verticalFiber_nonempty_iff, P] using h
  have hprojconvex : ∀ a, Convex ℝ (P a) := by
    intro a
    simpa [P] using (hc a).linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hprojcompact : ∀ a, IsCompact (P a) := by
    intro a
    exact (hk a).image continuous_fst
  have h := finite_compact_convex_indicator_relation_R P w hprojconvex hprojcompact hprojzero
  simpa [nonemptyIndicator, P] using h

end
end DiskCovering.Geometry.FiniteComplex.FiniteConvexValuation
