module

public import DiskCovering.N16.Lower.Classification.TwoCoreQSupported
public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapWidth
public import DiskCovering.N16.Lower.Classification.TwoCoreShortEars
public import DiskCovering.N16.Lower.Classification.TwoCoreCapGuardBudget
public import DiskCovering.N16.Lower.Classification.TwoCoreEarBudget

@[expose] public section

/-! Actual three-owner ears: same real guard indices, boundary arcs, BB face
row and Q prices. No bound on the number of other ears is used. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

abbrev twoCoreEarCap (ρ : ℝ) (s : TwoCoreInput ρ) (start : Fin s.B) :=
  twoCoreOwnerBlockSet ρ s start 3

theorem TwoCoreSupportedCycle.guard_not_ear_middle {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) (edge : Fin n) :
    c.guardIndex edge ≠ (finRotate s.B)^[1] start := by
  intro heq
  let v := twoCoreInnerSite ρ s n hn edge
  have hv : s.B ≤ v.val := (s.inner_order (Fin.cast hn edge)).property
  have hadj := c.guard_adjacent_inner edge
  rw [heq] at hadj
  change (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 1) v at hadj
  exact twoCoreShort_mid_no_inner_neighbor2 ρ s start chord v hv hadj

theorem TwoCoreSupportedCycle.guard_in_ear_endpoint {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) (edge : Fin n)
    (hin : c.guardIndex edge ∈ twoCoreEarCap ρ s start) :
    c.guardIndex edge = start ∨ c.guardIndex edge = (finRotate s.B)^[2] start := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hin
  fin_cases j
  · left
    simpa [twoCoreOwnerBlock] using hj.symm
  · exact False.elim ((c.guard_not_ear_middle start chord edge)
      (by simpa [twoCoreOwnerBlock] using hj.symm))
  · right
    simpa [twoCoreOwnerBlock] using hj.symm

theorem TwoCoreSupportedCycle.ear_guard_card_le_two {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card ≤ 2 := by
  classical
  let inside := (Finset.univ : Finset (Fin n)).filter
    (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)
  let right := (finRotate s.B)^[2] start
  have hsub : inside.image c.guardIndex ⊆ ({start,right} : Finset (Fin s.B)) := by
    intro j hj
    obtain ⟨edge,hedge,rfl⟩ := Finset.mem_image.mp hj
    have hin := (Finset.mem_filter.mp hedge).2
    rcases c.guard_in_ear_endpoint start chord edge hin with he | he
    · simp [he]
    · simp [right,he]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ c.guardIndex_injective] at hcard
  have hpair : ({start,right} : Finset (Fin s.B)).card ≤ 2 := by
    calc
      _ ≤ ({right} : Finset (Fin s.B)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact le_trans hcard hpair

/-- Q and arc budgets for an arbitrary genuine ear. The remaining W/L net
block, when both endpoints are guards, is built from the adjacent real BII
and BBI rows by the topology consumer. -/
theorem TwoCoreSupportedCycle.ear_Q_and_arc_budget {ρ : ℝ} {s : TwoCoreInput ρ}
    {n : ℕ} {hn : n = s.I} (c : TwoCoreSupportedCycle ρ s n hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) (q : ℕ) (hcount : s.B = 3+n+q) :
    let cap := twoCoreEarCap ρ s start
    let width := ∑ j ∈ cap, twoCoreArc ρ s j
    let inside := (Finset.univ : Finset (Fin n)).filter (fun edge => c.guardIndex edge ∈ cap)
    inside.card ≤ 2 ∧ width ≤ 21143/100000 ∧
      (∀ edge ∈ inside,
        |signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))| <
          2*Real.pi*(865/1000-3*width)) ∧
      1-width-((q+inside.card : ℕ) : ℝ)*(9974/100000) ≤
        ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) := by
  classical
  let cap := twoCoreEarCap ρ s start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin n)).filter (fun edge => c.guardIndex edge ∈ cap)
  let right := (finRotate s.B)^[2] start
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have hcap : cap.card = 3 := twoCoreOwnerBlock_card ρ s start 3 (by omega)
  obtain ⟨h,hleft,hright⟩ := twoCore_short_chord_has_row ρ s start 2 chord
  have hbounds := twoCoreOwnerBlock_short_bounds ρ s start 2 (Or.inl rfl) h hleft hright
  change 0 ≤ width ∧ width ≤ 1 ∧ width < 1-21143/100000 ∧ width ≤ 21143/100000 ∧
    Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
      s.boundary.angle ⟨start.val,by omega⟩) = Real.cos (2*Real.pi*width) at hbounds
  obtain ⟨h0,h1,hbranch,hwidth,hangle⟩ := hbounds
  have hcount' : s.B = cap.card+n+q := by omega
  have harcs := twoCore_cap_outside_guard_lower ρ s cap c.guardIndex c.guardIndex_injective q hcount'
  refine ⟨c.ear_guard_card_le_two start chord,hwidth,?_,harcs⟩
  intro edge he
  have howner : c.guardIndex edge ∈ cap := (Finset.mem_filter.mp he).2
  have hends : c.guardIndex edge = start ∨ c.guardIndex edge = right :=
    c.guard_in_ear_endpoint start chord edge howner
  exact c.actual_Q_price_from_endpoint edge start right h hleft hright hends
    width h0 h1 hbranch hangle

/-- A genuine ear on a four-core input has at least one supporting guard. -/
theorem TwoCoreSupportedCycle.four_ear_has_guard {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (hB : s.B = 12) (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) :
    0 < ((Finset.univ : Finset (Fin 4)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card := by
  classical
  let cap := twoCoreEarCap ρ s start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun edge => c.guardIndex edge ∈ cap)
  have hdata := c.ear_Q_and_arc_budget start chord 5 (by omega)
  change inside.card ≤ 2 ∧ width ≤ 21143/100000 ∧
    (∀ edge ∈ inside, |signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))| <
      2*Real.pi*(865/1000-3*width)) ∧
    1-width-((5+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) at hdata
  obtain ⟨_,hwidth,_,harcs⟩ := hdata
  by_contra hbad
  change ¬ 0 < inside.card at hbad
  have hempty : inside = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [hempty] at harcs
  have harcs' : 1-width-5*(9974/100000 : ℝ) ≤
      ∑ edge : Fin 4, twoCoreArc ρ s (c.guardIndex edge) := by linarith
  apply four_core_no_guard_ear_price_contradiction
    (fun edge => signedIncrement (c.cycle.point edge) (c.cycle.point (next edge)))
    (fun edge => twoCoreArc ρ s (c.guardIndex edge)) width hwidth harcs' c.four_winding_lower
  intro edge
  convert c.actual_F_six_fifths edge using 1
  norm_num

/-- On a five-core input, zero or one guard in an actual ear is impossible;
the remaining two-guard case uses the separate net W geometry. -/
theorem TwoCoreSupportedCycle.five_ear_has_two_guards {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn)
    (hB : s.B = 11) (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 2)) :
    ((Finset.univ : Finset (Fin 5)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreEarCap ρ s start)).card = 2 := by
  classical
  let cap := twoCoreEarCap ρ s start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin 5)).filter (fun edge => c.guardIndex edge ∈ cap)
  let increment := fun edge : Fin 5 => signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))
  have hdata := c.ear_Q_and_arc_budget start chord 3 (by omega)
  change inside.card ≤ 2 ∧ width ≤ 21143/100000 ∧
    (∀ edge ∈ inside, |increment edge| < 2*Real.pi*(865/1000-3*width)) ∧
    1-width-((3+inside.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) at hdata
  obtain ⟨hcard,hwidth,hQ,harcs⟩ := hdata
  by_contra hbad
  change ¬ inside.card = 2 at hbad
  have hk : inside.card = 0 ∨ inside.card = 1 := by omega
  have hblock : |∑ i ∈ inside, increment i| ≤
      2*Real.pi*fiveCoreEarBlockPrice inside.card width := by
    rcases hk with hk | hk
    · have hempty : inside = ∅ := Finset.card_eq_zero.mp hk
      simp [hempty,fiveCoreEarBlockPrice]
    · obtain ⟨i,heq⟩ := Finset.card_eq_one.mp hk
      have hi : i ∈ inside := by rw [heq]; simp
      have hp := hQ i hi
      rw [heq]
      simpa [fiveCoreEarBlockPrice] using le_of_lt hp
  have hguard : 1-width-(3+inside.card)*(9974/100000 : ℝ) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) := by
    push_cast at harcs
    exact harcs
  apply five_core_ear_price_contradiction increment
    (fun edge => twoCoreArc ρ s (c.guardIndex edge)) inside width hcard hwidth hguard
    c.five_winding_lower hblock
  intro edge _
  exact c.actual_F_price edge

end
end DiskCovering.N16.Lower.Classification
