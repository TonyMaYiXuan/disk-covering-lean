module

public import DiskCovering.N16.Lower.Classification.TwoCoreSupportCapacity
public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapWidth
public import DiskCovering.N16.Lower.Classification.TwoCoreQSupported
public import DiskCovering.N16.Lower.Classification.TwoCoreShortEars

@[expose] public section

/-! A genuine three-step BB chord for twelve boundary owners violates the
F/Q turn budget on the same four supported core edges. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

noncomputable section

/-- A middle cap owner cannot support a core edge: the actual short-side
filling excludes every edge from that owner to an inner site. -/
theorem TwoCoreSupportedCycle.guard_not_short_middle {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 3))
    (edge : Fin 4) (t : ℕ) (ht : t = 1 ∨ t = 2) :
    c.guardIndex edge ≠ (finRotate s.B)^[t] start := by
  intro heq
  let v := twoCoreInnerSite ρ s 4 hn edge
  have hv : s.B ≤ v.val := (s.inner_order (Fin.cast hn edge)).property
  have hadj := c.guard_adjacent_inner edge
  rw [heq] at hadj
  change (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start t) v at hadj
  exact twoCoreShort_mid_no_inner_neighbor3 ρ s start chord t ht v hv hadj

theorem TwoCoreSupportedCycle.guard_in_short_cap_endpoint {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 3)) (edge : Fin 4)
    (hin : c.guardIndex edge ∈ twoCoreShortCap ρ s start) :
    c.guardIndex edge = start ∨ c.guardIndex edge = (finRotate s.B)^[3] start := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hin
  fin_cases j
  · left
    simpa [twoCoreShortCapOwner, twoCoreOwnerBlock] using hj.symm
  · exact False.elim ((c.guard_not_short_middle start chord edge 1 (Or.inl rfl))
      (by simpa [twoCoreShortCapOwner, twoCoreOwnerBlock] using hj.symm))
  · exact False.elim ((c.guard_not_short_middle start chord edge 2 (Or.inr rfl))
      (by simpa [twoCoreShortCapOwner, twoCoreOwnerBlock] using hj.symm))
  · right
    simpa [twoCoreShortCapOwner, twoCoreOwnerBlock] using hj.symm

theorem TwoCoreSupportedCycle.short_cap_guard_card_le_two {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 4 = s.I} (c : TwoCoreSupportedCycle ρ s 4 hn)
    (start : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 3)) :
    ((Finset.univ : Finset (Fin 4)).filter
      (fun edge => c.guardIndex edge ∈ twoCoreShortCap ρ s start)).card ≤ 2 := by
  classical
  let inside := (Finset.univ : Finset (Fin 4)).filter
    (fun edge => c.guardIndex edge ∈ twoCoreShortCap ρ s start)
  let right := (finRotate s.B)^[3] start
  have hsub : inside.image c.guardIndex ⊆ ({start,right} : Finset (Fin s.B)) := by
    intro j hj
    obtain ⟨edge,hedge,rfl⟩ := Finset.mem_image.mp hj
    have hin := (Finset.mem_filter.mp hedge).2
    rcases c.guard_in_short_cap_endpoint start chord edge hin with he | he
    · simp [he]
    · simp [right,he]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ c.guardIndex_injective] at hcard
  have hpair : ({start,right} : Finset (Fin s.B)).card ≤ 2 := by
    calc
      _ ≤ ({right} : Finset (Fin s.B)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  exact le_trans hcard hpair

/-- The 12-owner, four-core case has no actual three-step BB chord. -/
theorem twoCore_no_three_step_chord_B12 (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (start : Fin s.B) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s start 0)
      (twoCoreOwnerAfter ρ s start 3) := by
  classical
  intro chord
  have hn : 4 = s.I := by rcases s.counts with hh | hh <;> omega
  obtain ⟨c,_⟩ := twoCore_has_injective_supported_cycle ρ s 4 hn
  let cap := twoCoreShortCap ρ s start
  let right := (finRotate s.B)^[3] start
  let width := ∑ j ∈ cap, twoCoreArc ρ s j
  let inside := (Finset.univ : Finset (Fin 4)).filter (fun edge => c.guardIndex edge ∈ cap)
  obtain ⟨h,hleft,hright⟩ := twoCore_short_chord_has_row ρ s start 3 chord
  have hcap : cap.card = 4 := twoCoreShortCap_card ρ s start
  have hbounds := twoCoreOwnerBlock_short_bounds ρ s start 3 (Or.inr rfl) h hleft hright
  change 0 ≤ width ∧ width ≤ 1 ∧ width < 1-21143/100000 ∧ width ≤ 21143/100000 ∧
    Real.cos (s.boundary.angle ⟨right.val+1,by omega⟩ -
      s.boundary.angle ⟨start.val,by omega⟩) = Real.cos (2*Real.pi*width) at hbounds
  obtain ⟨h0,h1,hbranch,hwidth,hangle⟩ := hbounds
  have hlower : 1-8*(9974/100000 : ℝ) ≤ width :=
    twoCore_four_cap_arc_lower ρ s hB cap hcap
  have houtside : 1-width-(4+inside.card)*(9974/100000 : ℝ) ≤
      ∑ edge ∈ Finset.univ \ inside, twoCoreArc ρ s (c.guardIndex edge) :=
    twoCore_four_cap_outside_guard_lower ρ s hB cap hcap c.guardIndex c.guardIndex_injective
  have hcard : inside.card ≤ 2 := c.short_cap_guard_card_le_two start chord
  let increment := fun edge : Fin 4 =>
    signedIncrement (c.cycle.point edge) (c.cycle.point (next edge))
  have hprice (edge : Fin 4) : |increment edge| < 2*Real.pi*
      (if edge ∈ inside then 865/1000-3*width
        else 19/40-3*twoCoreArc ρ s (c.guardIndex edge)) := by
    by_cases hin : edge ∈ inside
    · have howner : c.guardIndex edge ∈ cap := (Finset.mem_filter.mp hin).2
      have hends : c.guardIndex edge = start ∨ c.guardIndex edge = right :=
        c.guard_in_short_cap_endpoint start chord edge howner
      have hp := c.actual_Q_price_from_endpoint edge start right h hleft hright hends
        width h0 h1 hbranch hangle
      simpa only [hin,ite_true,increment] using hp
    · simpa only [hin,ite_false,increment] using c.actual_F_price edge
  exact four_core_short_cap_price_contradiction increment
    (fun edge => twoCoreArc ρ s (c.guardIndex edge)) inside width hcard hwidth hlower
    houtside c.four_winding_lower hprice

end
end DiskCovering.N16.Lower.Classification
