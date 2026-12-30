module

public import DiskCovering.N30.Lower.Certificates.RingCover.Part00Online
public meta import DiskCovering.N30.Lower.Certificates.RingCover.Part00Online
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public import DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier
public meta import DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier
public import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
public import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch
meta import DiskCovering.N30.Lower.Residual.Oracles.FastInstances
meta import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
meta import DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch

/-!
Closes Fields #2 (`refuteFrontendSubBox`, `0` premises) and #3
(`refuteOneDeepRing`, reduced solely to `hK4Side` matching
`FlowDuality.DispatchTable.hK4Side_of_k4`) of
`CoveragePartition.KernelDispatch actualActivePartitionCerts`:

1. **`refuteFrontendSubBox` (`0` premises)**:
   By `decide +kernel`, the sole `.frontend`-tagged sub-box in
   `actualActivePartitionCerts` belongs to `md[87] = (17, 2, 2, 0, 0, 0.zero, 5)`.
   For any competitor `D` in that box:
   - `Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover` yields `CleanSingleEarLayout D`,
   - `Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover` yields `pureShellSites D = ∅`,
   - `Frontend.OverflowBounds.d2_deepSites_adjacent_of_cover` yields adjacency of the two deep sites,
   - `Frontend.Realization.b17_d2_e2_c10_c20_excluded_on_cover` closes `D` via `deep_star_deg_cap`.

2. **`refuteOneDeepRing_of_k4Side` (`hK4Side` only)**:
   - `d1Online40_checked`: verifies `RingCover.Part00Online.d1_n30_online_rows` via `native_decide`,
   - `hC2Le1_of_d1Clean`: instantiates `Frontend.RemainingCases.doublePocketCount_le_one_of_m30`,
   - `Oracles.FastInstances.voronoiK2OnlineUbSound`: supplies `VoronoiK2OnlineUbSound` unconditionally,
   - dispatches through `CyclicDP.Dispatch.refuteOneDeepRing`, dropping the unused `RegimeD1Clean D`
     hypothesis from `hK4Side` so `FlowDuality.DispatchTable.hK4Side_of_k4` plugs in verbatim.

-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch

open DiskCovering.N30.Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Certificates
open DiskCovering.N30.Lower.Residual.Interface (ResidualTarget)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (DeepSites siteDegree singleEarCount quadCapCount attachedLeafCount
   pureShellSites singlePocketCount doublePocketCount RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (CleanSingleEarLayout b17_d2_e2_c10_c20_excluded_on_cover)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (ooo_whitelist_all_B_of_cover pureShell_pocket_conservation_of_cover
   d2_deepSites_adjacent_of_cover)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
  (doublePocketCount_le_one_of_m30)

@[expose] public section

/-! ### Section 1: Field #2 — `refuteFrontendSubBox` (`0` premises) -/

/-- Every `.frontend`-tagged sub-box in `actualActivePartitionCerts` sits inside
`md[87]`, with exact point coordinates `m = 30, B = 17, d = 2, e1 = 2, e2 = 0, a = 0, c1 = 0, c2 = 0`. -/
def checkAllFrontendSubBoxesAreMd87 : Bool :=
  actualActivePartitionCerts.all fun cert =>
    cert.subBoxes.all fun sb =>
      sb.2 != .frontend ||
      (decide (sb.1.m = ⟨30, 30⟩) &&
       decide (sb.1.B = ⟨17, 17⟩) &&
       decide (sb.1.d = ⟨2, 2⟩) &&
       decide (sb.1.e1 = ⟨2, 2⟩) &&
       decide (sb.1.e2 = ⟨0, 0⟩) &&
       decide (sb.1.a = ⟨0, 0⟩) &&
       decide (sb.1.c1 = ⟨0, 0⟩) &&
       decide (sb.1.c2 = ⟨0, 0⟩))

theorem checkAllFrontendSubBoxesAreMd87_ok : checkAllFrontendSubBoxesAreMd87 = true := by
  decide +kernel

/-- Exact `CoveragePartition.KernelDispatch.refuteFrontendSubBox` handler (`0` extra hypotheses). -/
theorem refuteFrontendSubBox :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ spec ∈ multiDeepCellSpecs, ∀ box : DomainBox, extractDomainPoint D ∈ box →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = .multiDeep spec ∧ (box, .frontend) ∈ cert.subBoxes) → False := by
  intro D hT _ _ box hIn ⟨cert, hcert, _, hsb⟩
  have h1 := List.all_eq_true.mp checkAllFrontendSubBoxesAreMd87_ok cert hcert
  have h2 := List.all_eq_true.mp h1 (box, .frontend) hsb
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨hmEq, hBEq⟩, hdEq⟩, he1Eq⟩, he2Eq⟩, _⟩, hc1Eq⟩, hc2Eq⟩
  rw [DomainBox.mem_iff] at hIn
  rcases hIn with ⟨hm, hB, _, hd, he1, he2, _, hc1, hc2, _, _, _, _⟩
  rw [hmEq] at hm
  rw [hBEq] at hB
  rw [hdEq] at hd
  rw [he1Eq] at he1
  rw [he2Eq] at he2
  rw [hc1Eq] at hc1
  rw [hc2Eq] at hc2
  have hPoint : ∀ {n a : Nat}, IntInterval.mem ⟨(a : Int), (a : Int)⟩ (n : Int) = true → n = a := by
    intro n a h
    simp only [IntInterval.mem, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  have hm30 : D.m = 30 := hPoint hm
  have hB17 : D.B = 17 := hPoint hB
  have hd2 : DiskCovering.N30.Lower.Geometry.GraphTopology.deepCount D = 2 := hPoint hd
  have he1_2 : singleEarCount D = 2 := hPoint he1
  have he2_0 : quadCapCount D = 0 := hPoint he2
  have hc1_0 : singlePocketCount D = 0 := hPoint hc1
  have hc2_0 : doublePocketCount D = 0 := hPoint hc2
  have hClean : CleanSingleEarLayout D := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, _, _⟩ | ⟨h18, _, _⟩
    · exact hCl
    · omega
  have hpure : pureShellSites D = ∅ := by
    have hcons := pureShell_pocket_conservation_of_cover D hT hm30
    rw [hc1_0, hc2_0] at hcons
    exact Finset.card_eq_zero.mp (by omega)
  exact b17_d2_e2_c10_c20_excluded_on_cover D hT hm30 hB17 hd2 hClean he1_2 hpure
    (fun z₁ z₂ hz1 hz2 hne => Or.inl (d2_deepSites_adjacent_of_cover D hT hm30 hd2 hz1 hz2 hne))

/-! ### Section 2: Field #3 — `refuteOneDeepRing` (up to `hK4Side` only) -/

/-- Audited `native_decide` verification of the `40`-row online `d = 1` ring payload. -/
theorem d1Online40_checked :
    DiskCovering.N30.Lower.Residual.OneDeep.OnlineVerifier.checkD1Online40RowsPayload RingCover.Part00Online.d1_n30_online_rows = true := by
  native_decide

/-- Unconditional `doublePocketCount D ≤ 1` for every clean `d = 1` cover on `m = 30`. -/
theorem hC2Le1_of_d1Clean :
    ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D → RegimeD1Clean D → doublePocketCount D ≤ 1 :=
  fun D hT hR => doublePocketCount_le_one_of_m30 D hT hR.1

/-- Exact `CoveragePartition.KernelDispatch.refuteOneDeepRing` handler taking only
`hK4Side` (matching `FlowDuality.DispatchTable.hK4Side_of_k4` verbatim). -/
theorem refuteOneDeepRing_of_k4Side
    (hK4Side : ∀ (D : RadialStrictVoronoiCover 30 radius),
      ResidualTarget D →
      ((D.B = 17 ∧ ∀ v₀ ∈ DeepSites D, siteDegree D v₀ = 9) ∨
       (D.B = 19 ∧ ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)) → False) :
    ∀ (D : RadialStrictVoronoiCover 30 radius), ResidualTarget D →
      ∀ c ∈ activeSummaryCells, CellApplies D c.id →
      (∃ cert ∈ actualActivePartitionCerts,
        cert.cellId = c.id ∧ cert.primaryKernel = .oneDeepRing) → False :=
  DiskCovering.N30.Lower.Residual.CyclicDP.Dispatch.refuteOneDeepRing
    DiskCovering.N30.Lower.Residual.Oracles.FastInstances.voronoiK2OnlineUbSound
    (fun D hT _ hSide => hK4Side D hT hSide)
    hC2Le1_of_d1Clean
    RingCover.Part00Online.d1_n30_online_rows
    d1Online40_checked

end

end DiskCovering.N30.Lower.Residual.OneDeep.RingDispatch
