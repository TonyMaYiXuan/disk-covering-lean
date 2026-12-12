module

public import DiskCovering.N29.Lower.B15.K11.CensusBudget
meta import DiskCovering.N29.Lower.B15.K11.CensusBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

def quickLeaf (s : Thunk Complex) (faces skeleton visible filled : Nat) (forcing : List FaceMask) : Bool :=
  decide (faces ≠ 15 ∨ skeleton ≠ 28) ||
    (!((denseDebts visible filled).isEmpty && forcing.isEmpty) ||
      (let shape := s.get
       checkHint shape || (!decide (required shape) || locatedRaw shape)))

private theorem debts_empty (s : Complex) (good : required s) :
    denseDebts (seen s) (spent s) = [] := by
  simp only [denseDebts_eq, debts_eq_filter, List.filter_eq_nil_iff, isDebt, decide_eq_true_eq]
  rintro i _ ⟨scope,lt⟩
  have inSkeleton : edgeAt i ∈ DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s :=
    scope.elim (fun member => good.2.2.2.1 member) id
  have exactQuota := good.2.2.2.2.1 _ inSkeleton
  omega

private theorem forced_empty (s : Complex) (good : required s) : forced s = [] := by
  cases h : forced s with
  | nil => rfl
  | cons f more =>
    have present : f ∈ forced s := by simp [h]
    have outside := Finset.mem_sdiff.mp (force_true good (fun _ h => h) present)
    exact (outside.2 outside.1).elim

theorem quickLeaf_eq (s : Complex) :
    quickLeaf ⟨fun _ => s⟩ s.card (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card (seen s) (spent s)
      (forceEntries (incidenceDepth edgesFor (seen s)) (selected s)) =
    (!decide (required s) || located s) := by
  by_cases good : required s
  · have dimensions : ¬(s.card ≠ 15 ∨ (DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Catalog.skeleton s).card ≠ 28) := by
      simp [good.1,good.2.2.1]
    simp [quickLeaf,dimensions,debts_empty s good,forceEntries_eq,forcedMasks_eq,
      forced_empty s good,good,located_eq,Thunk.get]
  · simp [quickLeaf,good,Thunk.get]

@[inline] def prunePacked (degree : Vector Nat 3) (missing picked : Nat) : Nat → Bool
  | 0 => !decide (withinDegreeReach degree 0)
  | k+1 => !decide (withinDegreeReach degree (k+1) ∧ withinBudget degree missing picked (k+1))

def checkPacked (s : Thunk Complex) (faces skeleton missing visible filled : Nat) (degree : Vector Nat 3)
    (depth : IncidenceDepth) (picked blocked : Nat) : ℕ → Bool
  | 0 => quickLeaf s faces skeleton visible filled (forceEntries depth picked)
  | k+1 =>
    let forcing := forceEntries depth picked
    !decide (skeleton ≤ 28 ∧ faces+forcing.length ≤ 15) ||
      (branchDense visible filled forcing picked blocked).all (fun (f,bits) =>
        let nextDegree := addVertexCounts degree f
        let nextMissing := missing - freshRimCount visible bits
        let nextPicked := picked ||| markFace f
        prunePacked nextDegree nextMissing nextPicked k ||
          (let capacity := bits &&& (visible ||| boundaryBits)
           let fresh := addressesFin 69 (remainingBits bits visible)
           checkPacked ⟨fun _ => insert f s.get⟩ (faces+1) (skeleton + fresh.length)
             nextMissing (visible ||| bits) (filled ||| capacity) nextDegree
             (pushNewDepth depth fresh) nextPicked (addBlocked blocked capacity) k))

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
