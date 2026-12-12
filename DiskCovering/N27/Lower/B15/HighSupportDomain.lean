module

public import DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
meta import DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
public import DiskCovering.N27.Lower.B15.K10.SupportHistograms
meta import DiskCovering.N27.Lower.B15.K10.SupportHistograms
public import DiskCovering.N27.Lower.Residual.AttachmentSupportOrder
meta import DiskCovering.N27.Lower.Residual.AttachmentSupportOrder

@[expose] public section


/-! The fifteen-owner high-shell word domain uses the same thirteen
certified scalar support prices as the actual geometric census.  No
histogram or direction is supplied by the finite table. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OrderedSupportWords DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles

def valid {k : ℕ} (w : Fin k → ℕ) : Bool :=
  decide (∀ j,w j+w (finRotate k j)≤5) &&
    scalarAdmissible 15 (used (support (by decide : 0<15) w)).card
      (repeated (support (by decide : 0<15) w)).card

/-- Exact prices depend only on the two bounded owner counts. -/
def scalarTable : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Bool 16 16 :=
  DiskCovering.Exact.Certificate.FiniteTable.materialize fun k m => scalarAdmissible 15 k.val m.val

def scalarCached (k m : ℕ) : Bool :=
  if hk : k < 16 then
    if hm : m < 16 then scalarTable.get ⟨k,hk⟩ ⟨m,hm⟩ else scalarAdmissible 15 k m
  else scalarAdmissible 15 k m

theorem scalarCached_eq (k m : ℕ) : scalarCached k m = scalarAdmissible 15 k m := by
  unfold scalarCached
  split
  · split
    · simp only [scalarTable, DiskCovering.Exact.Certificate.FiniteTable.materialize_get]
    · rfl
  · rfl

def validFast {k : ℕ} (w : Fin k → ℕ) : Bool :=
  let positions := DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.supportWalk (by decide : 0<15) w
  let histogram := Residual.TenSupportCheck.counts (fun j : Fin k => positions.get j.castSucc)
  (List.finRange k).all (fun j => decide (w j+w (finRotate k j)≤5)) &&
    scalarCached histogram.1 histogram.2

@[csimp] theorem valid_eq_fast : @valid = @validFast := by
  funext k w
  have bound : ((List.finRange k).all (fun j => decide (w j+w (finRotate k j)≤5))) =
      decide (∀ j,w j+w (finRotate k j)≤5) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  simp only [valid, validFast, scalarCached_eq, DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.supportWalk_get,
    Residual.TenSupportCheck.counts_eq, bound]

def usedCheck : Bool := decide (∀ K M : Fin 16,
  M.val≤K.val → K.val+M.val≤11 →
  scalarAdmissible 15 K.val M.val=true → 6≤K.val)

theorem used_checked : usedCheck=true := by native_decide

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)
variable {k : ℕ} (hB : C.owners.card=15) (hk : C.interfaceShell.card=k)

theorem actual_scalar :
    scalarAdmissible 15 (used (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)).card
      (repeated (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)).card=true := by
  have h := (K10.Classification.ActualCompetitor.boundary_scalar_admissible C) C.actualBoundary
  simpa only [DiskCovering.N27.Lower.Classification.BoundaryLabels.support,reindex_used_card,reindex_repeated_card,hB] using h

theorem actual_used (hk11 : k≤11) :
    6≤(used (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk)).card := by
  let u := DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk
  have hsum := used_add_repeated_le u
  have hle := repeated_le_used u
  have hK : (used u).card≤15 := Finset.card_le_card (Finset.subset_univ _)
  exact (of_decide_eq_true used_checked)
    ⟨(used u).card,by omega⟩ ⟨(repeated u).card,by omega⟩
    hle (by dsimp only; omega) (actual_scalar C hB hk)

theorem actual_order (hk11 : k≤11) (ha : C.outsideBlock.card≤1) :
    Residual.MixedSupportOrder.CyclicOrdered (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  have hu := actual_used C hB hk hk11
  by_cases hzero : C.outsideBlock.card=0
  · exact Residual.MixedSupportOrder.raw_cyclic_ordered C hB hk hzero
      (by decide : 15≤17) hu
  · have hone : C.outsideBlock.card=1 := by omega
    exact Residual.AttachmentSupportOrder.raw_cyclic_ordered C hB hk hone
      (by decide : 15≤17) hu

end
end DiskCovering.N27.Lower.B15.Classification.B15HighSupportDomain
