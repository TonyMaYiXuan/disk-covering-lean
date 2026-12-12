module

public import DiskCovering.N29.Lower.B15.K11.ResponseGate

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
open Bridge.Classification.FifteenBridgeTrace.RunBook
open scoped BigOperators Classical

/-- A page is read through the same CompactStream + Wallet reader as the checked block. -/
theorem row_checked (b : Page) {rs : List Row} (read : readPage (payload b) b = some rs)
    {row : Row} (mem : row ∈ rs) : check row = true := by
  have ok := certified b
  rw [blockPage, read] at ok
  exact List.all_eq_true.mp ok row mem

noncomputable section

/-- The first fifteen sites of each original diagram are its physical boundary
anchors. Center and witness slots are arbitrary once these anchors are fixed. -/
def Required (idx : Nat) (q : Hand → Point) (r : ℝ) : Prop :=
  ∀ (b : Page) {rs : List Row}, readPage (payload b) b = some rs →
    ∀ row ∈ rs, row.ring = idx → ∀ z : Node → Point, (∀ i, z (anchor i) = q i) → r ^ 2 < DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z row.paid

theorem on_original (idx : Nat) {q : Hand → Point} {a : Hand → ℝ} (ord : Ordered q a)
    {r : ℝ} (hr : 0 ≤ r) (cap : r ≤ (Root.cap : ℝ)) : Required idx q r := by
  intro b rs read row mem _ z tied
  have h : z ∘ anchor = q := funext tied
  apply lt_of_not_ge
  apply excludes (row_checked b read mem) hr cap z a
  rw [h]
  exact ord

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
