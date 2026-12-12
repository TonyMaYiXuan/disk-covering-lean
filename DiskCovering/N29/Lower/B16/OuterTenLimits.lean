module

public import DiskCovering.N29.Lower.B16.OuterTenCatalog
meta import DiskCovering.N29.Lower.B16.OuterTenCatalog

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unpaid (i:Fin 1652) : tariff input i.val= -1 → ∀ j:Fin 10,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.atWord codes i j≤3:=by
  exact (by native_decide:∀ i:Fin 1652,tariff input i.val= -1 → ∀ j:Fin 10,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.atWord codes i j≤3) i

theorem physical_run_cap {k:ℕ} [NeZero k] {g:Fin k→ℕ} (h:k=10) (P:Active g h) : ∀ j,g j≤3:=by
  subst k
  change DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.Retained input codes g 1652 at P
  obtain ⟨s,tar,hit⟩:=P
  intro j;rw [hit j];exact unpaid s.1 tar _
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten
