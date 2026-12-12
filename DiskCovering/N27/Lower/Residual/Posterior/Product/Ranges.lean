module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges

def Valid {n : Nat} (f : Fin n → Bool) (first stop : Nat) : Prop :=
  ∀ i : Fin n, first ≤ i.val → i.val < stop → f i = true

theorem ofCheck {n : Nat} {f : Fin n → Bool} (first width : Nat)
    (h : Exact.Certificate.FiniteRangeCheck.check f first width = true) : Valid f first (first+width) :=
  (Exact.Certificate.FiniteRangeCheck.check_eq_true f first width).mp h

theorem append {n a b c : Nat} {f : Fin n → Bool}
    (left : Valid f a b) (right : Valid f b c) : Valid f a c := by
  intro i lo hi
  by_cases h : i.val < b
  · exact left i lo h
  · exact right i (Nat.le_of_not_gt h) hi

end DiskCovering.N27.Lower.Residual.Posterior.Product.Ranges
