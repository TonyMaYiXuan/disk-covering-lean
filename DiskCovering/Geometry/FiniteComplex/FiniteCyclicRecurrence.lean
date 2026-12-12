module

public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! A cyclic enumeration is determined by its first point and successor.
The codomain can be any type; no geometric orientation or injectivity is
assumed by this elementary uniqueness lemma. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

theorem unique {V : Type*} {n : ℕ} (hn : 0 < n) (f : V → V)
    (a b : Fin n → V)
    (ha : ∀ i,a (finRotate n i) = f (a i))
    (hb : ∀ i,b (finRotate n i) = f (b i))
    (hzero : a ⟨0,hn⟩ = b ⟨0,hn⟩) : a = b := by
  have hnat : ∀ k : ℕ, ∀ hk : k < n,a ⟨k,hk⟩ = b ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact hzero
    | succ k ih =>
        intro hk
        have hk' : k < n := by omega
        have he : finRotate n (⟨k,hk'⟩ : Fin n) = ⟨k+1,hk⟩ := by
          apply Fin.ext
          rw [finRotate_val,Nat.mod_eq_of_lt hk]
        rw [← he,ha,hb,ih hk']
  funext i
  exact hnat i.val i.isLt

theorem finCongr_rotate {n m : ℕ} (h : n = m) (i : Fin n) :
    finCongr h (finRotate n i) = finRotate m (finCongr h i) := by
  subst m
  rfl

end DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence
