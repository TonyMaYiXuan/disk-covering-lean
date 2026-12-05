module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Consecutive members of an ordered subset of a finite circle.  The
definition retains the wrap from the largest label to the smallest. -/
namespace DiskCovering.FiniteDirectedCycles

def cyclicBetween {b : ℕ} (a b' c : Fin b) : Prop :=
  (a<c ∧ c<b') ∨ (b'≤a ∧ (a<c ∨ c<b'))

instance {b : ℕ} (a b' c : Fin b) : Decidable (cyclicBetween a b' c) := by
  unfold cyclicBetween
  infer_instance

/-- If an oriented arc contains no member of an ordered subset in its
strict interior, its endpoints are consecutive in that subset's own
cyclic order. -/
theorem next_of_no_between {m b : ℕ} (v : Fin m ↪o Fin b)
    (i j : Fin m) (_hij : i≠j)
    (hgap : ∀ k : Fin m,¬cyclicBetween (v i) (v j) (v k)) :
    finRotate m i=j := by
  by_cases hi : i.val+1<m
  · let k : Fin m := ⟨i.val+1,hi⟩
    have hik : i<k := by change i.val< i.val+1; omega
    have hrot : finRotate m i=k := by
      apply Fin.ext
      rw [finRotate_val,Nat.mod_eq_of_lt hi]
    by_cases hkj : k=j
    · exact hrot.trans hkj
    · exfalso
      apply hgap k
      by_cases hij' : i<j
      · have hkj' : k<j := by
          have hkval : k.val≠j.val := fun h => hkj (Fin.ext h)
          change i.val<j.val at hij'
          change k.val<j.val
          dsimp [k] at hkval ⊢
          omega
        exact Or.inl ⟨v.strictMono hik,v.strictMono hkj'⟩
      · exact Or.inr ⟨v.monotone (le_of_not_gt hij'),Or.inl (v.strictMono hik)⟩
  · have hm : 0<m := Nat.zero_lt_of_lt i.isLt
    let z : Fin m := ⟨0,hm⟩
    have hlast : i.val+1=m := by have := i.isLt; omega
    have hrot : finRotate m i=z := by
      apply Fin.ext
      rw [finRotate_val,hlast,Nat.mod_self]
    by_cases hz : z=j
    · exact hrot.trans hz
    · exfalso
      apply hgap z
      have hzj : z<j := by
        have hzval : j.val≠0 := by intro he; exact hz (Fin.ext he.symm)
        change 0<j.val
        omega
      have hji : j≤ i := by change j.val≤ i.val; have := j.isLt; omega
      exact Or.inr ⟨v.monotone hji,Or.inr (v.strictMono hzj)⟩

theorem no_between_next {m b : ℕ} (v : Fin m ↪o Fin b)
    (i j : Fin m) : ¬cyclicBetween (v i) (v (finRotate m i)) (v j) := by
  intro h
  by_cases hi : i.val+1<m
  · have hnext : (finRotate m i).val=i.val+1 := by
      rw [finRotate_val,Nat.mod_eq_of_lt hi]
    have hlt : i<finRotate m i := by change i.val<_ ; omega
    have hvlt := v.strictMono hlt
    rcases h with ⟨hij,hjn⟩|⟨hni,_⟩
    · have hij' : i<j := v.lt_iff_lt.mp hij
      have hjn' : j<finRotate m i := v.lt_iff_lt.mp hjn
      change i.val<j.val at hij'
      change j.val<(finRotate m i).val at hjn'
      omega
    · exact not_le_of_gt hvlt hni
  · have hlast : i.val+1=m := by have := i.isLt; omega
    have hnext : (finRotate m i).val=0 := by rw [finRotate_val,hlast,Nat.mod_self]
    have hji : j≤ i := by change j.val≤ i.val; have := j.isLt; omega
    have hnj : finRotate m i≤j := by change _≤j.val; rw [hnext]; omega
    have hvji := v.monotone hji
    have hvnj := v.monotone hnj
    rcases h with ⟨hij,_⟩|⟨_,hij|hjn⟩
    · exact not_lt_of_ge hvji hij
    · exact not_lt_of_ge hvji hij
    · exact not_lt_of_ge hvnj hjn

end DiskCovering.FiniteDirectedCycles
