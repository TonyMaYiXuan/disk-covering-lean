module

public import DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord

@[expose] public section

/-! Elementary bounds for the actual fan lengths of an ordered annular
word.  Distinct guards force positive fans, including at the closing
edge.  No cyclic cut or positivity is presumed by `OrderedWord`. -/

namespace DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord (OrderedWord)
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord (fan fanPrefix fanPrefix_step fan_sum outerIndex prefix_eq_fanPrefix_add prefix_last)

open scoped BigOperators

variable {M I : ℕ} (W : OrderedWord M I)

def guardIndex (j : Fin I) : Fin M := W.outerIndex (W.fanPrefix (j.val+1))

theorem fanPrefix_zero : W.fanPrefix 0 = 0 := by simp [fanPrefix]

theorem fanPrefix_last : W.fanPrefix I = M := by
  have h := W.prefix_eq_fanPrefix_add I le_rfl
  rw [W.prefix_last,W.length_eq] at h
  omega

theorem fan_le_outer (j : Fin I) : W.fan j ≤ M := by
  calc
    W.fan j ≤ ∑ k : Fin I, W.fan k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = M := W.fan_sum

theorem fan_pos_of_guards_injective (hguard : Function.Injective (guardIndex W))
    (j : Fin I) : 0 < W.fan j := by
  by_contra hn
  have hz : W.fan j = 0 := Nat.eq_zero_of_not_pos hn
  have hstep := W.fanPrefix_step j.val
  change W.fanPrefix (j.val+1) = W.fanPrefix j.val + W.fan j at hstep
  rw [hz,Nat.add_zero] at hstep
  by_cases hj0 : j.val = 0
  · let k : Fin I := ⟨I-1,by have := W.inner_ge_two; omega⟩
    have hj : j = ⟨0,by have := W.inner_ge_two; omega⟩ := Fin.ext hj0
    have he : (guardIndex W) k = (guardIndex W) j := by
      change W.outerIndex (W.fanPrefix (k.val+1)) = W.outerIndex (W.fanPrefix (j.val+1))
      rw [hstep,hj0,(fanPrefix_zero W),
        show k.val+1=I by dsimp [k]; have := W.inner_ge_two; omega,
        (fanPrefix_last W)]
      apply Fin.ext
      simp only [outerIndex,Fin.val_mk,Nat.mod_self,Nat.zero_add,Nat.zero_mod]
    have hv := congrArg Fin.val (hguard he)
    change I-1=j.val at hv
    have := W.inner_ge_two
    omega
  · let k : Fin I := ⟨j.val-1,by have := j.isLt; omega⟩
    have he : (guardIndex W) k = (guardIndex W) j := by
      change W.outerIndex (W.fanPrefix (k.val+1)) = W.outerIndex (W.fanPrefix (j.val+1))
      rw [show k.val+1=j.val by dsimp [k]; omega,hstep]
      simp only [Nat.add_zero]
    have hv := congrArg Fin.val (hguard he)
    change j.val-1=j.val at hv
    omega

end DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.OrderedWord
