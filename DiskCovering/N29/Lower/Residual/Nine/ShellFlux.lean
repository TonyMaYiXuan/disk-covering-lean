module

public import DiskCovering.N29.Lower.Residual.Twelve.Chord
public import DiskCovering.N29.Lower.Residual.Twelve.AreaStokes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular (S closeStep)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows (flow)
open Geometry.Basic (cross)
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def flux9 (p : S→Point) := ∑ i,flow (p i) (p (i+1))

theorem flux_relabel (h : S≃S) (step : ∀ i,closeStep (h i) (h (i+1))) (p : S→Point) :
    |flux9 (p∘h)|=|flux9 p| := by
  have constant (i : S) : h (i+1)=h i+1 ↔ h (i+1+1)=h (i+1)+1 :=
    (by decide : ∀ a b c : S,a≠c → closeStep a b → closeStep b c → (b=a+1 ↔ c=b+1))
      _ _ _ (h.injective.ne ((by decide : ∀ j : S,j≠j+1+1) i)) (step i) (step (i+1))
  have iterate (k : ℕ) : h (0+1)=h 0+1 ↔ h ((k:S)+1)=h (k:S)+1 := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ] using ih.trans (constant (k:S))
  have all (i : S) : h (0+1)=h 0+1 ↔ h (i+1)=h i+1 := by
    have a : (i.val:S)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [a] using iterate i.val
  by_cases fw : h (0+1)=h 0+1
  · have eq : flux9 (p∘h)=flux9 p := by
      unfold flux9;simp only [Function.comp_apply,fun i => (all i).mp fw]
      exact h.sum_comp (fun j => flow (p j) (p (j+1)))
    rw [eq]
  · have back (i : S) : h i=h (i+1)+1 := (step i).resolve_right (fun eq => fw ((all i).mpr eq))
    let e : S≃S := (Equiv.addRight (1:S)).trans h
    have rev (i : S) : flow (p (h i)) (p (h (i+1)))= -flow (p (e i)) (p (e i+1)) := by
      change _= -flow (p (h (i+1))) (p (h (i+1)+1))
      rw [←back i];unfold flow cross;ring
    have eq : flux9 (p∘h)= -flux9 p := by
      unfold flux9;simp only [Function.comp_apply,rev,Finset.sum_neg_distrib]
      rw [e.sum_comp (fun j => flow (p j) (p (j+1)))]
    rw [eq,abs_neg]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches
