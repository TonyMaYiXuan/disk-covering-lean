module

public import DiskCovering.N27.Lower.Posterior.Product.Direct
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16MaskProgram

@[expose] public section

namespace DiskCovering.N27.Posterior.Product

open PhaseClosure PhaseClosure.CompactProductData PhaseClosure.ProductContext

def retained16 (get : Nat → Option (FiniteExitBank.Entry 15)) (keys : List Nat) :=
  (keys.filterMap get).toArray

def gate16 (get : Nat → Option (FiniteExitBank.Entry 15))
    (ctx : Nat → Context) (core : Factor) (columns : Array Nat)
    (ids keys : List Nat) (code : String) : Bool :=
  let bank := retained16 get ids
  match B16MaskProgram.decode core.size columns code with
  | none => false
  | some f =>
    decide (bank.size=ids.length ∧ f.forests.toList.map Forest.original=keys) &&
      CachedProductCertificate.familyCheck (FiniteExitBank.masks bank) ctx core
        (CachedProductCertificate.cache core f.masks) f

def result16 (get : Nat → Option (FiniteExitBank.Entry 15)) (ctx : Nat → Context)
    (core : Factor) (h : ∀ k,(ctx k).factor 0=core) (columns : Array Nat)
    (ids keys : List Nat) (code : String) (ok : gate16 get ctx core columns ids keys code=true) :
    Block 15 ctx := by
  refine ⟨keys,?_⟩
  intro key hk
  cases hf : B16MaskProgram.decode core.size columns code with
  | none => simp [gate16,hf] at ok
  | some f =>
    rw [gate16,hf] at ok
    obtain ⟨fields,body⟩ := Bool.and_eq_true_iff.mp ok
    have same := (of_decide_eq_true fields).2
    rw [← same] at hk
    obtain ⟨row,mem,id⟩ := List.mem_map.mp hk
    have checks := CachedProductCertificate.familyCheck_sound
      (FiniteExitBank.masks (retained16 get ids)) ctx core
      (CachedProductCertificate.cache core f.masks) f h body
    have hc := List.all_eq_true.mp checks row mem
    subst key
    intro q admissible
    exact Forest.closed (FiniteExitBank.masks (retained16 get ids)) f.leaves
      (fun i => (ctx i).domain) row hc (FiniteExitBank.excluded (retained16 get ids)) q admissible

end DiskCovering.N27.Posterior.Product
