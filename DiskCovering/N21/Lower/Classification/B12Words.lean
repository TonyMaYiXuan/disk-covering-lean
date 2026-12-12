module

public import DiskCovering.N21.Lower.Classification.B12CyclicTransport
meta import DiskCovering.N21.Lower.Classification.B12CyclicTransport

@[expose] public section

/-! Completeness of the original 38 B12 patterns, with the exact step
convention and the guard shift induced by reflecting an inner ear. -/

namespace DiskCovering.N21.Lower.Classification.B12Words

open scoped BigOperators
open DiskCovering.N21.Lower.Residual

def step (j : Fin 38) (i : Fin 8) : ℕ :=
  if i ∈ Residual.B12Data.zeroSet j then 1 else 2

def relabel (reversed : Bool) (i : Fin 8) : Fin 8 :=
  if reversed then -i else i

def mark (s : Fin 8 → ℕ) (i : Fin 8) : Fin 12 :=
  ⟨(∑ h : Fin 8, if 0 < h.val ∧ h.val ≤ i.val then s h else 0) % 12, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete_finite : ∀ w : Fin 8 → Fin 3,
    (∀ i,0<(w i).val) → (∑ i,(w i).val)=12 →
    ∃ j : Fin 38, ∃ reversed : Bool,
      ∀ i,step j i=(w (relabel reversed i)).val := by
  native_decide

theorem complete (s : Fin 8 → ℕ)
    (hrange : ∀ i,1≤s i ∧ s i≤2) (hsum : (∑ i,s i)=12) :
    ∃ j : Fin 38, ∃ reversed : Bool,
      ∀ i,step j i=s (relabel reversed i) := by
  let w : Fin 8 → Fin 3 := fun i => ⟨s i,by have h:=hrange i;omega⟩
  exact complete_finite w (fun i => by have h:=hrange i;change 0<s i;omega) hsum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem source_mark_binding : ∀ (j : Fin 38) (i : Fin 8),
    DiskCovering.N21.Lower.Classification.B12CyclicTransport.guardIndex j i=mark (step j) i := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Reflecting the ear fixes its middle inner label 0 and sends its
preceding support owner to the new owner 0. The resulting offset is p7,
and one common reflection transports every other support owner. -/
theorem reflected_mark_finite : ∀ w : Fin 8 → Fin 3,
    (∀ i,0<(w i).val) → (∑ i,(w i).val)=12 →
    ∀ i : Fin 8,
      mark (fun h => (w h).val) (-(i+1)) =
        mark (fun h => (w h).val) 7 - mark (fun h => (w (-h)).val) i := by
  native_decide

theorem reflected_mark (s : Fin 8 → ℕ)
    (hrange : ∀ i,1≤s i ∧ s i≤2) (hsum : (∑ i,s i)=12) (i : Fin 8) :
    mark s (-(i+1))=mark s 7-mark (fun h=>s (-h)) i := by
  let w : Fin 8 → Fin 3 := fun i => ⟨s i,by have h:=hrange i;omega⟩
  exact reflected_mark_finite w
    (fun i => by have h:=hrange i;change 0<s i;omega) hsum i

end DiskCovering.N21.Lower.Classification.B12Words
