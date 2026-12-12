module

public import DiskCovering.N13.Lower.Energy.Partition

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric

open scoped BigOperators

def coverBits (c : Certificate) : Bool :=
  decide (∀ k : Fin c.weights.length,
    if h : k.val < c.boundary then
      ∀ i : Fin c.boundary, coeff c k i = if i = ⟨k.val,h⟩ then 1 else 0
    else (key c).testBit (mask c k) = true)

def checkCoverBits : Bool :=
  match decode catalogPayload with
  | none => false
  | some certs => certs.all coverBits

theorem bits_member (h : checkCoverBits = true) {certs : List Certificate}
    (hd : decode catalogPayload = some certs) {c : Certificate} (hc : c ∈ certs) :
    coverBits c = true := by
  unfold checkCoverBits at h
  rw [hd] at h
  exact List.all_eq_true.mp h c hc

end DiskCovering.N13.Lower.Energy.Metric
