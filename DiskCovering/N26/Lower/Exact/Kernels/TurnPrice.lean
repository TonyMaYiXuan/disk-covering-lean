module

public import DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N26.Lower.Exact.Kernels.TurnPrice

open Exact.Certificate.CompactStream DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent

/-- The projected signed sector increments and the original responsibility shares
all lie in [-1,1]. The additional one-coordinate rows in a packet pay for each
residual at its appropriate endpoint, so an accepted dual needs no perfect rounding. -/
structure Packet (d : ℕ) where
  rows : Array (Row d × ℕ)

def Packet.source {d : ℕ} (p : Packet d) (j : Fin p.rows.size) : Row d := p.rows[j].1

def Packet.weights {d : ℕ} (p : Packet d) : Current p.rows.size :=
  (List.finRange p.rows.size).map fun j => (j,p.rows[j].2)

def check {d : ℕ} (p : Packet d) : Bool :=
  DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check p.source (fun _ => 1) p.weights

theorem sound {d : ℕ} (p : Packet d) (ok : check p = true) (x : Fin d → ℝ)
    (box : ∀ i, |x i| ≤ 1)
    (src : ∀ j : Fin p.rows.size, (p.rows[j].1).value x ≤ ((p.rows[j].1).bound : ℝ)) : False :=
  DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.sound p.source (fun _ => 1) p.weights ok x (by simpa using box) src

def term (d : ℕ) : Reader (Fin d × ℤ) := fun c => do
  let (j,c) ← readNat c
  let (a,c) ← readInt c
  if h : j < d then return ((⟨j,h⟩,a),c) else none

def weighted (d : ℕ) : Reader (Row d × ℕ) := fun c => do
  let (w,c) ← readNat c
  let (b,c) ← readInt c
  let (a,c) ← readList (term d) c
  return ((⟨a,b⟩,w),c)

def readPacket (d : ℕ) : Reader (Packet d) := fun c => do
  let (rows,c) ← readArray (weighted d) c
  return (⟨rows⟩,c)

def accepted (d : ℕ) (code : Payload) : Bool :=
  match parse code (readPacket d) with
  | none => false
  | some p => check p

theorem decoded_sound {d : ℕ} {code : Payload} (ok : accepted d code = true) :
    ∃ p, parse code (readPacket d) = some p ∧
      ∀ x : Fin d → ℝ, (∀ i, |x i| ≤ 1) →
        (∀ j : Fin p.rows.size, (p.rows[j].1).value x ≤ ((p.rows[j].1).bound : ℝ)) → False := by
  cases he : parse code (readPacket d) with
  | none => simp [accepted,he] at ok
  | some p =>
    refine ⟨p,rfl,?_⟩
    exact sound p (by simpa [accepted,he] using ok)

end DiskCovering.N26.Lower.Exact.Kernels.TurnPrice
