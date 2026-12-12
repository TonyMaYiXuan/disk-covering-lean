module

public import DiskCovering.N27.Lower.B14.Area.Format
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Area.B14Part
open DiskCovering.N27.Root (upperRadiusQ)
open Geometry.Basic (cross length)

open DiskCovering.Exact

def budgetQ (r : Row) : ℚ :=
  let weight : ℚ := (r.system.rods.map Prod.snd).sum
  let signedPrice : ℚ := (r.system.prices.map Prod.snd).sum
  let shell : ℚ := r.system.shellPrice
  (weight + shell * ((24 - r.word.length : Nat) : ℚ) * triangleQ) * upperRadiusQ ^ 2 + signedPrice

def Bind (r : Row) : Prop :=
  (∀ e ∈ r.system.rods, labels e.1 ∈ rods r.strip r.word) ∧
  (∀ e ∈ r.system.prices, e.1.val < 14) ∧
  r.system.anchors.map labels = cycleEdges 14 0 ∧
  (r.system.shellPrice = 0 ∨ (r.strip = false ∧ r.system.shell.map labels = cycleEdges r.word.length 28)) ∧
  0 < r.system.anchorPrice ∧ budgetQ r < (r.system.anchorPrice : ℚ) * lowerQ

instance (r : Row) : Decidable (Bind r) := by unfold Bind; infer_instance

def toTerms (s : Energy.Graph.Physical.System 80) : Energy.Schur.Exact.HermitianSchur.Terms 80 :=
  (s.rods.map fun r => ((2 * (r.2 : ℚ)), .rod r.1.1 r.1.2)) ++
  (s.prices.map fun p => ((2 * p.2 : ℚ), .norm p.1)) ++
  (s.anchors.map fun e => (-(s.anchorPrice : ℚ), .cross e.1 e.2)) ++
  (s.shell.map fun e => ((s.shellPrice : ℚ), .cross e.1 e.2))

def Row.check (r : Row) : Bool :=
  decide (Bind r) && Energy.Schur.Exact.HermitianSchur.check (toTerms r.system)

def Row.signature (r : Row) : Signature := (r.key, r.strip, r.word)

def accepts (p : Exact.Certificate.CompactStream.Payload) (keys : List Signature) : Bool :=
  match decode p with
  | none => false
  | some rows => decide (rows.map Row.signature = keys) && rows.all Row.check

end DiskCovering.N27.Lower.B14.Area.B14Part
