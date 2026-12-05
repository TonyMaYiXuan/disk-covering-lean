module

public import DiskCovering.N27.Lower.B14.Area.Format

@[expose] public section

namespace DiskCovering.N27.Area.B14

def budgetQ (r : Row) : ℚ :=
  let weight : ℚ := (r.system.rods.map Prod.snd).sum
  let signedPrice : ℚ := (r.system.prices.map Prod.snd).sum
  let shell : ℚ := r.system.shellPrice
  (weight + shell*((24-r.word.length : Nat) : ℚ)*triangleQ)*upperRadiusQ^2 + signedPrice

def Bind (r : Row) : Prop :=
  (∀ e ∈ r.system.rods, labels e.1 ∈ rods r.strip r.word) ∧
  (∀ e ∈ r.system.prices, e.1.val < 14) ∧
  r.system.anchors.map labels = cycleEdges 14 0 ∧
  (r.system.shellPrice = 0 ∨ (r.strip = false ∧ r.system.shell.map labels = cycleEdges r.word.length 28)) ∧
  0 < r.system.anchorPrice ∧ budgetQ r < (r.system.anchorPrice : ℚ)*lowerQ

instance (r : Row) : Decidable (Bind r) := by unfold Bind; infer_instance

def Row.check (r : Row) : Bool :=
  decide (Bind r) && IntegerGram.check r.scaleSq r.system.form r.columns

def Row.signature (r : Row) : Signature := (r.key,r.strip,r.word)

def accepts (p : CompactData.Payload) (keys : List Signature) : Bool :=
  match decode p with
  | none => false
  | some rows => decide (rows.map Row.signature = keys) && rows.all Row.check

end DiskCovering.N27.Area.B14
