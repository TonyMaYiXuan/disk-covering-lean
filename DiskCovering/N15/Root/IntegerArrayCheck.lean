module

public import DiskCovering.N15.Root.IntegerArrays
public import DiskCovering.N15.Root.IntegerBoth

@[expose] public section

/-! Shared array computation and guards for the actual two-box certificate. -/
namespace DiskCovering.N15.Root
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def IntegerArrays.checkBoth (p : IntegerArrays) (c : Certificate) (i : Fin 148) : Bool :=
  let (u, v, w) := p.components c i
  integerRowBounds c.qxInt c.qyInt u v w 60 &&
    integerRowBounds c.qxInt c.qyInt u v w 80

def Certificate.integerBothArrays (c : Certificate) : Bool :=
  let p := c.prepareArrays
  (List.finRange 148).all (p.checkBoth c)

theorem Certificate.integerBothArrays_eq (c : Certificate) :
    c.integerBothArrays = c.integerBoth := by
  unfold Certificate.integerBothArrays Certificate.integerBoth IntegerArrays.checkBoth
  simp only [c.arrayComponents_eq]

def Certificate.integerGuards (c : Certificate) : Bool :=
  decide (c.midpointNumerators.length = 148) &&
  decide (0 < c.midpointDenominator) &&
  decide (c.inverseNumerators.size = 148) &&
  c.inverseNumerators.all (fun row => decide (row.size = 148)) &&
  decide (0 < c.inverseDenominator) &&
  polynomials.all (Quadratic.check 148)

end DiskCovering.N15.Root
