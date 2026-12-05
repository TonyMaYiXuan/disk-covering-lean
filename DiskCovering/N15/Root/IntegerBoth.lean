module

public import DiskCovering.N15.Root.IntegerPrepared

@[expose] public section

/-! Both actual box radii share the same integer row computations. -/
namespace DiskCovering.N15.Root
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def Certificate.integerBoth (c : Certificate) : Bool :=
  let p := c.prepareInteger
  (List.finRange 148).all fun i =>
    let (U, V, W) := p.components c i
    integerRowBounds c.qxInt c.qyInt U V W 60 &&
      integerRowBounds c.qxInt c.qyInt U V W 80

private theorem all_conjunction {α : Type} (xs : List α) (f g : α → Bool) :
    xs.all (fun i => f i && g i) = (xs.all f && xs.all g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons, ih]
    simp only [Bool.and_assoc, Bool.and_left_comm]

theorem Certificate.integerBoth_eq (c : Certificate)
    (hx : 0 < c.midpointDenominator) (hy : 0 < c.inverseDenominator) :
    c.integerBoth = (c.checkAt 60 && c.checkAt 80) := by
  have hrow (i : Fin 148) :
      (let (U, V, W) := c.prepareInteger.components c i
       integerRowBounds c.qxInt c.qyInt U V W 60 &&
         integerRowBounds c.qxInt c.qyInt U V W 80) =
      (c.checkRow 60 i && c.checkRow 80 i) := by
    rw [c.preparedComponents_eq]
    change (c.integerCheckRow 60 i && c.integerCheckRow 80 i) = _
    rw [c.integerCheckRow_eq hx hy, c.integerCheckRow_eq hx hy]
  unfold Certificate.integerBoth
  simp_rw [hrow]
  rw [all_conjunction]
  rfl

/-- The integer checker preserves all original input and shape guards. -/
def Certificate.checkInteger (c : Certificate) : Bool :=
  decide (c.midpointNumerators.length = 148) &&
  decide (0 < c.midpointDenominator) &&
  decide (c.inverseNumerators.size = 148) &&
  c.inverseNumerators.all (fun row => decide (row.size = 148)) &&
  decide (0 < c.inverseDenominator) &&
  polynomials.all (Quadratic.check 148) && c.integerBoth

/-- The optimized two-box check is exactly the original checker, in both directions. -/
theorem Certificate.checkInteger_eq (c : Certificate) : c.checkInteger = check c := by
  by_cases hx : 0 < c.midpointDenominator
  · by_cases hy : 0 < c.inverseDenominator
    · simp only [Certificate.checkInteger, check, c.integerBoth_eq hx hy, Bool.and_assoc]
    · simp [Certificate.checkInteger, check, hy]
  · simp [Certificate.checkInteger, check, hx]

end DiskCovering.N15.Root
