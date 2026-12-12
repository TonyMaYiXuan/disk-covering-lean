module

public import DiskCovering.N27.Lower.B15.K10.FrontChecks.Predicate

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Interval DiskCovering.Exact.Certificate DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite DiskCovering.N27.Lower.Residual Elimination.Residual.B15TenAnnulus
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[noinline] private def neighborVector (faces : Finset (Finset Nat)) :
    Vector (Finset (Fin 15)) 10 :=
  Vector.ofFn (DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.nearWith faces)

private theorem neighborVector_get (S : Finset (Fin 15)) (w : Fin 2967) (j : Fin 10) :
    (neighborVector (collarFaces S w)).get j = nearGeneral S w j := by
  ext a
  simp only [neighborVector, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.nearWith,
    nearGeneral, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, ⟨hf, hj⟩, ha⟩
    exact ⟨f, hf, ha, hj⟩
  · rintro ⟨f, hf, ha, hj⟩
    exact ⟨f, ⟨hf, hj⟩, ha⟩

private def geometryWith (S : Finset (Fin 15)) (w : Fin 2967) : Bool :=
  if h : GoodSupport S w then
    let ranks := Vector.ofFn (rankSupport S w h)
    let colors := Vector.ofFn (color S w)
    let owners := Vector.ofFn (subsetOrder S)
    let neighbors := neighborVector (collarFaces S w)
    collarBoundaryCheck ranks.get colors.get &&
      decide (∀ a : Fin 15, ∀ j : Fin 10, a ∈ neighbors.get j ↔
        ∃ i : Fin S.card, owners.get i = a ∧ collarRelated ranks.get colors.get i j)
  else false

private theorem geometryWith_eq (S : Finset (Fin 15)) (w : Fin 2967) :
    geometryWith S w = geometryCheck S w := by
  simp only [geometryWith, geometryCheck, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, neighborVector_get]

private def formatWith (w : Fin 2967) : Bool := decide (
  6 ≤ (Finset.univ.image (Elimination.Residual.B15TenTargets.support w)).card ∧
  ∀ e : EarChoice, GoodSupport (present e) w → geometryWith (present e) w = true)

private theorem formatWith_eq (w : Fin 2967) : formatWith w = formatBlock w := by
  simp only [formatWith, formatBlock, geometryWith_eq]

private def frontCoveredWith {p n m : Nat} (t : Table p n m) (w : Fin 2967) (e : EarChoice) : Bool :=
  let faces := collarFaces (present e) w ∪ earFaces e
  (t.wordEarly w ++ t.outerEarly w (earIndex e)).any fun i =>
    (t.source i).required.all fun ab =>
      decide (ab.1 = ab.2) || DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.adjacencyWith faces rimOnly ab.1 ab.2

private theorem frontCoveredWith_eq {p n m : Nat} (t : Table p n m) (w : Fin 2967) (e : EarChoice) :
    frontCoveredWith t w e = t.frontCovered w e := by
  simp only [frontCoveredWith, DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite.Table.frontCovered, DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.adjacencyWith_eq, DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite.Source.supported]

private def frontWith {p n m : Nat} (t : Table p n m) (w : Fin 2967) : Bool := decide (
  ∀ e : EarChoice, GoodSupport (present e) w → frontCoveredWith t w e = true ∨
    ∃ s : Fin m, t.slot w (earIndex e) = some s ∧ t.word s = w ∧ t.ear s = e)

private theorem frontWith_eq {p n m : Nat} (t : Table p n m) (w : Fin 2967) :
    frontWith t w = t.frontCheck w := by
  simp only [frontWith, DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite.Table.frontCheck, frontCoveredWith_eq]

@[noinline] private def checkOn {p n m : Nat} (t : Table p n m) (first width : Nat) : Bool :=
  DiskCovering.Exact.Certificate.FiniteRangeCheck.check (fun w => formatWith w && frontWith t w) first width

/-- Share the actual table across this range, and the collar data within each word. -/
@[no_expose] def checkRange (first width : Nat) : Bool :=
  checkOn DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData.table first width

theorem checkRange_eq (first width : Nat) :
    checkRange first width = DiskCovering.Exact.Certificate.FiniteRangeCheck.check gate first width := by
  unfold checkRange checkOn
  apply congrArg (fun f => DiskCovering.Exact.Certificate.FiniteRangeCheck.check f first width)
  funext w
  simp only [gate, formatWith_eq, frontWith_eq]

end DiskCovering.N27.Lower.B15.K10.FrontChecks.Classification.B15TenFrontChecks
