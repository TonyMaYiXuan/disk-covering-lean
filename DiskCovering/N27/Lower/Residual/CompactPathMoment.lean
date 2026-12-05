module

public import DiskCovering.N27.Lower.Residual.CompactGeneralOrdinary
public import DiskCovering.N27.Lower.Residual.CompactActualPathFarkas
public import DiskCovering.N27.Lower.Residual.PathMomentPhysical

@[expose] public section

/-! Direct compact path-moment records. The augmentation retains precisely the
positive original face arms and all actual boundary-anchor arms. Both networks
share the one original geometry; the original-arm map is definitionally the
identity. Every route, closed cap and moment price is checked by the existing
physical path-moment theorem. -/
namespace DiskCovering.N27.Residual.CompactPathMoment
open PhaseClosure.CompactSourcesCodec CompactGeneralOrdinary
open PathDomain SourcePathDomain

/-- Derived, with no second literal copy of faces or center labels. -/
def augment (d : Data) : Data :=
  let offset := (d.geometry.faces.map List.length).sum
  let weights := (List.range d.geometry.rods.length).map fun i =>
    if i < offset then if 0 < d.weights.getD i 0 then 1 else 0 else 1
  { d with weights := weights, denominator := weights.sum }

abbrev pairRule := CompactActualPathFarkas.pairRule

def multiplier (B : Nat) : Parser (Exact.CappedSimplexLinear.Multiplier B) := do
  match ← nat with
  | 0 => pure .one
  | 1 => return .lower (← fin B)
  | 2 => return .upper (← fin B)
  | _ => reject

def term (B paths : Nat) : Parser (Exact.CappedSimplexLinear.Term B paths) := do
  return ⟨← rat,← fin paths,← multiplier B⟩

def entry (B : Nat) (sources : Nat → Option Data) : Parser (PathMomentPhysical.Entry B) := do
  let n ← parseNetwork B sources
  let moment ← parseMoment n.model (upperRadiusQ^2)
  let augmentation := augment n.data
  let m ← nat
  let rules ← vector m (pairRule B augmentation)
  let radianCap ← vector m rat
  let terms ← list (term B m)
  let network : GeneralOrdinaryNetwork.Certificate B n.free n.rods n.pairs :=
    ⟨n.data,n.harmonic,n.rawRod,n.vertex,n.model⟩
  let certificate : PathMomentPhysical.Certificate B n.free n.rods n.pairs m := {
    network := network
    augmentation := augmentation
    originalArm := fun rod => rod
    moment := moment
    rules := rules
    radianCap := radianCap
    terms := terms }
  pure ⟨n.free,n.rods,n.pairs,m,certificate⟩

def document (B : Nat) (sources : Nat → Option Data) : Parser (List (PathMomentPhysical.Entry B)) := do
  let version ← nat
  let owners ← nat
  if version ≠ 1 ∨ owners ≠ B then reject else list (entry B sources)

def decode (B : Nat) (sources : Nat → Option Data) (code : String) :=
  parseCompressed (document B sources) code

def check {B : Nat} (rows : List (PathMomentPhysical.Entry B)) : Bool :=
  rows.all (fun e => e.certificate.check (upperRadiusQ^2))

theorem checked_member {B : Nat} {rows : List (PathMomentPhysical.Entry B)}
    (h : check rows = true) (e : PathMomentPhysical.Entry B) (he : e ∈ rows) :
    e.certificate.check (upperRadiusQ^2) = true := List.all_eq_true.mp h e he

/-- Same actual competitor, same cyclic frame, no separate path/domain premise. -/
theorem excluded {n : Nat} {rows : List (PathMomentPhysical.Entry (n+1))}
    (h : check rows = true) (e : PathMomentPhysical.Entry (n+1)) (he : e ∈ rows)
    {R : ℝ} (C : Classification.ActualCompetitor R) (hc : C.ownerCycle.count=n+1)
    (frame : Exact.CyclicAngleTransport.Data (n+1)) (hf : frame.Valid)
    (I : CompetitorGeometry.FramedIncidence C hc e.certificate.augmentation frame) : False :=
  e.certificate.excluded (checked_member h e he) C hc frame hf I

end DiskCovering.N27.Residual.CompactPathMoment
