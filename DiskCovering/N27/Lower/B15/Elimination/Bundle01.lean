module

public import DiskCovering.N27.Lower.B15.Elimination.Ordinary.CatalogExtra
public import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Candidate.Bundle01
public import DiskCovering.Energy.Graph.CyclicAngleTransport
public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual
public import DiskCovering.N27.Lower.B15.Elimination.SupportCensus
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

section
/-! Every ordinary source is consumed on the very same actual placement.
The actual responsibility gaps supply the full closed radian domain. A
checked common cyclic frame transports those gaps and their anchor phase;
no independent angle assignment or extra continuous premise is requested.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryActual
open DiskCovering.N27.Root (upperRadiusQ upperRadius)
open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators
noncomputable section

abbrev deficits := @DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits 15

theorem deficits_domain {g : Fin 15 → ℝ} (hg : Domain cap g) :
    Deficits (deficits g) :=
  DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficits_domain hg

theorem deficit_angles (g : Fin 15 → ℝ) (i : Fin 15) :
    DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryPhysical.angles (deficits g) i=DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix g i :=
  DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.deficit_angles g i

theorem actual_domain {R : ℝ} (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=15) : Domain cap (DiskCovering.N27.Lower.Candidate.actualGaps C hc) :=
  DiskCovering.N27.Lower.Candidate.actualGaps_full_domain C hc

theorem actual_anchor_framed {R : ℝ} (C : ActualCompetitor R)
    (hc : C.ownerCycle.count=15) (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 15)
    (hf : frame.Valid) (i : Fin 15) :
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hc (frame.anchor i)=
      (Real.cos (framedAngle
        (Candidate.CompetitorAngles.phase C hc+
          DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Candidate.actualGaps C hc) frame.base)
        frame.reverse
        (DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryPhysical.angles (deficits (fun j => DiskCovering.N27.Lower.Candidate.actualGaps C hc (frame.gap j))) i)),
       Real.sin (framedAngle
        (Candidate.CompetitorAngles.phase C hc+
          DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Candidate.actualGaps C hc) frame.base)
        frame.reverse
        (DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryPhysical.angles (deficits (fun j => DiskCovering.N27.Lower.Candidate.actualGaps C hc (frame.gap j))) i))) :=
  DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.actual_anchor_framed_of (DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hc)
    (DiskCovering.N27.Lower.Candidate.actualGaps C hc) (Candidate.CompetitorAngles.phase C hc)
    (actual_domain C hc).2 (fun j => by
      simpa only [DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor,DiskCovering.N27.Lower.Residual.CompetitorGeometry.cycleIndex,
        DiskCovering.N27.Lower.Candidate.actualAnchor,DiskCovering.N27.Lower.Candidate.cycleIndex,Candidate.FullAngle.angles,
        DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix,circle] using
          Candidate.CompetitorAngles.actualAnchor_eq_circle C hc j) frame hf i

/-- The only extra input is the already constructed common-cell incidence
of this finite source on this competitor and this checked finite frame. -/
theorem excluded {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)
    (i : Fin 574) (frame : DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.Data 15) (hf : frame.Valid)
    (I : DiskCovering.N27.Lower.Residual.CompetitorGeometry.FramedIncidence C hc (Ordinary.Residual.B15Ordinary.allData i) frame) : False := by
  let g := fun j => DiskCovering.N27.Lower.Candidate.actualGaps C hc (frame.gap j)
  let x := deficits g
  have hg : Domain cap g := frame.domain hf (actual_domain C hc)
  have hx : Deficits x := deficits_domain hg
  have hs : C.coveringRadius^2 ≤ ((upperRadiusQ^2 : ℚ) : ℝ) := by
    have h := mul_self_le_mul_self C.radius_nonneg C.below_upper.le
    simpa only [upperRadius,Rat.cast_pow,pow_two,Rat.cast_mul] using h
  apply Ordinary.Residual.B15Ordinary.all_excluded_framed i C.centers I.placement C.coveringRadius x
    (Candidate.CompetitorAngles.phase C hc+
      DiskCovering.Energy.Graph.Exact.CyclicAngleTransport.anglePrefix (DiskCovering.N27.Lower.Candidate.actualGaps C hc) frame.base)
    frame.reverse I.toCellIncidence.premises _ hx hs
  intro j
  rw [I.anchors]
  exact actual_anchor_framed C hc frame hf j


end
end DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryActual
end

section
/-! Compact original B15 support dispatch.

The original 1,979 canonical rows and 70,446 rooted keys are retained.
Identical finite maps occupy one pool entry.  Owner images are obtained
from the same global frame, and each face image is rebuilt from the
source's required arms and its one center map.  The existing `Case.check`
and forty-nine complete-domain gates remain the mathematical consumer.
Successful decoding alone asserts no graph coverage or continuous bound.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Compact
open DiskCovering.N27.Lower.Residual (Hub)
open DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
open DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel

def relabel : Parser DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data := do
  pure ⟨← bool, ← fin 15, ← bool, ← fin 9⟩

def shellMap : Parser (Fin 9 → Fin 9) := do
  let values ← fixedList 9 (fin 9)
  pure (fun i => values.getD i.val 0)

/-- The source center map is global; only its nine shell images are stored. -/
def centers (r : DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.Data) (shell : Fin 9 → Fin 9)
    (i : Fin 24) : Fin 24 :=
  if h : i.val < 15 then (DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportRelabel.owner r ⟨i.val,h⟩).castAdd 9
  else Fin.natAdd 15 (shell ⟨i.val-15,by have hi := i.isLt; omega⟩)

/-- These are precisely the mapped required arms at this original hub.
The pure source-map gate checks both membership and a common actual clique.
Inactive positive-scope hubs get the harmless zero triple. -/
def imageList (d : DiskCovering.N27.Lower.Residual.Data) (center : Fin 24 → Fin 24) (f : Nat) : List (Fin 24) :=
  d.geometry.rods.zipIdx.filterMap fun row =>
    if row.1.1 = Hub.face f ∧ (d.positiveScope = false ∨ 0 < d.weights.getD row.2 0) then
      if h : row.1.2 < 24 then some (center ⟨row.1.2,h⟩) else none
    else none

@[noinline] def imagesTable (d : DiskCovering.N27.Lower.Residual.Data) (center : Fin 24 → Fin 24) :
    DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix (Fin 24) 9 3 :=
  let values := Array.ofFn (fun f : Fin 9 => imageList d center f.val)
  DiskCovering.Exact.Certificate.FiniteTable.materialize (fun f j =>
    let row := values[f.val]'(by simp [values])
    row.getD j.val (row.headD 0))

def caseValue : Parser Case := do
  match ← nat with
  | 0 => pure .gap
  | 1 =>
      let id ← fin 574
      let r ← relabel
      let shell ← shellMap
      let centerVec := Vector.ofFn (centers r shell)
      let center := centerVec.get
      pure (.source id r center (imagesTable (Ordinary.Compact.Residual.B15Ordinary.Sources.data id) center).get)
  | 2 => return .survivor (← fin 15) (← relabel)
  | _ => reject

def prefixCodes (differences : List Nat) : Array Nat :=
  (differences.foldl (fun (state : Nat × Array Nat) d =>
    let code := state.1+d
    (code,state.2.push code)) (0,#[])).2

/-- Typed indices reject bad pool references.  The original format gate
checks all key lengths, strict ordering and packed-frame bounds. -/
def document : Parser Table := do
  let version ← nat
  if version ≠ 1 then reject else
    let pool ← array caseValue
    let indices ← array (fin pool.size)
    let differences ← list nat
    let orbits ← array nat
    let cases := indices.map (fun i => pool[i.val]'i.isLt)
    let table : Table := ⟨cases,prefixCodes differences,orbits⟩
    if table.formatCheck then pure table else reject

def decode (text : String) : Option Table := parseCompressed document text

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15SupportCensus.Compact
end
