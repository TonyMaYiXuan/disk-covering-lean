module

public import DiskCovering.N24.Lower.B15.Rings.Phase.Incidence
public import DiskCovering.N24.Lower.B15.Rings.Phase.Transfer
public import DiskCovering.N24.Lower.B15.Rings.Phase.Grid
public import DiskCovering.N24.Lower.B15.Rings.Transport

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot)
open Exact.Certificate.CompactStream

structure CellRow where
  cell : PhaseAffine.Cell
  witness : Option PhaseTransfer.Frame

structure Record where
  graph : Fin 2463
  kind : ℕ
  index : ℕ
  move : Move
  faces : List ℕ
  net : PhaseNetwork.Net
  modes : PhaseCurvature.Modes
  grid : PhaseGrid.Grid
  cells : List CellRow

def readCellRow : Reader CellRow := fun c=>do
  let (cell,c) ← PhaseAffine.readCell c
  let (kind,c) ← readNat c
  if kind=0 then return (⟨cell,none⟩,c)
  if kind>1 then none else
    let (x,c) ← readMany B16.StressPacket.readRat 14 c
    let (slopes,c) ← readMany B16.StressPacket.readRat 17 c
    return (⟨cell,some ⟨x.toArray,slopes.toArray⟩⟩,c)

def readRecord : Reader Record := fun c=>do
  let (g,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 2463 c
  let (k,c) ← readNat c
  let (i,c) ← readNat c
  let (s,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 2 c
  let (o,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 15 c
  let (t,c) ← DiskCovering.N24.Lower.B15.SharpPacket.readFin 8 c
  let (faces,c) ← readMany readNat 31 c
  let (net,c) ← PhaseNetwork.readNet c
  let (m,c) ← PhaseCurvature.read c
  let (grid,c) ← PhaseGrid.readGrid c
  let (cells,c) ← readList readCellRow c
  return (⟨g,k,i,⟨s.val==1,o,t⟩,faces,net,m,grid,cells⟩,c)

def verifiedRow (r : Record) (W : DiskCovering.Energy.Graph.RoundedSchur.Table) (z : CellRow) :=
  PhaseAffine.check z.cell && match z.witness with
    | none => z.cell.empty
    | some f => PhaseTransfer.checkAt W r.modes z.cell f

def check (r : Record) := Id.run do
  let g:=DiskCovering.N24.Lower.B15.Rings.Targets.index r.graph
  let W:=PhaseSamples.response r.net
  return decide (g.kind=r.kind ∧ g.index=r.index ∧ r.net.word=g.word ∧
      r.net.index=r.graph.val ∧ r.grid.word=g.word ∧ r.grid.index=r.graph.val) &&
    transfers g.faces r.faces r.move && PhaseNetwork.check r.net &&
    r.net.rods.all (edgesCheck r.faces) && PhaseCurvature.check r.net r.modes &&
    PhaseGrid.check r.grid (r.cells.map CellRow.cell) && r.cells.all (verifiedRow r W)

private def checkWith (r : Record) (A : DiskCovering.N24.Lower.B15.SchurReplay.Rows 70)
    (out : Option (DiskCovering.N24.Lower.B15.SchurReplay.Rows 70)) : Bool :=
  let g := DiskCovering.N24.Lower.B15.Rings.Targets.index r.graph
  let W := (out.map DiskCovering.N24.Lower.B15.SchurReplay.view).getD (fun _ _ => 0)
  let ports := DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (fun i j : PhaseNetwork.Port =>
    W (PhaseNetwork.port i) (PhaseNetwork.port j))
  decide (g.kind=r.kind ∧ g.index=r.index ∧ r.net.word=g.word ∧
      r.net.index=r.graph.val ∧ r.grid.word=g.word ∧ r.grid.index=r.graph.val) &&
    transfers g.faces r.faces r.move && PhaseNetwork.checkRows r.net A out &&
    r.net.rods.all (edgesCheck r.faces) && PhaseCurvature.checkAt W r.modes &&
    PhaseGrid.check r.grid (r.cells.map CellRow.cell) && r.cells.all (verifiedRow r ports)

@[no_expose] def checkFast (r : Record) : Bool :=
  let A := PhaseNetwork.initialRows r.net
  checkWith r A (DiskCovering.N24.Lower.B15.SchurReplay.run r.net.order A)

@[csimp] theorem check_eq_fast : check = checkFast := by
  funext r
  simp only [checkFast, checkWith, PhaseNetwork.checkRows_eq, PhaseNetwork.result_eq_rows]
  rfl

def recognizes (rows : List Record) (j : Fin 2463) :=
  if (DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=2 ∨ (DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=3 then rows.any (fun r=>r.graph==j) else true

theorem excluded (r : Record) (valid : check r=true) {R : ℝ} {D : RadialStrictVoronoiCover 24 R}
    {hb : D.B=15} (P : Placed D hb (DiskCovering.N24.Lower.B15.Rings.Targets.index r.graph).faces) (hu : D.rho≤comparisonRadius) : False := by
  obtain ⟨h,rows⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨h,grid⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨h,curved⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨h,rods⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨h,net⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨_,transfer⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨Q,_⟩:=transported P r.move transfer
  have base : (PhaseAffine.sys PhaseGrid.baseCell).Holds (PhaseDomain.x Q) := by
    apply PhaseDomain.physical_system Q _ hu
    intro k
    simp [PhaseGrid.baseCell,PhaseAffine.channel,DiskCovering.Exact.Interval.AffineBound.dot]
  obtain ⟨c,cm,_,_,projection⟩:=PhaseGrid.cover _ _ grid _ base
  obtain ⟨z,zm,rfl⟩:=List.mem_map.mp cm
  obtain ⟨affine,tangent⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows z zm)
  have within:=PhaseDomain.physical_system Q z.cell hu projection
  have lower : (comparisonQ:ℝ)^2 < PhaseNetwork.boundaryEnergy r.net (fun i=>DiskCovering.N24.Lower.B15.Rings.angle Q i.val) := by
    apply PhaseAffine.sound z.cell affine within
    intro h
    cases frame : z.witness with
    | none => simp [frame,h] at tangent
    | some f =>
      have cmp : PhaseTransfer.check r.net r.modes z.cell f=true := by simpa [frame, PhaseTransfer.check] using tangent
      rw [←PhaseRange.network_energy Q]
      exact PhaseTransfer.sound_at _ _ curved z.cell f cmp _ (PhaseRange.original Q hu) (PhaseDomain.coord_box Q) projection
  have eu:=upper Q r.net net rods
  have rr : D.rho^2≤(comparisonQ:ℝ)^2 := (sq_le_sq₀ D.radius_nonneg (by norm_num [comparisonQ])).mpr hu
  exact (not_lt_of_ge (eu.trans rr)) lower

end DiskCovering.N24.Lower.B15.Rings.Phase
