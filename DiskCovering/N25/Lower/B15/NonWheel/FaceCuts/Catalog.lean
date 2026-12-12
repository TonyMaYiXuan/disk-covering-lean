module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block007
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block008
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block009
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block010
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block011
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block012
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block013
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block014

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.FaceCuts
open K9.Exterior.NineExterior DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit

def tables : List {v : List RowEntry // v.all FaceCircuit.RowEntry.checked=true} := [
  ⟨Block000.rows,Block000.actual_check⟩,
  ⟨Block001.rows,Block001.actual_check⟩,
  ⟨Block002.rows,Block002.actual_check⟩,
  ⟨Block003.rows,Block003.actual_check⟩,
  ⟨Block004.rows,Block004.actual_check⟩,
  ⟨Block005.rows,Block005.actual_check⟩,
  ⟨Block006.rows,Block006.actual_check⟩,
  ⟨Block007.rows,Block007.actual_check⟩,
  ⟨Block008.rows,Block008.actual_check⟩,
  ⟨Block009.rows,Block009.actual_check⟩,
  ⟨Block010.rows,Block010.actual_check⟩,
  ⟨Block011.rows,Block011.actual_check⟩,
  ⟨Block012.rows,Block012.actual_check⟩,
  ⟨Block013.rows,Block013.actual_check⟩,
  ⟨Block014.rows,Block014.actual_check⟩]

def blocked (i : Fin 674) (t : Core) : Bool :=
  tables.any (fun b=>b.val.any (fun e=>e.blocks i t))

theorem allowed {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB) :
    blocked s.key s.core=false := by
  cases bad : blocked s.key s.core
  · rfl
  obtain ⟨b,_,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨e,member,excluded⟩ := List.any_eq_true.mp hit
  exact (e.sound s.feasible s.key s.word_eq (List.all_eq_true.mp b.property e member) excluded).elim

end DiskCovering.N25.Lower.B15.NonWheel.FaceCuts
