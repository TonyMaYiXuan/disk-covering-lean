module

public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block007
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block008
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block009
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block010
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block011
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block012
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block013
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block014
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Block015

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel
def catalog : List {xs : List (Ticket 335) // xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank)=true} := [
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
  ⟨Block014.rows,Block014.actual_check⟩,
  ⟨Block015.rows,Block015.actual_check⟩]

def fires (i : Fin 674) (t : Core) (tip : Tip) : Bool :=
  catalog.any (fun b=>b.val.any (fun q=>q.fires i t tip))

theorem allowed {ρ : ℝ} {C : DiskCovering.N25.Lower.Classification.Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB) :
    fires s.key s.core s.book.mark=false := by
  cases bad : fires s.key s.core s.book.mark
  · rfl
  obtain ⟨b,_,hit⟩ := List.any_eq_true.mp bad
  obtain ⟨q,mem,used⟩ := List.any_eq_true.mp hit
  exact (q.rejects Headers.OldHeaders.bank (List.all_eq_true.mp b.property q mem) s used).elim

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps
