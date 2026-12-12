module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block000
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block001
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block002
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block003
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block004
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block005
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block006
public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block007
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block000
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block001
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block002
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block003
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block004
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block005
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block006
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Block007

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathRows
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

def certified (xs : List DiskCovering.N25.Lower.B15.NonWheel.PathProgram.Row) (ok : xs.all PathProgram.Row.valid=true) :
    List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Certified :=
  xs.attach.map (fun h=>⟨h.val,List.all_eq_true.mp ok h.val h.property⟩)

def entries : Array DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Certified := ([certified Block000.rows Block000.actual_check, certified Block001.rows Block001.actual_check, certified Block002.rows Block002.actual_check, certified Block003.rows Block003.actual_check, certified Block004.rows Block004.actual_check, certified Block005.rows Block005.actual_check, certified Block006.rows Block006.actual_check, certified Block007.rows Block007.actual_check] : List (List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Certified)).flatten.toArray
theorem size_eq : entries.size=58 := by native_decide

def bank (j : Fin 58) : DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Certified := entries[j.val]'(size_eq.symm ▸ j.isLt)

end DiskCovering.N25.Lower.B15.NonWheel.PathRows
