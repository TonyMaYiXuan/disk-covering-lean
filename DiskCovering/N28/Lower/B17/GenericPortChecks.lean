module

public import DiskCovering.N28.Lower.B17.GenericPorts
public import DiskCovering.N28.Lower.B17.ClippedNinePorts
meta import DiskCovering.N28.Lower.B17.GenericPorts

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase

private theorem generic_checksBlock000 : ClippedNinePorts.Block000.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock001 : ClippedNinePorts.Block001.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock002 : ClippedNinePorts.Block002.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock003 : ClippedNinePorts.Block003.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock004 : ClippedNinePorts.Block004.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock005 : ClippedNinePorts.Block005.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock006 : ClippedNinePorts.Block006.certified.rows.all (genericChecked)=true := by native_decide
private theorem generic_checksBlock007 : ClippedNinePorts.Block007.certified.rows.all (genericChecked)=true := by native_decide

theorem generic_checks : DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks.all (fun b => b.2.rows.all (genericChecked))=true := by
  simp only [DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks,List.all_cons,List.all_nil,Bool.and_true,
    generic_checksBlock000,
    generic_checksBlock001,
    generic_checksBlock002,
    generic_checksBlock003,
    generic_checksBlock004,
    generic_checksBlock005,
    generic_checksBlock006,
    generic_checksBlock007]

end DiskCovering.N28.Lower.B17.MarkedBase
