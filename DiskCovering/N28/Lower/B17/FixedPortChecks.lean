module

public import DiskCovering.N28.Lower.B17.FixedPortRows
public import DiskCovering.N28.Lower.B17.ClippedNinePorts
meta import DiskCovering.N28.Lower.B17.FixedPortRows

@[expose] public section

namespace DiskCovering.N28.Lower.B17.PortFans

private theorem fixed_checksBlock000 : ClippedNinePorts.Block000.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock001 : ClippedNinePorts.Block001.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock002 : ClippedNinePorts.Block002.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock003 : ClippedNinePorts.Block003.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock004 : ClippedNinePorts.Block004.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock005 : ClippedNinePorts.Block005.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock006 : ClippedNinePorts.Block006.certified.rows.all (fixedChecked)=true := by native_decide
private theorem fixed_checksBlock007 : ClippedNinePorts.Block007.certified.rows.all (fixedChecked)=true := by native_decide

theorem fixed_checks : DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks.all (fun b => b.2.rows.all (fixedChecked))=true := by
  simp only [DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks,List.all_cons,List.all_nil,Bool.and_true,
    fixed_checksBlock000,
    fixed_checksBlock001,
    fixed_checksBlock002,
    fixed_checksBlock003,
    fixed_checksBlock004,
    fixed_checksBlock005,
    fixed_checksBlock006,
    fixed_checksBlock007]

end DiskCovering.N28.Lower.B17.PortFans
