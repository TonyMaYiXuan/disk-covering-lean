module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData
open K9.Shell.Ears.NinePath.Ring
def row : Fin 5 → K9.Shell.Ears.NinePath.Ring.Faces.Row := ![⟨2100,-3750,0,0,0,0,1240490,1240716⟩,
  ⟨-10800,2750,0,0,0,0,498143,498363⟩,
  ⟨-5000,3750,0,0,0,0,1061790,1062016⟩,
  ⟨-5000,-2750,0,0,0,0,677680,677900⟩,
  ⟨2100,0,-10800,0,0,0,659737,659938⟩]
theorem paid : ∀i : Fin 5,K9.Shell.Ears.NinePath.Ring.Faces.check (row i)=true:=by native_decide
def cap (i : Fin 5) : ℚ := ((row i).fare:ℚ)/1000000
theorem total : 3*(cap 0+cap 2)+7*(cap 1+cap 3)+2*cap 4 < 7.22*(2*3.141592)-18*1.5968:=by decide +kernel

end DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData
