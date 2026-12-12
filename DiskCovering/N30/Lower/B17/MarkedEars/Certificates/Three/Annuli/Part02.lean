module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block034
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block035
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block036
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block037
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block038
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block039
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block040
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block041
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block042
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block043
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block044
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block045
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block046
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block047
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block048
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block049
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block050
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block034
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block035
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block036
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block037
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block038
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block039
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block040
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block041
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block042
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block043
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block044
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block045
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block046
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block047
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block048
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block049
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block050

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart02
def rows := [Batch01.EarThreeAnnuli34.rows,Batch01.EarThreeAnnuli35.rows,Batch01.EarThreeAnnuli36.rows,Batch01.EarThreeAnnuli37.rows,Batch01.EarThreeAnnuli38.rows,Batch01.EarThreeAnnuli39.rows,Batch01.EarThreeAnnuli40.rows,Batch01.EarThreeAnnuli41.rows,Batch01.EarThreeAnnuli42.rows,Batch01.EarThreeAnnuli43.rows,Batch01.EarThreeAnnuli44.rows,Batch01.EarThreeAnnuli45.rows,Batch01.EarThreeAnnuli46.rows,Batch01.EarThreeAnnuli47.rows,Batch01.EarThreeAnnuli48.rows,Batch01.EarThreeAnnuli49.rows,Batch01.EarThreeAnnuli50.rows].flatten
attribute [irreducible] rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.check = true := by native_decide

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart02
