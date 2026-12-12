module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block000
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block001
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block002
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block003
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block004
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block005
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block006
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block007
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block008
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block009
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block010
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block011
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block012
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block013
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block014
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block015
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block016
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block000
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block001
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block002
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block003
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block004
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block005
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block006
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block007
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block008
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block009
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block010
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block011
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block012
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block013
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block014
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block015
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block016

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart00
def rows := [Batch00.EarThreeAnnuli0.rows,Batch00.EarThreeAnnuli1.rows,Batch00.EarThreeAnnuli2.rows,Batch00.EarThreeAnnuli3.rows,Batch00.EarThreeAnnuli4.rows,Batch00.EarThreeAnnuli5.rows,Batch00.EarThreeAnnuli6.rows,Batch00.EarThreeAnnuli7.rows,Batch00.EarThreeAnnuli8.rows,Batch00.EarThreeAnnuli9.rows,Batch00.EarThreeAnnuli10.rows,Batch00.EarThreeAnnuli11.rows,Batch00.EarThreeAnnuli12.rows,Batch00.EarThreeAnnuli13.rows,Batch00.EarThreeAnnuli14.rows,Batch00.EarThreeAnnuli15.rows,Batch00.EarThreeAnnuli16.rows].flatten
attribute [irreducible] rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.check = true := by native_decide

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart00
