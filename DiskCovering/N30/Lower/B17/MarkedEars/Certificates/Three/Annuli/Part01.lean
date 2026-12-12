module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block017
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block018
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block019
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block020
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block021
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block022
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block023
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block024
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block025
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block026
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block027
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block028
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block029
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block030
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block031
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block032
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block033
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block017
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block018
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block019
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block020
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block021
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block022
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block023
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block024
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch00.Block025
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block026
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block027
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block028
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block029
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block030
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block031
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block032
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.Batch01.Block033

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart01
def rows := [Batch00.EarThreeAnnuli17.rows,Batch00.EarThreeAnnuli18.rows,Batch00.EarThreeAnnuli19.rows,Batch00.EarThreeAnnuli20.rows,Batch00.EarThreeAnnuli21.rows,Batch00.EarThreeAnnuli22.rows,Batch00.EarThreeAnnuli23.rows,Batch00.EarThreeAnnuli24.rows,Batch00.EarThreeAnnuli25.rows,Batch01.EarThreeAnnuli26.rows,Batch01.EarThreeAnnuli27.rows,Batch01.EarThreeAnnuli28.rows,Batch01.EarThreeAnnuli29.rows,Batch01.EarThreeAnnuli30.rows,Batch01.EarThreeAnnuli31.rows,Batch01.EarThreeAnnuli32.rows,Batch01.EarThreeAnnuli33.rows].flatten
attribute [irreducible] rows

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem verified : rows.all DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.check = true := by native_decide

end DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuliPart01
