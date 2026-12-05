module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Sources
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Sources
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part000
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part000
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part001
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part001
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part002
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part002
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part003
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part003
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part004
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part004
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part005
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part005
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part006
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part006
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part007
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part007
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part008
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part008
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part009
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part009
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part010
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part010
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part011
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part011
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part012
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part012
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part013
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part013
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part014
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part014
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part015
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part015
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part016
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part016
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part017
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part017
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part018
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part018
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part019
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part019
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part020
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Code.Part020

@[expose] public section

namespace DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.Block000
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def code : String := String.join [
  Code.Part000.chunk,
  Code.Part001.chunk,
  Code.Part002.chunk,
  Code.Part003.chunk,
  Code.Part004.chunk,
  Code.Part005.chunk,
  Code.Part006.chunk,
  Code.Part007.chunk,
  Code.Part008.chunk,
  Code.Part009.chunk,
  Code.Part010.chunk,
  Code.Part011.chunk,
  Code.Part012.chunk,
  Code.Part013.chunk,
  Code.Part014.chunk,
  Code.Part015.chunk,
  Code.Part016.chunk,
  Code.Part017.chunk,
  Code.Part018.chunk,
  Code.Part019.chunk,
  Code.Part020.chunk
]
def parsed := CompactGeneralOrdinary.decode 16 DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.Sources.lookup code
def rows := parsed.getD []
theorem format_checked : parsed.isSome = true := by native_decide
theorem row_count : rows.length=21 := by native_decide
def entry (i : Fin 21) : GeneralOrdinaryPhysical.Entry 16 :=
  rows.get ⟨i.val,by simpa only [row_count] using i.isLt⟩
end DiskCovering.N27.Residual.AdditionalOrdinary.B16Moment.Block000
