module

public import DiskCovering.N27.Lower.B17.Area17.TangentRows00
public import DiskCovering.N27.Lower.B17.Area17.TangentRows01
public import DiskCovering.N27.Lower.B17.Area17.TangentRows02
public import DiskCovering.N27.Lower.B17.Area17.TangentRows03
public import DiskCovering.N27.Lower.B17.Area17.TangentRows04

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.TangentRows

def certified : Tangent.Checked := Tangent.join [TangentRows00.certified, TangentRows01.certified, TangentRows02.certified, TangentRows03.certified, TangentRows04.certified]

end DiskCovering.N27.Classification.Area17.TangentRows
