module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block007
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&3I@p!4h-+oMP;BX000yu=E,sG]yvy$)];:/qE6f2NUnSQ=DG2?N$:#ZJ?/X]z&fIm3ba3Gz/e;b5N4kN16$xl&s+*R4sb6oeZbW^2LrV891v5xa7PZH!818g1tj2!74vT/T[h2&i8PXMcFl:w8zUzMOh8-4FVS#ux[n~m*9Qlx58NNh4se5ub-2L3#^Xfu+#~]uaFhw&!e1sz3AmJDC(1r^qKK@rm!X7kl7UIWC&([fJKcCz%ge&O#a.RgV(@%:*M+/kye?9*-dvMI3+%QPV1-Ba3=E#Jp)$L_$oyUyLmKeL==IxbFrFDfTzF-2+2NVmCx&rf9vSIbcxWWc-i6E+hL3X:8c~0rX=tvuryR%lo/o52fSLb:0IW"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block007
