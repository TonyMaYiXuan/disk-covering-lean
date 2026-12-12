module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block010
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000egOagv~m)!4aBs+xi4kyOlEsOJl=X$2eX5d;9s&7FrhdzGESL$lgWO^[yaB7@w1Ae[ym,X$4F4gl9W^mr5+ElNw4fw@WKbbe#1mku#c4B6J.chxl&o^RUrESYQDcDN3VsI:(GT[=9A3i/vPO274#mug@o]%hwF;5dfusHwvt(DUKV[5#iy?WYzyl_ih9ifezG82tUwn8]pHDz:2!bUU8Z[vi$1NEH:(;$:a/C+sA+uV=L#[rm/Qjx45z8?J;d#DdX.TVq%L99zL/IiMlIK.jfLtQ.$8iSKA%)$r,qpt&E[(WftA1MW%BxNonD$;f2K$o:3zm-T49~%QfK=6nje0ZkN2el0qHCzdPUi$kSb~cw-G?+/CCKDt@$ec0]SrV0*dNv"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block010
