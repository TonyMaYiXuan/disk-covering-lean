module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block025
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001OalM@zmHQ5;iy.mNluP8srP36L!95437hdf?L?*3Z;x4j??&O8kkw@4:b42KSL[:.BIfxs2-UUz8]lned&aG]Z;(x^(z_3fSGtYt0HM8gJvXWQ#[LFQ,hr%4&CQNHYO,6KR$cRX&JJ%Q3(eyyxx75uH,c+Q=26?h,^cj!RkJYNw)q:m=soDces0gU4cMCCy5[(jS4)&pGjp#uu9_AG*W_$Vj+:(u6LbZ-ZglsA%@8#3bY7wjd),-Ne9kv0z9!?NOx$qqdy579!^s4JEkLWipq;J#b1!f(r;/$L+t]c_,!v_M[Wxx(5H$AaIeT#_J+^tJ+M7iz-G*5$QIgMW+efxJi[xL[;Q)cMvN_J#l@D7Sk^/vsqP;j8UelRLX-[Hg01"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block025
