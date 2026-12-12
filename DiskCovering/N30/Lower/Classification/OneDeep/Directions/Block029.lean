module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block029
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000vH.[9*#z[V0euzJUq&7@(Xq]NcH:wRRMi9YH2_RJFb@z([@foV?q?BmDx_c+Of&ucjPE~7H?0*R:h#G2eKf$#P0%v/o6N2M(.fuo$kFuh?1VK&FHlD=)HsZ67t.E&T*R?UFzP):DeqFTQ[FK,?*$2=QQ*Ld4KLrl%jYju?@$gbS=mObJzFfiS6wdC[?%&M0@4ZlxFhw5#XV#^Us.3n)]Bc?tHRUQB(vr9EVVst96wvt%hwnS@0FQgb.nS%]VSur3fI3~v7?@aRrT.)eSS!*U:7QoCd!h_=_Ohbrvvs8dwqt8e@^vl*r[fQGE$ERkfN&gC_jPP2ft(?kJ%?+@EFM(mSmnw6emo*iNT*]Yy-V&/Js%MJ)QuWXZI#E8-N=@0$N^%"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block029
