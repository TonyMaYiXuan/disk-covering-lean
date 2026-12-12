module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block026
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000jsXAwv~kj_4YahwwJ&DvOlG=3Jnqi@3$ue$;9sH;Fr7FwF-1DgQ?_6Y[y-ZB[0SJPJ0TT7$45_gl2lc0l?zqZNwDlx@d5^Cj:AJzu#Z&W6IDRVwNhH@RUtb7YR.nSORt4h:(F&$=8w$f/T_F%)$_g9g[2K)i0g~:y56N=wvkzCUDkZgwWqVKYz*r~in[4Gj.O$HtUuQT]ng2n.#d4RU8cIai%zYTJF6R4:a.nssAYWS;@a-VSP=RB46CW^KI&,_x^M~6q%C38zF3w]HZ9wzjfUzR.+@43PM/d@r,oS;&DKuKeU,rJW%D^2oo.;6gQiE::3z0uT3wy!QD?)*S^5&-kNc$p0@iLkx.%EdkSS?bw%VYM*03w1t@.kd13ED60*dKu"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block026
