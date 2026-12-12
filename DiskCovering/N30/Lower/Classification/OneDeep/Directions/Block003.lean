module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block003
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*2mt^s4h-+oXA%$(0C6KlKL7v#qD8-JSlO/=E+(P7-~E?THfG1Ofs_U4hBqrCm~re@U:vZFdBVQf%v$aN#-by*ZLKsG2C-ToTDWmvDy$[8so9kpqzqEKg26-O)kO9heUohInoI;z[6*(S1d6Imk,sSZMNOk14t^Lw9^]*45NIZ3C4Yl39rsZEm%:BmUY!qSc*8ux+)VGORx[0J;2eAN0y$#bMB*!Q1A8sOjkcERHUe8a)Te7cMIELv,d26HpxKIyBV:3o]fivO))7Mvzp.PJ[(l25,_&/0NvE,?O[ckB(s#JLvDg~zheb/NoT#pFaPhe4[TgKPvDfC);q4p;ReK0M#pPJ?uk:fbzW5)p@.Vg7/);OR1?O"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block003
