module

public import DiskCovering.N26.Lower.B15.Core.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

def family9 : Fin 9 → Exact.Certificate.CompactStream.Payload := ![Block000.code, Block001.code, Block002.code, Block003.code, Block004.code, Block005.code, Block006.code, Block007.code, Block008.code]
theorem verified9 (i : Fin 9) : packedCheck 9 i (family9 i)=true := by
  fin_cases i
  · exact Block000.checked
  · exact Block001.checked
  · exact Block002.checked
  · exact Block003.checked
  · exact Block004.checked
  · exact Block005.checked
  · exact Block006.checked
  · exact Block007.checked
  · exact Block008.checked
def family10 : Fin 9 → Exact.Certificate.CompactStream.Payload := ![Block009.code, Block010.code, Block011.code, Block012.code, Block013.code, Block014.code, Block015.code, Block016.code, Block017.code]
theorem verified10 (i : Fin 9) : packedCheck 10 i (family10 i)=true := by
  fin_cases i
  · exact Block009.checked
  · exact Block010.checked
  · exact Block011.checked
  · exact Block012.checked
  · exact Block013.checked
  · exact Block014.checked
  · exact Block015.checked
  · exact Block016.checked
  · exact Block017.checked

def codes (k : Nat) := (List.finRange 9).flatMap fun i => decodedCodes (if k=9 then family9 i else family10 i)

theorem actual_code {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Classification.ActualCentral.Frame D.center D.rho D.boundary) (hb : D.B=15) (hm : D.m=26)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (size : A.rim.size=9 ∨ A.rim.size=10) : faceCode (original D A hb)∈codes A.rim.size := by
  have h := shape D A hb hm full (by omega)
  obtain ⟨i,mem⟩ := has_seed size h
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩
  apply packet_sound (by omega) h mem
  rcases size with nine|ten
  · simp only [nine]; exact verified9 i
  · simp only [ten,show ¬(10:Nat)=9 by decide,ite_false]; exact verified10 i

end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
