module

public import DiskCovering.N26.Lower.B15.K9.Core.Blocks
meta import DiskCovering.N26.Lower.B15.K9.Core.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K9.Core.Residual.B15NineCore
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Dispatch.Residual.B15NineDispatch

private theorem sources : openFans.all (fun f => inputFans.contains f)=true := by native_decide

private def rotationsCovered (f : Fan) (rev : Bool) : Bool :=
  (List.finRange 9).all fun i => directedFans.contains ((oriented f rev).rotate i.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem directions : inputFans.all (fun f => decide (f.length=9) &&
    (rotationsCovered f false && rotationsCovered f true))=true := by decide +kernel

private theorem located {f : Fan} (hit : f∈openFans) (rev : Bool) (j : Nat) :
    ∃ s∈sheetList data, s.fan=(oriented f rev).rotate j := by
  have hs := List.contains_iff_mem.mp (List.all_eq_true.mp sources f hit)
  obtain ⟨sz,sides⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp directions f hs)
  have len : f.length=9 := of_decide_eq_true sz
  have size : (oriented f rev).length=9 := by cases rev <;> simp [oriented,len]
  have good : rotationsCovered f rev=true := by
    cases rev
    · exact (Bool.and_eq_true_iff.mp sides).1
    · exact (Bool.and_eq_true_iff.mp sides).2
  let i : Fin 9 := ⟨j%9,by omega⟩
  have named :=  List.contains_iff_mem.mp (List.all_eq_true.mp good i (List.mem_finRange _))
  change (oriented f rev).rotate (j%9)∈directedFans at named
  rw [←size,List.rotate_mod,←names_checked] at named
  exact List.mem_map.mp named

private theorem stored {s : Sheet} (mem : s∈sheetList data) : s.verified=true := by
  have ok := checked
  cases eq : Exact.Certificate.CompactStream.parse data (Exact.Certificate.CompactStream.readList readSheet) with
  | none => simp [verified,eq] at ok
  | some ss =>
    simp only [sheetList,eq,Option.getD_some] at mem
    simp only [verified,eq] at ok
    exact List.all_eq_true.mp ok s mem

/-- Every physical nine-shell filling is covered in the original site's indexing. -/
theorem excludes {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Classification.ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) (nine : A.rim.size=9)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center) : False := by
  obtain ⟨f,rev,j,hf,same⟩ := original_uncapped D A hm hb cap nine full
  obtain ⟨s,hs,fan⟩ := located hf rev j
  have ident : s.fan=Minimality.SignedFan.realFan D A hb full := fan.trans same.symm
  obtain ⟨w,c,_⟩ := fixed_checks D A hb full hm cap
  rw [nine,←ident] at w c
  have source := DiskCovering.N26.Lower.B15.Core.Residual.B15Core.actual_code D A hb hm full (by omega)
  rw [nine] at source
  obtain ⟨pl,flip,q,hq,fit⟩ := sheet_sound (stored hs) (Minimality.SignedFan.realMask D A hb)
    (startPin D A hb) source w c
  rw [ident] at fit
  rcases List.mem_append.mp hq with old | new
  · exact Minimality.SignedFan.excludes D A hb full hm (by omega) cap pl flip q old fit
  · exact RimLast.Residual.B15RimLast.MarkedPrices.absent D A hb full hm (by omega) cap pl flip new fit

end DiskCovering.N26.Lower.B15.K9.Core.Residual.B15NineCore
