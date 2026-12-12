module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part02
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part03
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.Part00
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.Part01
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.Part02
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.Part03
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part00
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part01
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part02
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.Part03

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapExit
open Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators

private theorem ten_models : ∀m : Fin 1976,rowTen m=true:=by
  intro m
  rw [← DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast.rowTenFast_eq]
  by_cases h0 : m.val < 494
  · simpa using DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen0.shard ⟨m.val, h0⟩
  · by_cases h1 : m.val < 988
    · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen1.shard ⟨m.val - 494, by omega⟩ using 2; ext; dsimp; omega
    · by_cases h2 : m.val < 1482
      · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen2.shard ⟨m.val - 988, by omega⟩ using 2; ext; dsimp; omega
      · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.TenChecks.MarkedCapTen3.shard ⟨m.val - 1482, by omega⟩ using 2; ext; dsimp; omega

private theorem eleven_models : ∀m : Fin 664,rowEleven m=true:=by
  intro m
  rw [← DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast.rowElevenFast_eq]
  by_cases h0 : m.val < 166
  · simpa using DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven0.shard ⟨m.val, h0⟩
  · by_cases h1 : m.val < 332
    · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven1.shard ⟨m.val - 166, by omega⟩ using 2; ext; dsimp; omega
    · by_cases h2 : m.val < 498
      · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven2.shard ⟨m.val - 332, by omega⟩ using 2; ext; dsimp; omega
      · convert DiskCovering.N30.Lower.B17.MarkedEars.Caps.ElevenChecks.MarkedCapEleven3.shard ⟨m.val - 498, by omega⟩ using 2; ext; dsimp; omega

noncomputable section
variable {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=k) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem normalize (ear : ears D=1)
    (bound : ∀j,B18.Planar.B18Actual.RunGeometry.steps M P whole j≤2) :
    ∃q : Motion k,∃w : Code k,Synchronized M P hk q whole w ∧ w.ear=some (0,0) ∧
      (∀j,advance w j≤2) ∧ advance w 0=2 ∧ canonical w=true:=by
  obtain ⟨q,w,tag,sync,_,_⟩:=Ears.EarOrigin.physical M P hk hm hb whole ear
  have small (j : Fin k) : advance w j≤2:=(sync.steps j).trans_le (bound _)
  have at0 : advance w 0=2:=by have fit:=(sync.location 0 0 tag).1;have hi:=small 0;simp only [Fin.val_zero,zero_add] at fit;omega
  by_cases dir:spelling w≤spelling (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect w)
  · exact ⟨q,w,sync,tag,small,at0,decide_eq_true dir⟩
  · let v:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect w
    have rev:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.original M P hk hm hb whole ear q w tag sync at0
    have invol:spelling (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect v)=spelling w:=by
      apply congrArg List.ofFn
      funext j
      simp only [v,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect,advance,neg_neg]
    have canon:canonical v=true:=decide_eq_true (invol.symm ▸ le_of_lt (lt_of_not_ge dir))
    exact ⟨_,v,rev.1,rfl,(fun j=>small (-j)),by simpa [v,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect,advance] using at0,canon⟩

include hm hb whole in
theorem ten (hk:P.size=10) (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P)
    (ear:ears D=1) {m:Fin 1976} {p:Whole.Ten.TenContours.Frame} {initial:Code 10}
    (A:Whole.Ten.TenLowMount.Installation M P hk three hb whole m p initial)
    (bound:∀j,advance initial j≤2) (caps:(shellCaps 10 (Unmarked.ZeroTaxAtlas.ten m)).Nonempty) : False:=by
  have small (j : Fin P.size):B18.Planar.B18Actual.RunGeometry.steps M P whole j≤2:=by
    let i:=(rimOrder hk (Whole.Ten.TenLowMount.motion p)).symm j
    have ij:receiver hk (Whole.Ten.TenLowMount.motion p) i=j:=by rw [←order_apply];exact (rimOrder hk _).apply_symm_apply j
    rw [←ij,←A.word.steps];exact bound _
  obtain ⟨q,w,sync,tag,wide,two,normal⟩:=normalize M P hk hm hb whole ear small
  exact DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField.closed M P hk hm hb whole _ (Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A)
    (Or.inl rfl) S ear A.low Certificates.Ten.All.Ear10AllBank.bank Certificates.Ten.Tips.Ear10TipsBank.bank Certificates.Ten.Complete.Ear10CompleteBank.prices
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.ten_words.2 DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.ten.2 (ten_atlas m) caps w q sync tag wide two normal (ten_models m)

include hm hb whole in
theorem eleven (hk:P.size=11) (two:(deepSites M.diagram.center).card=2) (S:Classification.OriginalShape.Shape M P)
    (ear:ears D=1) (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p:Whole.Eleven.ElevenCatalog.Placement) (lim:p.model.val<664) (placed:Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (bound:∀j,B18.Planar.B18Actual.RunGeometry.steps M P whole j≤2)
    (caps:(shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)).Nonempty) : False:=by
  obtain ⟨q,w,sync,tag,wide,tw,normal⟩:=normalize M P hk hm hb whole ear bound
  exact DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField.closed M P hk hm hb whole _ (Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed)
    (Or.inr rfl) S ear low Certificates.Eleven.All.Ear11AllBank.bank Certificates.Eleven.Tips.Ear11TipsBank.bank Certificates.Eleven.Complete.Ear11CompleteBank.prices
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.eleven_words.2 DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.eleven.2 (eleven_atlas _) caps w q sync tag wide tw normal (eleven_models _)

end
end DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapExit
