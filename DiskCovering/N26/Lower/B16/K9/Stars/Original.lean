module

public import DiskCovering.N26.Lower.B16.K9.Stars.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform Ring.Residual.B16Ring Caps.Residual.B16Caps.Fans
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Candidate
open scoped Classical

def System.matches (s : System) (fs : Ring.Residual.B16Ring.Metric.Faces) :=
  s.faces.all fun f => decide (f∈fs)

def available (core : Nat) (fan : List (List Nat)) : Bool :=
  let fs := network fan core
  systems.any fun s => s.matches fs

def availableAt (index core : Nat) (fan : List (List Nat)) : Bool :=
  match systems.toArray[index]? with
  | none => false
  | some s => s.matches (network fan core)

def systemsArr : Array System := systems.toArray

def availableAtFast (index core : Nat) (fan : List (List Nat)) : Bool :=
  match systemsArr[index]? with
  | none => false
  | some s => s.matches (network fan core)

@[csimp] theorem availableAt_eq_fast : @availableAt = @availableAtFast := rfl

theorem at_implies {index core : Nat} {fan : List (List Nat)}
    (hit : availableAt index core fan=true) : available core fan=true := by
  cases h : systems.toArray[index]? with
  | none => simp [availableAt,h] at hit
  | some s =>
    have mem : s∈systems := by
      have arr : s∈systems.toArray := Array.mem_of_getElem? h
      simpa using arr
    exact List.any_eq_true.mpr ⟨s,mem,by simpa only [availableAt,h] using hit⟩

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cap : R≤workingUpper)
    (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)
    (nine : A.rim.size=9) (ten : (originalBlock A.root).card=10)

include hm cap nine ten in
/-- A matching subset of actual triples suffices for projection constraints.
Whenever a selected price uses a complete star, its own verified row requires
34 true faces and the full link theorem identifies every neighbor. -/
theorem absent : ∀s∈systems, ¬∀f∈s.faces,
    f∈network (fan D hb A full cut) (centralCode D A hb cut) := by
  intro s mem subset
  have small : A.rim.size≤10 := by omega
  obtain ⟨V,lab⟩ := realization D A hb full cut cap hm small
  let T : RealizationOf D s.faces :=
    ⟨V.arc,V.forward,V.label,V.outer,fun f h => V.faces f (subset f h)⟩
  obtain ⟨inj,onto,_⟩ := Prices.Residual.B16NinePrices.nine_faces_complete D A hb cut nine ten
  have l : T.label=label D A hb cut := lab
  apply excludes s T A hm hb full cap _ _ (certified mem)
  · rw [l]; exact inj
  · rw [l]; exact onto

include hm cap nine ten in
theorem actual_absent : available (centralCode D A hb cut) (fan D hb A full cut)≠true := by
  intro hit
  obtain ⟨s,mem,all⟩ := List.any_eq_true.mp hit
  apply absent D A hm hb cap full cut nine ten s mem
  exact fun f h => of_decide_eq_true (List.all_eq_true.mp all f h)

include hm cap nine ten in
theorem chart : ∀s∈systems, s.fan=fan D hb A full cut →
    s.core≠centralCode D A hb cut := by
  intro s mem fanEqual coreEqual
  have val := certified mem
  have sub := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp val).1).1
  apply absent D A hm hb cap full cut nine ten s mem
  intro f hf
  rw [←fanEqual,←coreEqual]
  exact List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hf))

end
end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
