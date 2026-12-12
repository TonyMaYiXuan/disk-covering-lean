module

public import DiskCovering.N28.Lower.Classification.RimSpan
public import DiskCovering.N28.Lower.Classification.PatchDegrees
public import DiskCovering.N28.Lower.Classification.PatchBits
public import DiskCovering.N28.Lower.B16.LowDegree.PaidPorts
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenCeiling
public import DiskCovering.N28.Lower.B16.LowDegree.SinglePaid

import DiskCovering.N28.Lower.Classification.ShortSpans

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore
open Root (upperRadius)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
open scoped Classical

abbrev Vertex := Fin 12
abbrev Face := Finset Vertex
abbrev Edge := Finset Vertex

theorem count16 {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {size : Nat}
    (T : DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart A size) (h16 : C.count=16) (Q : originalBlock A.root=Geometry.Rod.TwoLayerBoundaryCount.interiorSites d) :
    T.patch.card+A.rim.size=22 := by
  have c:=T.count
  have i:=Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16,←Q] at i
  omega

def shell (i : Fin 11) : Vertex := i.castLE (by decide)
def shortSide (f : Face) := decide (∀ i j : Fin 11,shell i∈f → shell j∈f → i.val<j.val →
  j.val-i.val≤4 ∨ 11+i.val-j.val≤4)
def shortFace (f : Face) := decide (∀ i j l : Fin 11,shell i∈f → shell j∈f → shell l∈f →
  i.val<j.val → j.val<l.val → 7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤11+i.val-l.val)

@[no_expose] def shortSideCached (f : Face) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.side shell f
@[no_expose] def shortFaceCached (f : Face) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.face shell f

@[csimp] theorem shortSide_eq_cached : shortSide = shortSideCached := by
  funext f
  unfold shortSide shortSideCached
  rw [DiskCovering.N28.Lower.Classification.ShortSpans.side_eq, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h i j hi hj hlt
    have := h i j hi hj hlt
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  · intro h i j hi hj hlt
    have := h i j hi hj hlt
    have hi' := i.isLt
    have hj' := j.isLt
    omega

@[csimp] theorem shortFace_eq_cached : shortFace = shortFaceCached := by
  funext f
  unfold shortFace shortFaceCached
  rw [DiskCovering.N28.Lower.Classification.ShortSpans.face_eq]

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
section
variable {rev : Bool} (S : Reading 11 A.rim.size rev)
theorem side_of_face (h11 : A.rim.size=11) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (f : VoronoiFace d) {i j : Fin 11} (hi : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i∈f.val) (hj : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S j∈f.val) (lt : i.val<j.val) :
    j.val-i.val≤4 ∨ 11+i.val-j.val≤4 := by
  have bound:=side_gap S h11 hu hn f hi hj lt
  have hj':=j.isLt
  omega

theorem span_of_face (h11 : A.rim.size=11) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (f : VoronoiFace d) {i j l : Fin 11} (hi : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i∈f.val) (hj : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S j∈f.val)
    (hl : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S l∈f.val) (lt : i.val<j.val) (lt' : j.val<l.val) :
    7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤11+i.val-l.val := by
  exact span_gap S h11 hu hn f hi hj hl lt lt'

theorem original_spans {z : Fin 28} (D : deepSites d={z}) (h11 : A.rim.size=11)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (t : Face)
    (ht : t∈(DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch) : shortSide t=true ∧ shortFace t=true := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  have hp : T.push t∈faceSets d (originalBlock A.root):=(Finset.mem_filter.mp ht).2
  let f : VoronoiFace d:=⟨T.push t,(Finset.mem_filter.mp hp).1⟩
  have placed (i : Fin 11) (hi : shell i∈t) : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i∈f.val :=
    Finset.mem_map.mpr ⟨shell i,hi,by
      change (if h : i.val < 11 then DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val,h⟩ else z) = DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i
      exact dite_eq_left i.isLt⟩
  constructor
  · unfold shortSide
    exact decide_eq_true fun i j hi hj h => side_of_face S h11 hu hn f (placed i hi) (placed j hj) h
  · unfold shortFace
    exact decide_eq_true fun i j l hi hj hl ij jl => span_of_face S h11 hu hn f (placed i hi) (placed j hj) (placed l hl) ij jl

end
end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore
