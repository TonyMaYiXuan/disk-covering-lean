module

public import DiskCovering.N26.Lower.B16.K9.Domain.Catalog
public import DiskCovering.N26.Lower.B16.K9.Radial.FourOriginal
public import DiskCovering.N26.Lower.B16.K9.Radial.SharedOriginal
public import DiskCovering.N26.Lower.Residual.MaxDegree
public import DiskCovering.N26.Lower.B16.CapWords.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring DiskCovering.N26.Lower.B16.K9.Residual.B16Nine Linked.Residual.B16NineLinked Linked.Blocks.Residual.B16NineLinked
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear Caps.Residual.B16Caps.Fans DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Minimality

def degree (m : Fin 512) := (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.spokeIndices m).card

def properties (w : List Nat) (m : Fin 512) : Prop :=
  5≤degree m ∧ degree m≤8 ∧ bypassFree m (address w) ∧
  (degree m≤5 → (Finset.univ.image (address w)).card≠9) ∧
  (degree m≤5 → (Finset.univ.image (address w)).card=8 → ∀i : Shell,
    address w i=address w (finRotate 9 i) →
    m.val.testBit ((finRotate 9).symm i).val=false → m.val.testBit (finRotate 9 i).val=false → False)

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9) (cap : R≤workingUpper)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (b : Fin A.rim.size)

variable {D} in
def roleAt : Fin 512 := neighborMask (actualFaces (recut A b) s9)

include hm cap ten in
theorem originals :
    centralCode D A hb b∈cores (roleAt A s9 b) ∧ properties (word D A hb b) (roleAt A s9 b) ∧
    (∀p∈Winding.Residual.B16NineWinding.packets,Winding.Residual.B16NineWinding.roleMatches (roleAt A s9 b) (address (word D A hb b)) p.role≠true) ∧
    (∀e∈Linked.Residual.B16NineLinked.charts, e.active (centralCode D A hb b) (address (word D A hb b)) (width (word D A hb b))≠true) ∧
    (Minimality.FanRefinements.capCount (fan D hb A full b)≥2 → degree (roleAt A s9 b)≠8) := by
  let G := recut A b
  let m := roleAt A s9 b
  have p : position G s9 hb=address (word D A hb b) := funext (actual_position A b s9 hb)
  have topology := (classified G s9 hm hb ten).1
  have codeEq : code (actualFaces G s9)=centralCode D A hb b := actual_core A b s9 hb
  rw [codeEq] at topology
  have deg : degree m=(neighbors D.center A.root.val).card := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.actual_degree G s9 ten full
  have five : 5≤degree m := Radial.Residual.B16NineRadial.four_chart D G cap hm hb s9 ten full
  have upper : degree m≤8 := by
    have card := Finset.card_le_univ (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.spokeIndices m)
    change degree m≤Fintype.card Shell at card
    rw [Fintype.card_fin] at card
    by_contra! high
    have eq : degree m=9 := by omega
    exact DiskCovering.N26.Lower.Residual.Star.max_degree_excludes D cap hm (Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩) (Or.inr ⟨hb,deg ▸ eq⟩)
  refine ⟨topology,⟨five,upper,?_,?_,?_⟩,?_,Linked.Residual.B16NineLinked.at_cut A b s9 hb cap hm ten full,?_⟩
  · rw [←p]
    exact actual_bypass_free G s9 hm hb ten cap
  · rw [←p]
    exact Radial.Residual.B16NineRadial.chart D G cap hm hb s9 ten full
  · rw [←p]
    intro low eight i same left right
    exact Radial.Residual.B16NineRadial.shared_chart D G cap hm hb s9 ten full i low eight same left right
  · rw [←p]
    exact Winding.Residual.B16NineWinding.necessary D G s9 cap hm hb ten
  · intro ears eight
    have deep : A.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    exact DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.excludes D cap hm hb (Caps.Residual.B16Caps.bounds D cap hm hb).2
      (ears.trans (cap_count_le_ears D hb A full b)) deep (Or.inr (deg ▸ eight))

end
end DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain
