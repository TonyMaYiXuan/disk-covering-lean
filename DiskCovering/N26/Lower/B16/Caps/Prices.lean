module

public import DiskCovering.N26.Lower.B16.Caps.Realization
public import DiskCovering.N26.Lower.B16.K9.Prices.Catalog
public import DiskCovering.N26.Lower.B16.K9.Greedy.Catalog
meta import DiskCovering.N26.Lower.B16.Caps.Realization
meta import DiskCovering.N26.Lower.B16.K9.Prices.Catalog
meta import DiskCovering.N26.Lower.B16.K9.Greedy.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral
open Ring.Residual.B16Ring Uniform.Residual.B16Uniform DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.Macro.Residual.B15Macro

/-- Original boundary labels skipped by positive SOO chords. The common
origin is the first true support attached to the same core labelling. -/
def tipMask (f : List (List Nat)) : Nat :=
  ((List.finRange f.length).map fun i =>
    let base := advanceBefore (f.map List.sum) i.val
    let r := f[i.val]
    ((List.finRange r.length).map fun j =>
      if r[j.val]=2 then 2^((base+advanceBefore r j.val+1)%16) else 0).sum).sum

def coversFaces (w : List Nat) (f : List (List Nat)) : Bool :=
  (K9.Prices.Residual.B16NinePrices.capFaces w (tipMask f)).all fun t => decide (t∈outerFaces f)

def ringTable (w : List Nat) : Bool := (refinements w).all (coversFaces w)

def cheap (e : K9.Greedy.Residual.B16NineGreedy.Entry) : Bool :=
  (refinements e.word).all fun f =>
    present e.price.base.packet (K9.Greedy.Residual.B16NineGreedy.net e.word e.needs (tipMask f))

def wordCatalog := ((K9.Prices.Residual.B16NinePrices.catalog.map K9.Prices.Residual.B16NinePrices.Entry.word) ++
  (K9.Greedy.Residual.B16NineGreedy.catalog.map K9.Greedy.Residual.B16NineGreedy.Entry.word)).eraseDups

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_words : wordCatalog.all ringTable=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked_prices : K9.Greedy.Residual.B16NineGreedy.catalog.all cheap=true := by native_decide

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (cut : Fin A.rim.size)
  (cap : R≤workingUpper) (hm : D.m=26)

include cap hm in
private theorem from_word {w : List Nat} (reg : w∈wordCatalog) (matchWord : w=word D A hb cut) :
    ∀ t∈K9.Prices.Residual.B16NinePrices.capFaces w (tipMask (fan D hb A full cut)),t∈outerFaces (fan D hb A full cut) := by
  have all := List.all_eq_true.mp checked_words w reg
  have mem := in_domain D hb cap hm A full cut
  rw [←matchWord] at mem
  have accepted := List.all_eq_true.mp all _ mem
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp accepted t ht)

include cap hm in
theorem explicit_prices (small : A.rim.size≤10) {e : K9.Prices.Residual.B16NinePrices.Entry} (mem : e∈K9.Prices.Residual.B16NinePrices.catalog)
    (same : e.word=word D A hb cut) (charged : tipMask (fan D hb A full cut)∈e.caps) :
    e.central≠centralCode D A hb cut := by
  intro eq
  have reg : e.word∈wordCatalog := by
    unfold wordCatalog
    simp only [List.mem_eraseDups,List.mem_append,List.mem_map]
    exact Or.inl ⟨e,mem,rfl⟩
  exact priced D A hb full cut cap hm small e (K9.Prices.Residual.B16NinePrices.accepted mem) _ charged eq same
    (from_word D A hb full cut cap hm reg same)

include cap hm full in
theorem greedy (small : A.rim.size≤10) {e : K9.Greedy.Residual.B16NineGreedy.Entry} (mem : e∈K9.Greedy.Residual.B16NineGreedy.catalog)
    (same : e.word=word D A hb cut) : e.supports (centralCode D A hb cut)≠true := by
  intro marked
  let f := fan D hb A full cut
  have valid : f∈refinements e.word := by rw [same]; exact in_domain D hb cap hm A full cut
  have all := List.all_eq_true.mp checked_prices e mem
  have activation := List.all_eq_true.mp all f valid
  have reg : e.word∈wordCatalog := by
    unfold wordCatalog
    simp only [List.mem_eraseDups,List.mem_append,List.mem_map]
    exact Or.inr ⟨e,mem,rfl⟩
  obtain ⟨T,_⟩ := realization D A hb full cut cap hm small
  apply K9.Greedy.Residual.B16NineGreedy.excluded (K9.Greedy.Residual.B16NineGreedy.accepted mem) marked activation T cap
  intro q hq
  rcases List.mem_append.mp hq with core|ring
  · exact List.mem_append_left _ (by simpa only [fan_sums D hb cap hm A full,←same] using core)
  · exact List.mem_append_right _ (from_word D A hb full cut cap hm reg same q ring)

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
