module

public import DiskCovering.N26.Lower.B16.Caps.Windows

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census Ring.Residual.B16Ring DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

def adjacentLabels (fs : Ring.Residual.B16Ring.Metric.Faces) (i : Center) := Finset.univ.filter fun j : Center =>
  decide (i≠j) && fs.any (fun t => decide (i∈t ∧ j∈t))

def fullDegrees (fs : Ring.Residual.B16Ring.Metric.Faces) : Bool :=
  !(fs.toFinset.card==34 && fs.all (fun t => decide (t.card=3))) ||
    (List.finRange 10).all fun i => decide (4≤(adjacentLabels fs (centerLabel i)).card)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)
  (cut : Fin A.rim.size) (cap : R≤workingUpper)

private theorem splitLabel (v : Center) :
    (∃ i : Anchor,v=modCenter i.val) ∨ ∃ i : Label,v=centerLabel i := by
  by_cases h : v.val<16
  · exact Or.inl ⟨⟨v.val,h⟩,Fin.ext (Nat.mod_eq_of_lt v.isLt).symm⟩
  · refine Or.inr ⟨⟨v.val-16,by have := v.isLt; omega⟩,Fin.ext ?_⟩
    change v.val=16+(v.val-16); omega

include full in
theorem label_injective {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root) :
    Function.Injective T.label := by
  let L := T.label
  have deep (i : Label) : L (centerLabel i)∈interiorSites D.center := by
    rw [←full,←onto]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have off (a : Anchor) (i : Label) : L (modCenter a.val)≠L (centerLabel i) := by
    rw [show L (modCenter a.val)=_ from T.outer a]
    intro h; exact mem_interiorSites.mp (deep i) (h ▸ D.boundary.owner_boundary _)
  change Function.Injective L
  intro i j eq
  rcases splitLabel i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases splitLabel j with ⟨b,rfl⟩|⟨b,rfl⟩
  · change T.label _=T.label _ at eq
    rw [T.outer,T.outer] at eq
    exact congrArg (fun x : Anchor => modCenter x.val) (T.arc.injective (D.boundary.owner_injective eq))
  · exact (off a b eq).elim
  · exact (off b a eq.symm).elim
  · exact congrArg centerLabel (inj eq)

include hm hb full in
/-- The complete 34-triple table of one labelled physical chart gives both
the original face set and the exact original neighbors of every interior site. -/
theorem full_links {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root)
    (count : fs.toFinset.card=34) (shapes : ∀t∈fs,t.card=3) :
    Function.Injective T.label ∧
    fs.toFinset.image (Finset.image T.label)=voronoiFaces D.center ∧
    ∀i : Label,(adjacentLabels fs (centerLabel i)).image T.label =
      neighbors D.center (T.label (centerLabel i)) := by
  let L := T.label
  have injective : Function.Injective L := label_injective D A full T inj onto
  have sub : fs.toFinset.image (Finset.image L) ⊆ voronoiFaces D.center := by
    intro f h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    have mem := List.mem_toFinset.mp ht
    obtain ⟨g,inc⟩ := T.faces t mem
    have h₂ : t.card=3 := shapes t mem
    have h₃ := ((mem_voronoiFaces_iff D.center g.val).mp g.prop).1
    have eq : t.image L=g.val := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.image_subset_iff.mpr inc
      · rw [Finset.card_image_of_injective _ injective,h₂,h₃]
    rw [eq]; exact g.prop
  have all : fs.toFinset.image (Finset.image L)=voronoiFaces D.center := by
    have countGeo := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
    change (voronoiFaces D.center).card+D.B+2=2*D.m at countGeo
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_image_of_injective _ (Finset.image_injective injective),count]
    omega
  refine ⟨injective,all,?_⟩
  intro i
  let z := centerLabel i
  apply Finset.Subset.antisymm
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hj).2
    obtain ⟨t,mem,both⟩ := List.any_eq_true.mp ht
    have h := of_decide_eq_true both
    obtain ⟨g,inc⟩ := T.faces t mem
    exact mem_neighbors.mpr ⟨fun e => of_decide_eq_true hn (injective e), g.witness,
      g.witness_mem D.normalizedCover.no_three_collinear _ (inc _ h.1),
      g.witness_mem D.normalizedCover.no_three_collinear _ (inc _ h.2)⟩
  · intro u hu
    have adj := mem_neighbors.mp hu
    obtain ⟨g,zi,ui⟩ := (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.actualLink_edge_has_face D.boundary) D.normalizedCover D.rho_half _ _ adj
    rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_vertices] at zi ui
    have hit : g.val∈fs.toFinset.image (Finset.image L) := by
      rw [all]
      exact g.prop
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp hit
    rw [←eq] at zi ui
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp zi
    have xz : x=z := injective ex
    subst x
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ui
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (fun e => adj.1 (congrArg L e)),List.any_eq_true.mpr
        ⟨t,List.mem_toFinset.mp ht,decide_eq_true ⟨hx,hy⟩⟩⟩⟩,rfl⟩


include hm hb full in
theorem full_incidence {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root) :
    fullDegrees fs=true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases complete : fs.toFinset.card==34 && fs.all (fun t => decide (t.card=3))
  · right
    obtain ⟨count,shapes⟩ := Bool.and_eq_true_iff.mp complete
    have H := full_links D A hm hb full T inj onto (beq_iff_eq.mp count)
      (fun t mem => of_decide_eq_true (List.all_eq_true.mp shapes t mem))
    apply List.all_eq_true.mpr
    intro i _
    have deep : T.label (centerLabel i)∈interiorSites D.center := by
      rw [←full,←onto]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have card := congrArg Finset.card (H.2.2 i)
    rw [Finset.card_image_of_injective _ H.1] at card
    apply decide_eq_true
    rw [card]
    exact interior_degree_at_least_four D.normalizedCover D.prepared.private_points _ (mem_interiorSites.mp deep)
  · left
    rw [Bool.eq_false_of_not_eq_true complete]
    rfl

include hm hb full cap in
theorem necessary (ten : (originalBlock A.root).card=10) (size : A.rim.size=8 ∨ A.rim.size=9) :
    let fs := network (fan D hb A full cut) (centralCode D A hb cut)
    Ring.Residual.B16Ring.Metric.consistent fs=true ∧ fullDegrees fs=true := by
  have small : A.rim.size≤10 := by rcases size with h|h <;> omega
  obtain ⟨T,lab⟩ := realization D A hb full cut cap hm small
  refine ⟨Ring.Residual.B16Ring.Metric.actual_consistent T cap,full_incidence D A hm hb full T ?_ ?_⟩
  · rw [lab]
    rcases size with h|h
    · exact (eight_faces_complete D A hb cut h ten).1
    · exact (K9.Prices.Residual.B16NinePrices.nine_faces_complete D A hb cut h ten).1
  · rw [lab]
    rcases size with h|h
    · exact (eight_faces_complete D A hb cut h ten).2.1
    · exact (K9.Prices.Residual.B16NinePrices.nine_faces_complete D A hb cut h ten).2.1

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps.Fans
