module

public import DiskCovering.N17.Lower.Classification.MixedConnectivity
public import DiskCovering.N17.Lower.Classification.ActiveRing
public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! Two cyclic projections of the original mixed BI-edge cycle.

The outer ring is the actual boundary ring after removing the proved
outer ears; the inner ring is the proved complete III boundary.  All
coordinates below are inverse *labels* of actual sites.  None is a
coordinate restriction on the points of the competing cover.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence
open scoped Classical

noncomputable section

namespace PreparedCover
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

structure OuterRingData where
  count : ℕ
  count_ge_three : 3 ≤ count
  site : Fin count → Fin 17
  site_injective : Function.Injective site
  outer : ∀ i,¬ G.InnerSite (site i)
  range : ∀ f : G.MixedFace,∀ b ∈ f.val.val,¬ G.InnerSite b → ∃ i,site i=b
  pair_adjacent : ∀ f : G.MixedFace,∀ i j,i≠j →
    site i∈f.val.val → site j∈f.val.val →
      finRotate count i=j ∨ finRotate count j=i
  edge_unique : ∀ i,∃! f : G.MixedFace,
    site i∈f.val.val ∧ site (finRotate count i)∈f.val.val

def ActiveOuterRing.toRingData (R : G.ActiveOuterRing) (hB : G.boundary.count=12) :
    G.OuterRingData where
  count := R.count
  count_ge_three := by have := R.count_ge_six; omega
  site := G.boundary.owner ∘ R.outer
  site_injective := R.owner_injective
  outer := by
    intro i hi
    exact hi ((G.boundary.owner_range _).mpr ⟨R.outer i,rfl⟩)
  range := by
    intro f b hb hout
    have hboundary : b ∈ unitBoundaryCells G.centers := by
      simpa only [InnerSite,not_not] using hout
    obtain ⟨a,ha⟩ := (G.boundary.owner_range b).mp hboundary
    obtain ⟨i,hi⟩ := R.mixed_face_outer_in_range hB f.val f.property.1 a
      (by simpa only [ha] using hb)
    exact ⟨i,by simp only [Function.comp_apply,hi,ha]⟩
  pair_adjacent := by
    intro f i j hij hi hj
    exact R.mixed_BB_are_neighbors hB f.val f.property.1 i j hij hi hj
  edge_unique := by
    intro i
    obtain ⟨f,⟨hi,hj,v,hv,hvin⟩,hunique⟩ := R.edge_unique_mixed_face hB i
    have houter : ¬ G.InnerSite (G.boundary.owner (R.outer i)) := by
      intro h
      exact h ((G.boundary.owner_range _).mpr ⟨R.outer i,rfl⟩)
    let mf : G.MixedFace := ⟨f,⟨v,hv,hvin⟩,
      ⟨G.boundary.owner (R.outer i),hi,houter⟩⟩
    refine ⟨mf,⟨hi,hj⟩,?_⟩
    intro g hg
    apply Subtype.ext
    exact hunique g.val ⟨hg.1,hg.2,g.property.1⟩

/-- A triangle cannot contain two different outer sites and two different
inner sites.  This is the only local step classification needed below. -/
theorem mixed_edge_coordinates_step (f : G.MixedFace) (e d : G.MixedEdge)
    (he : e∈G.mixedIncident f) (hd : d∈G.mixedIncident f) :
    e.val.1=d.val.1 ∨ e.val.2=d.val.2 := by
  by_contra h
  push Not at h
  have hm := (G.mem_mixedIncident f e).mp he
  have hn := (G.mem_mixedIncident f d).mp hd
  have hev : e.val.1≠e.val.2 := G.mixed_edge_ne e
  have hdv : d.val.1≠d.val.2 := G.mixed_edge_ne d
  have hew : e.val.1≠d.val.2 := by
    intro heq
    exact e.property.1 (heq.symm ▸ d.property.2.1)
  have hdw : d.val.1≠e.val.2 := by
    intro heq
    exact d.property.1 (heq.symm ▸ e.property.2.1)
  have hsub : ({e.val.1,d.val.1,e.val.2,d.val.2} : Finset (Fin 17)) ⊆ f.val.val := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> tauto
  have hc := Finset.card_le_card hsub
  rw [f.val.card] at hc
  simp only [Finset.card_insert_of_notMem,Finset.mem_insert,Finset.mem_singleton,
    Finset.card_singleton,h.1,h.2,hev,hdv,hew,hdw,
    not_false_eq_true,false_or] at hc
  omega

theorem face_eq_three (f : G.Face) (a b c : Fin 17)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : a∈f.val) (hb : b∈f.val) (hc : c∈f.val) : f.val={a,b,c} := by
  have hsub : ({a,b,c} : Finset (Fin 17)) ⊆ f.val := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [f.card]
  simp [hab,hac,hbc]

theorem mixed_not_two_each (f : G.MixedFace) (b c v w : Fin 17)
    (hb : ¬G.InnerSite b) (hc : ¬G.InnerSite c)
    (hv : G.InnerSite v) (hw : G.InnerSite w)
    (hbc : b≠c) (hvw : v≠w)
    (hbf : b∈f.val.val) (hcf : c∈f.val.val)
    (hvf : v∈f.val.val) (hwf : w∈f.val.val) : False := by
  let e : G.MixedEdge := ⟨(b,v),hb,hv,G.mixed_face_pair_adj f.val hbf hvf hb hv⟩
  let d : G.MixedEdge := ⟨(c,w),hc,hw,G.mixed_face_pair_adj f.val hcf hwf hc hw⟩
  have h := G.mixed_edge_coordinates_step f e d
    ((G.mem_mixedIncident f e).mpr ⟨hbf,hvf⟩)
    ((G.mem_mixedIncident f d).mpr ⟨hcf,hwf⟩)
  exact h.elim hbc hvw

theorem mixed_outer_pair_unique (f : G.MixedFace) (a b c d : Fin 17)
    (ha : ¬G.InnerSite a) (hb : ¬G.InnerSite b)
    (hc : ¬G.InnerSite c) (hd : ¬G.InnerSite d)
    (hab : a≠b) (hcd : c≠d)
    (haf : a∈f.val.val) (hbf : b∈f.val.val)
    (hcf : c∈f.val.val) (hdf : d∈f.val.val) : s(a,b)=s(c,d) := by
  obtain ⟨v,hvf,hvin⟩ := f.property.1
  have hav : a≠v := by rintro rfl; exact ha hvin
  have hbv : b≠v := by rintro rfl; exact hb hvin
  have hs := G.face_eq_three f.val a b v hab hav hbv haf hbf hvf
  have hcases (x : Fin 17) (hx : ¬G.InnerSite x) (hxf : x∈f.val.val) : x=a ∨ x=b := by
    rw [hs] at hxf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxf
    rcases hxf with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hx (h.symm ▸ hvin))
  rcases hcases c hc hcf with rfl | rfl <;>
    rcases hcases d hd hdf with rfl | rfl
  · exact False.elim (hcd rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hcd rfl)

theorem mixed_inner_pair_unique (f : G.MixedFace) (a b c d : Fin 17)
    (ha : G.InnerSite a) (hb : G.InnerSite b)
    (hc : G.InnerSite c) (hd : G.InnerSite d)
    (hab : a≠b) (hcd : c≠d)
    (haf : a∈f.val.val) (hbf : b∈f.val.val)
    (hcf : c∈f.val.val) (hdf : d∈f.val.val) : s(a,b)=s(c,d) := by
  obtain ⟨v,hvf,hvout⟩ := f.property.2
  have hav : a≠v := by rintro rfl; exact hvout ha
  have hbv : b≠v := by rintro rfl; exact hvout hb
  have hs := G.face_eq_three f.val a b v hab hav hbv haf hbf hvf
  have hcases (x : Fin 17) (hx : G.InnerSite x) (hxf : x∈f.val.val) : x=a ∨ x=b := by
    rw [hs] at hxf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxf
    rcases hxf with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hvout (h ▸ hx))
  rcases hcases c hc hcf with rfl | rfl <;>
    rcases hcases d hd hdf with rfl | rfl
  · exact False.elim (hcd rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hcd rfl)

theorem OuterRingData.faces_unique (R : G.OuterRingData) (f g : G.MixedFace)
    (i j : Fin R.count) (hij : i≠j)
    (hif : R.site i∈f.val.val) (hjf : R.site j∈f.val.val)
    (hig : R.site i∈g.val.val) (hjg : R.site j∈g.val.val) : f=g := by
  rcases R.pair_adjacent f i j hij hif hjf with h | h
  · have hu := R.edge_unique i
    exact hu.unique ⟨hif,by simpa only [h] using hjf⟩
      ⟨hig,by simpa only [h] using hjg⟩
  · have hu := R.edge_unique j
    exact hu.unique ⟨hjf,by simpa only [h] using hif⟩
      ⟨hjg,by simpa only [h] using hig⟩

end PreparedCover

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)
  (R : G.OuterRingData)

private theorem edge_outer_exists (_S : SupportedCycle G) (R : G.OuterRingData)
    (e : G.MixedEdge) : ∃ i,R.site i=e.val.1 := by
  obtain ⟨f,hb,hv⟩ := G.adjacent_pair_face_exists e.property.2.2
  let mf : G.MixedFace := ⟨f,⟨e.val.2,hv,e.property.2.1⟩,
    ⟨e.val.1,hb,e.property.1⟩⟩
  exact R.range mf e.val.1 hb e.property.1

@[no_expose] def edgeOuter (e : G.MixedEdge) : Fin R.count :=
  Classical.choose (S.edge_outer_exists R e)

def edgeInner (e : G.MixedEdge) : Fin S.cycle.length :=
  Classical.choose (S.all_inner_sites e.val.2 e.property.2.1)

theorem edgeOuter_spec (e : G.MixedEdge) : R.site (S.edgeOuter R e)=e.val.1 :=
  Classical.choose_spec (S.edge_outer_exists R e)

theorem edgeInner_spec (e : G.MixedEdge) : S.cycle.vertex (S.edgeInner e)=e.val.2 :=
  Classical.choose_spec (S.all_inner_sites e.val.2 e.property.2.1)

theorem edge_coordinates_injective : Function.Injective
    (fun e : G.MixedEdge => (S.edgeOuter R e,S.edgeInner e)) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext
  · exact (S.edgeOuter_spec R e).symm.trans
      ((congrArg R.site (congrArg Prod.fst h)).trans (S.edgeOuter_spec R d))
  · exact (S.edgeInner_spec e).symm.trans
      ((congrArg S.cycle.vertex (congrArg Prod.snd h)).trans (S.edgeInner_spec d))

def edgeCycle : Enumeration G.mixedSystem.transpose.graph :=
  Classical.choice (G.mixedSystem.edge_enumeration S.mixedGraph_connected)

def outerWord : Fin S.edgeCycle.length → Fin R.count :=
  fun i => S.edgeOuter R (S.edgeCycle.vertex i)

def innerWord : Fin S.edgeCycle.length → Fin S.cycle.length :=
  fun i => S.edgeInner (S.edgeCycle.vertex i)

def walkFace (i : Fin S.edgeCycle.length) : G.MixedFace :=
  G.mixedSystem.transitionFace S.edgeCycle i

theorem walkFace_bijective : Function.Bijective S.walkFace :=
  ⟨G.mixedSystem.transitionFace_injective S.edgeCycle,
    G.mixedSystem.transitionFace_surjective S.edgeCycle⟩

theorem walkFace_members (i : Fin S.edgeCycle.length) :
    R.site (S.outerWord R i)∈(S.walkFace i).val.val ∧
    S.cycle.vertex (S.innerWord i)∈(S.walkFace i).val.val ∧
    R.site (S.outerWord R (finRotate S.edgeCycle.length i))∈(S.walkFace i).val.val ∧
    S.cycle.vertex (S.innerWord (finRotate S.edgeCycle.length i))∈(S.walkFace i).val.val := by
  have h := G.mixedSystem.transitionFace_incident S.edgeCycle i
  have h₀ := (G.mem_mixedIncident (S.walkFace i) _).mp h.1
  have h₁ := (G.mem_mixedIncident (S.walkFace i) _).mp h.2
  simpa only [outerWord,innerWord,S.edgeOuter_spec,S.edgeInner_spec] using
    And.intro h₀.1 (And.intro h₀.2 h₁)

theorem walk_coordinates_distinct (i : Fin S.edgeCycle.length) :
    (S.outerWord R i,S.innerWord i) ≠
      (S.outerWord R (finRotate S.edgeCycle.length i),
        S.innerWord (finRotate S.edgeCycle.length i)) := by
  intro h
  exact G.mixedSystem.transition_vertices_ne S.edgeCycle i
    (S.edge_coordinates_injective R h)

/-- Every step advances precisely one of the two rings, without assuming
a choice of orientation for the enumeration returned by the graph lemma. -/
theorem walk_step (i : Fin S.edgeCycle.length) :
    (S.innerWord (finRotate S.edgeCycle.length i)=S.innerWord i ∧
      (S.outerWord R (finRotate S.edgeCycle.length i)=finRotate R.count (S.outerWord R i) ∨
       S.outerWord R i=finRotate R.count (S.outerWord R (finRotate S.edgeCycle.length i)))) ∨
    (S.outerWord R (finRotate S.edgeCycle.length i)=S.outerWord R i ∧
      (S.innerWord (finRotate S.edgeCycle.length i)=finRotate S.cycle.length (S.innerWord i) ∨
       S.innerWord i=finRotate S.cycle.length (S.innerWord (finRotate S.edgeCycle.length i)))) := by
  have hi := G.mixedSystem.transitionFace_incident S.edgeCycle i
  have hlocal := G.mixed_edge_coordinates_step (S.walkFace i)
    (S.edgeCycle.vertex i) (S.edgeCycle.vertex (finRotate S.edgeCycle.length i)) hi.1 hi.2
  have hm := S.walkFace_members R i
  have hn := S.walk_coordinates_distinct R i
  rcases hlocal with houter | hinner
  · have ho : S.outerWord R (finRotate S.edgeCycle.length i)=S.outerWord R i := by
      apply R.site_injective
      simpa only [outerWord,S.edgeOuter_spec] using houter.symm
    have hiNe : S.innerWord i≠S.innerWord (finRotate S.edgeCycle.length i) := by
      intro h
      exact hn (Prod.ext ho.symm h)
    have hsiteNe := S.cycle.vertex_injective.ne hiNe
    obtain ⟨j,hface,hpair⟩ := S.outer_face_inner_edge_is_support (S.walkFace i).val
      (G.mixedFace_not_inner (S.walkFace i))
      (S.cycle.vertex (S.innerWord i))
      (S.cycle.vertex (S.innerWord (finRotate S.edgeCycle.length i)))
      (S.vertex_inner _) (S.vertex_inner _) hsiteNe hm.2.1 hm.2.2.2
    have hp : s(S.innerWord i,S.innerWord (finRotate S.edgeCycle.length i)) =
        s(j,finRotate S.cycle.length j) := by
      rcases Sym2.eq_iff.mp hpair with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · exact Sym2.eq_iff.mpr (Or.inl
          ⟨S.cycle.vertex_injective h₀,S.cycle.vertex_injective h₁⟩)
      · exact Sym2.eq_iff.mpr (Or.inr
          ⟨S.cycle.vertex_injective h₀,S.cycle.vertex_injective h₁⟩)
    refine Or.inr ⟨ho,?_⟩
    rcases Sym2.eq_iff.mp hp with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact Or.inl (by rw [h₀,h₁])
    · exact Or.inr (by rw [h₀,h₁])
  · have hv : S.innerWord (finRotate S.edgeCycle.length i)=S.innerWord i := by
      apply S.cycle.vertex_injective
      simpa only [innerWord,S.edgeInner_spec] using hinner.symm
    have hbNe : S.outerWord R i≠S.outerWord R (finRotate S.edgeCycle.length i) := by
      intro h
      exact hn (Prod.ext h hv.symm)
    have hb := R.pair_adjacent (S.walkFace i) _ _ hbNe hm.1 hm.2.2.1
    exact Or.inl ⟨hv,by rcases hb with h | h; exact Or.inl h.symm; exact Or.inr h.symm⟩

theorem outer_projection_step (i : Fin S.edgeCycle.length) :
    S.outerWord R i=S.outerWord R (finRotate S.edgeCycle.length i) ∨
    S.outerWord R (finRotate S.edgeCycle.length i)=finRotate R.count (S.outerWord R i) ∨
    S.outerWord R i=finRotate R.count (S.outerWord R (finRotate S.edgeCycle.length i)) := by
  rcases S.walk_step R i with ⟨_,h⟩ | ⟨h,_⟩
  · exact Or.inr h
  · exact Or.inl h.symm

theorem inner_projection_step (R : G.OuterRingData) (i : Fin S.edgeCycle.length) :
    S.innerWord i=S.innerWord (finRotate S.edgeCycle.length i) ∨
    S.innerWord (finRotate S.edgeCycle.length i)=finRotate S.cycle.length (S.innerWord i) ∨
    S.innerWord i=finRotate S.cycle.length (S.innerWord (finRotate S.edgeCycle.length i)) := by
  rcases S.walk_step R i with ⟨h,_⟩ | ⟨_,h⟩
  · exact Or.inl h.symm
  · exact Or.inr h

theorem outer_projection_unique (i j : Fin S.edgeCycle.length)
    (hi : S.outerWord R i≠S.outerWord R (finRotate S.edgeCycle.length i))
    (_hj : S.outerWord R j≠S.outerWord R (finRotate S.edgeCycle.length j))
    (he : s(S.outerWord R i,S.outerWord R (finRotate S.edgeCycle.length i)) =
      s(S.outerWord R j,S.outerWord R (finRotate S.edgeCycle.length j))) : i=j := by
  have hm := S.walkFace_members R i
  have hn := S.walkFace_members R j
  have hjmem : R.site (S.outerWord R i)∈(S.walkFace j).val.val ∧
      R.site (S.outerWord R (finRotate S.edgeCycle.length i))∈(S.walkFace j).val.val := by
    rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨by simpa only [h₀] using hn.1,by simpa only [h₁] using hn.2.2.1⟩
    · exact ⟨by simpa only [h₀] using hn.2.2.1,by simpa only [h₁] using hn.1⟩
  exact S.walkFace_bijective.1
    (DiskCovering.N17.Lower.Classification.PreparedCover.OuterRingData.faces_unique G R (S.walkFace i) (S.walkFace j)
      _ _ hi hm.1 hm.2.2.1 hjmem.1 hjmem.2)

theorem inner_projection_unique (R : G.OuterRingData) (i j : Fin S.edgeCycle.length)
    (hi : S.innerWord i≠S.innerWord (finRotate S.edgeCycle.length i))
    (_hj : S.innerWord j≠S.innerWord (finRotate S.edgeCycle.length j))
    (he : s(S.innerWord i,S.innerWord (finRotate S.edgeCycle.length i)) =
      s(S.innerWord j,S.innerWord (finRotate S.edgeCycle.length j))) : i=j := by
  have hm := S.walkFace_members R i
  have hn := S.walkFace_members R j
  have hjmem : S.cycle.vertex (S.innerWord i)∈(S.walkFace j).val.val ∧
      S.cycle.vertex (S.innerWord (finRotate S.edgeCycle.length i))∈(S.walkFace j).val.val := by
    rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨by simpa only [h₀] using hn.2.1,by simpa only [h₁] using hn.2.2.2⟩
    · exact ⟨by simpa only [h₀] using hn.2.2.2,by simpa only [h₁] using hn.2.1⟩
  apply S.walkFace_bijective.1
  apply Subtype.ext
  exact S.outer_face_unique_on_inner_edge _ _ (S.vertex_inner _) (S.vertex_inner _)
    (S.cycle.vertex_injective.ne hi) (S.walkFace i).val (S.walkFace j).val
    (G.mixedFace_not_inner _) (G.mixedFace_not_inner _)
    hm.2.1 hm.2.2.2 hjmem.1 hjmem.2

theorem outer_projection_cover (k : Fin R.count) :
    ∃ i : Fin S.edgeCycle.length,
      s(S.outerWord R i,S.outerWord R (finRotate S.edgeCycle.length i)) =
        s(k,finRotate R.count k) := by
  obtain ⟨f,hf,_⟩ := R.edge_unique k
  obtain ⟨i,rfl⟩ := S.walkFace_bijective.2 f
  have hm := S.walkFace_members R i
  have hkNe : k≠finRotate R.count k := (rotate_ne (by have:=R.count_ge_three; omega) k).symm
  have hiNe : S.outerWord R i≠S.outerWord R (finRotate S.edgeCycle.length i) := by
    intro he
    have hin : S.innerWord i≠S.innerWord (finRotate S.edgeCycle.length i) := by
      intro hv
      exact S.walk_coordinates_distinct R i (Prod.ext he hv)
    exact G.mixed_not_two_each (S.walkFace i)
      (R.site k) (R.site (finRotate R.count k))
      (S.cycle.vertex (S.innerWord i))
      (S.cycle.vertex (S.innerWord (finRotate S.edgeCycle.length i)))
      (R.outer _) (R.outer _) (S.vertex_inner _) (S.vertex_inner _)
      (R.site_injective.ne hkNe) (S.cycle.vertex_injective.ne hin)
      hf.1 hf.2 hm.2.1 hm.2.2.2
  have he := G.mixed_outer_pair_unique (S.walkFace i)
    (R.site (S.outerWord R i)) (R.site (S.outerWord R (finRotate S.edgeCycle.length i)))
    (R.site k) (R.site (finRotate R.count k))
    (R.outer _) (R.outer _) (R.outer _) (R.outer _)
    (R.site_injective.ne hiNe) (R.site_injective.ne hkNe) hm.1 hm.2.2.1 hf.1 hf.2
  refine ⟨i,?_⟩
  rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨R.site_injective h₀,R.site_injective h₁⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨R.site_injective h₀,R.site_injective h₁⟩)

theorem inner_projection_cover (R : G.OuterRingData) (k : Fin S.cycle.length) :
    ∃ i : Fin S.edgeCycle.length,
      s(S.innerWord i,S.innerWord (finRotate S.edgeCycle.length i)) =
        s(k,finRotate S.cycle.length k) := by
  obtain ⟨i,hi⟩ := S.walkFace_bijective.2 (S.supportMixed k)
  have hm := S.walkFace_members R i
  have hf : S.cycle.vertex k∈(S.walkFace i).val.val ∧
      S.cycle.vertex (finRotate S.cycle.length k)∈(S.walkFace i).val.val := by
    rw [hi]
    exact ⟨S.first_mem k,S.second_mem k⟩
  have hkNe : k≠finRotate S.cycle.length k :=
    (rotate_ne (by have:=S.length_ge_three; omega) k).symm
  have hiNe : S.innerWord i≠S.innerWord (finRotate S.edgeCycle.length i) := by
    intro he
    have hout : S.outerWord R i≠S.outerWord R (finRotate S.edgeCycle.length i) := by
      intro hv
      exact S.walk_coordinates_distinct R i (Prod.ext hv he)
    exact G.mixed_not_two_each (S.walkFace i)
      (R.site (S.outerWord R i)) (R.site (S.outerWord R (finRotate S.edgeCycle.length i)))
      (S.cycle.vertex k) (S.cycle.vertex (finRotate S.cycle.length k))
      (R.outer _) (R.outer _) (S.vertex_inner _) (S.vertex_inner _)
      (R.site_injective.ne hout) (S.cycle.vertex_injective.ne hkNe)
      hm.1 hm.2.2.1 hf.1 hf.2
  have he := G.mixed_inner_pair_unique (S.walkFace i)
    (S.cycle.vertex (S.innerWord i)) (S.cycle.vertex (S.innerWord (finRotate S.edgeCycle.length i)))
    (S.cycle.vertex k) (S.cycle.vertex (finRotate S.cycle.length k))
    (S.vertex_inner _) (S.vertex_inner _) (S.vertex_inner _) (S.vertex_inner _)
    (S.cycle.vertex_injective.ne hiNe) (S.cycle.vertex_injective.ne hkNe)
    hm.2.1 hm.2.2.2 hf.1 hf.2
  refine ⟨i,?_⟩
  rcases Sym2.eq_iff.mp he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨S.cycle.vertex_injective h₀,S.cycle.vertex_injective h₁⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨S.cycle.vertex_injective h₀,S.cycle.vertex_injective h₁⟩)

/-- Each projection winds once around its own combinatorial ring.  The
directions may be normalized by relabelling; neither alternatives says
that the real points have a reflection symmetry. -/
theorem projection_orientations :
    ((∀ i,S.outerWord R i=S.outerWord R (finRotate S.edgeCycle.length i) ∨
      S.outerWord R (finRotate S.edgeCycle.length i)=finRotate R.count (S.outerWord R i)) ∨
     (∀ i,S.outerWord R i=S.outerWord R (finRotate S.edgeCycle.length i) ∨
      S.outerWord R i=finRotate R.count (S.outerWord R (finRotate S.edgeCycle.length i)))) ∧
    ((∀ i,S.innerWord i=S.innerWord (finRotate S.edgeCycle.length i) ∨
      S.innerWord (finRotate S.edgeCycle.length i)=finRotate S.cycle.length (S.innerWord i)) ∨
     (∀ i,S.innerWord i=S.innerWord (finRotate S.edgeCycle.length i) ∨
      S.innerWord i=finRotate S.cycle.length (S.innerWord (finRotate S.edgeCycle.length i)))) := by
  constructor
  · exact cyclic_word_ring_orientation R.count_ge_three (S.outerWord R)
      (S.outer_projection_step R) (S.outer_projection_unique R) (S.outer_projection_cover R)
  · exact cyclic_word_ring_orientation S.length_ge_three S.innerWord
      (S.inner_projection_step R) (S.inner_projection_unique R) (S.inner_projection_cover R)

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
