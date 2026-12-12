module

public import DiskCovering.N20.Lower.Classification.NormalForms.MixedConnected
public import DiskCovering.N20.Lower.Classification.SupportedCycle.RingFilling
meta import DiskCovering.N20.Lower.Classification.NormalForms.MixedConnected

@[expose] public section

/-!
A short all-outer cycle cuts off an actual outer cap.  Its filling is the
unique F₂ filling in the original Voronoi complex.  The proof uses the
actual inner-site links and the connected complete III core: all faces
touching an inner site have one common coefficient.  At least five distinct
guard owners exist, so a ring on at most four outer sites omits a guard
owner and forces that common coefficient to be zero.

No planar embedding, disk filling, or cap presentation is an input.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ShortOuterRing
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : Data R}

/-- Zero boundary on every edge at a site makes every actual incident
face carry the same coefficient. -/
theorem coeff_eq_at_site (hRU : R ≤ radiusUpper)
    (coeff : ActualFace D.prepared.center → ZMod 2)
    (cycle : ActualEdge D.prepared.center → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f)=cycle)
    (v : Fin D.prepared.m)
    (hzero : ∀ edge : ActualEdge D.prepared.center,v ∈ edge.val → cycle edge=0)
    (f g : ActualFace D.prepared.center) (hvf : v ∈ f.val) (hvg : v ∈ g.val) :
    coeff f=coeff g := by
  classical
  have other (q : ActualFace D.prepared.center) : ∃ a,a ∈ q.val ∧ a ≠ v := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [q.card]; decide)
    by_cases hav : a=v
    · exact ⟨b,hb,by intro hbv; exact hab (hav.trans hbv.symm)⟩
    · exact ⟨a,ha,hav⟩
  obtain ⟨a,haf,hav⟩ := other f
  obtain ⟨b,hbg,hbv⟩ := other g
  have ha : (Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center).Adj v a :=
    ⟨hav.symm,f.witness,
      f.witness_mem D.prepared.general_position.no_three v hvf,
      f.witness_mem D.prepared.general_position.no_three a haf⟩
  have hb : (Geometry.UnitDiskVoronoi.actualLinkSkeleton D.prepared.center).Adj v b :=
    ⟨hbv.symm,g.witness,
      g.witness_mem D.prepared.general_position.no_three v hvg,
      g.witness_mem D.prepared.general_position.no_three b hbg⟩
  exact filling_coeff_eq_along_link D.prepared.toPreparedCover coeff cycle hfill v hzero
    ((D.boundaryModel hRU).neighbor_link_connected v a b ha hb)
    f g hav hbv hvf haf hvg hbg

variable (E : GuardedCycle D)

/-- The same coefficient propagates through the actual complete inner
core, retaining the original face labels throughout. -/
theorem coeff_eq_along_core (hRU : R ≤ radiusUpper)
    (coeff : ActualFace D.prepared.center → ZMod 2)
    (cycle : ActualEdge D.prepared.center → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f)=cycle)
    (hzero : ∀ v : Fin D.prepared.m,v ∉ unitBoundaryCells D.prepared.center →
      ∀ edge : ActualEdge D.prepared.center,v ∈ edge.val → cycle edge=0)
    {a b : Fin D.prepared.m} (ha : a ∉ unitBoundaryCells D.prepared.center)
    (hpath : (DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.graph E.filling).Reachable a b)
    (f g : ActualFace D.prepared.center) (haf : a ∈ f.val) (hbg : b ∈ g.val) :
    coeff f=coeff g := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have general : ∀ z,
      Relation.ReflTransGen (DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure.graph E.filling).Adj a z →
      ∀ q : ActualFace D.prepared.center,z ∈ q.val → coeff f=coeff q := by
    intro z path
    induction path with
    | refl =>
      intro q haq
      exact coeff_eq_at_site hRU coeff cycle hfill a (hzero a ha) f q haf haq
    | @tail z z' path hadj ih =>
      intro q hz'q
      obtain ⟨_,p,hp,hzp,hz'p⟩ := hadj
      have hz'inner := E.filling_all_inner hRU hp z' hz'p
      exact (ih p hzp).trans
        (coeff_eq_at_site hRU coeff cycle hfill z' (hzero z' hz'inner) p q hz'p hz'q)
  exact general b hpath g hbg

theorem guard_count_ge_five (hRU : R ≤ radiusUpper) : 5 ≤ E.usedOwners.card := by
  have hminimum : ∀ i : Fin 5,5 ≤ (DiskCovering.N20.Lower.Classification.CoreData.actual i).minimumGuards := by native_decide
  exact (hminimum (E.catalogueIndex hRU)).trans (E.catalogue_guards hRU)

def labels (A : ActualRing D.prepared.toPreparedCover) : Finset (Fin D.prepared.m) :=
  Finset.univ.image A.vertex

theorem mem_labels (A : ActualRing D.prepared.toPreparedCover) (v : Fin D.prepared.m) :
    v ∈ labels A ↔ ∃ i,A.vertex i=v := by
  classical
  simp [labels]

theorem labels_card (A : ActualRing D.prepared.toPreparedCover) :
    (labels A).card=A.n := by
  classical
  simp only [labels,Finset.card_image_of_injective _ A.injective,
    Finset.card_univ,Fintype.card_fin]

theorem guard_outside (hRU : R ≤ radiusUpper)
    (A : ActualRing D.prepared.toPreparedCover) (hsmall : A.n ≤ 4) :
    ∃ i : Fin E.k,∀ j : Fin A.n,A.vertex j ≠ D.cycle.owner (E.guard i) := by
  classical
  by_contra hmissing
  have allinside : ∀ i : Fin E.k,D.cycle.owner (E.guard i) ∈ labels A := by
    intro i
    apply (mem_labels A _).2
    by_contra hn
    apply hmissing
    refine ⟨i,?_⟩
    intro j he
    exact hn ⟨j,he⟩
  have hsub : E.usedOwners.image D.cycle.owner ⊆ labels A := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hb
    subst b
    exact allinside i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ D.cycle.owner_injective,labels_card] at hcard
  have hfive := guard_count_ge_five E hRU
  omega

include E in
/-- Every face in a short outer ring's actual unique filling is BBB. -/
theorem filling_all_outer (hRU : R ≤ radiusUpper)
    (A : ActualRing D.prepared.toPreparedCover) (hsmall : A.n ≤ 4)
    (houter : ∀ i,A.vertex i ∈ unitBoundaryCells D.prepared.center)
    {f : ActualFace D.prepared.center} (hf : f ∈ A.filling) :
    ∀ v ∈ f.val,v ∈ unitBoundaryCells D.prepared.center := by
  classical
  obtain ⟨i,hi⟩ := guard_outside E hRU A hsmall
  have howner : D.cycle.owner (E.guard i) ∈ unitBoundaryCells D.prepared.center :=
    (D.cycle.owner_range _).2 ⟨E.guard i,rfl⟩
  have hguardzero : A.coeff (E.face i)=0 :=
    A.outer_face_zero D hRU _ howner hi (E.face i) (E.guard_mem i)
  have hzero : ∀ v : Fin D.prepared.m,v ∉ unitBoundaryCells D.prepared.center →
      ∀ edge : ActualEdge D.prepared.center,v ∈ edge.val → A.chain edge=0 := by
    intro v hv edge hve
    apply A.chain_zero_off_ring v _ edge hve
    intro j he
    exact hv (he ▸ houter j)
  intro v hvf
  by_contra hvinner
  have hpath := E.filling_graph_connected hRU v (E.vertex i)
    (mem_interiorSites.mpr hvinner) (E.vertex_inner i)
  have heq := coeff_eq_along_core E hRU A.coeff A.chain A.coeff_boundary hzero
    hvinner hpath f (E.face i) hvf (E.left_mem i)
  have hnonzero : A.coeff f ≠ 0 := (Finset.mem_filter.mp hf).2
  exact hnonzero (heq.trans hguardzero)

include E in
/-- The cap has no hidden sites: every label of every selected triangle
is one of the original cyclic ring labels. -/
theorem filling_vertices (hRU : R ≤ radiusUpper)
    (A : ActualRing D.prepared.toPreparedCover) (hsmall : A.n ≤ 4)
    (houter : ∀ i,A.vertex i ∈ unitBoundaryCells D.prepared.center)
    {f : ActualFace D.prepared.center} (hf : f ∈ A.filling)
    {v : Fin D.prepared.m} (hvf : v ∈ f.val) : ∃ i,A.vertex i=v := by
  classical
  by_contra hoff
  have hout := filling_all_outer E hRU A hsmall houter hf v hvf
  have hz := A.outer_face_zero D hRU v hout (fun i he => hoff ⟨i,he⟩) f hvf
  exact (Finset.mem_filter.mp hf).2 hz

end
end DiskCovering.N20.Lower.Classification.NormalForms.ShortOuterRing
