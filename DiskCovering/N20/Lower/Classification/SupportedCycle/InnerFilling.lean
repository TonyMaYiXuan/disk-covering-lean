module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualFilling
public import DiskCovering.N20.Lower.Classification.SupportedCycle.PairIncidence
public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualBoundary

@[expose] public section

/-! Propagation of the unique actual F₂ filling along real site links.
The local arguments use all incident actual faces, not a chosen partial
triangle list. In particular an outer link on which the prescribed cycle
vanishes has zero coefficient all the way from its real boundary edge. -/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Basic (PreparedCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators
noncomputable section

variable {N : ℕ} {r : ℝ} (C : PreparedCover N r)

def edgeOfFacePair (f : ActualFace C.center) (i j : Fin C.m) (hij : i ≠ j)
    (hi : i ∈ f.val) (hj : j ∈ f.val) : ActualEdge C.center :=
  ⟨s(i,j),by
    apply (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton C.center)).mp
      (f.linkTriangle_valid C.general_position.no_three)
    exact (f.linkTriangle_edge i j).2 ⟨hij,hi,hj⟩⟩

theorem filling_coeff_eq_on_pair
    (coeff : ActualFace C.center → ZMod 2) (cycle : ActualEdge C.center → ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=cycle)
    (f g : ActualFace C.center) (i j : Fin C.m) (hij : i ≠ j)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hig : i ∈ g.val) (hjg : j ∈ g.val)
    (he : cycle (edgeOfFacePair C f i j hij hif hjf)=0) : coeff f=coeff g := by
  classical
  by_cases hfg : f=g
  · rw [hfg]
  let S : Finset (ActualFace C.center) := Finset.univ.filter
    (fun h => s(i,j) ∈ h.linkTriangle.edges)
  have hfS : f ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(f.linkTriangle_edge i j).2 ⟨hij,hif,hjf⟩⟩
  have hgS : g ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(g.linkTriangle_edge i j).2 ⟨hij,hig,hjg⟩⟩
  have hcard : S.card ≤ 2 := by
    rw [show S.card=(voronoiPairFaces C.center i j).card from
      actualLink_pair_faces_card C.center i j hij]
    exact voronoiPairFaces_card_le_two C.center C.general_position.injective
      C.general_position.no_three C.general_position.no_four
      C.general_position.no_boundary_three hij
  have hset : ({f,g} : Finset (ActualFace C.center))=S :=
    Finset.eq_of_subset_of_card_le (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hfS
      · rw [Finset.mem_singleton.mp hx]
        exact hgS) (by simpa [hfg] using hcard)
  apply filling_coeff_equal_across_edge coeff cycle hfill
    (edgeOfFacePair C f i j hij hif hjf) f g hfg ?_ he
  intro h
  change s(i,j) ∈ h.linkTriangle.edges ↔ h=f ∨ h=g
  have hmem : s(i,j) ∈ h.linkTriangle.edges ↔ h ∈ S := by simp [S]
  rw [hmem,← hset]
  simp

/-- A zero boundary chain along a site's incident edges gives a constant
face coefficient along its actual neighbour link. -/
theorem filling_coeff_eq_along_link
    (coeff : ActualFace C.center → ZMod 2) (cycle : ActualEdge C.center → ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=cycle)
    (v : Fin C.m) (hzero : ∀ e : ActualEdge C.center,v ∈ e.val → cycle e=0)
    {a b : Fin C.m}
    (hpath : (triangleLinkGraph (fun f : ActualFace C.center => f.linkTriangle) v).Reachable a b)
    (f g : ActualFace C.center) (_hav : a ≠ v) (hbv : b ≠ v)
    (hvf : v ∈ f.val) (haf : a ∈ f.val) (hvg : v ∈ g.val) (hbg : b ∈ g.val) :
    coeff f=coeff g := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have hgeneral : ∀ z,
      Relation.ReflTransGen
        (triangleLinkGraph (fun f : ActualFace C.center => f.linkTriangle) v).Adj a z →
      ∀ h : ActualFace C.center, z ≠ v → v ∈ h.val → z ∈ h.val → coeff f=coeff h := by
    intro z path
    induction path with
    | refl =>
        intro h hav' hvh hah
        apply filling_coeff_eq_on_pair C coeff cycle hfill f h v a hav'.symm hvf haf hvh hah
        exact hzero _ (by simp [edgeOfFacePair])
    | @tail z z' path hadj ih =>
        intro h hzv hvh hzh
        obtain ⟨hzz',hzOld,hzNew,q,hvq,hzq,hz'q⟩ := hadj
        rw [q.linkTriangle_vertices] at hvq hzq hz'q
        have hfirst := ih q hzOld hvq hzq
        have hlast : coeff q=coeff h := by
          apply filling_coeff_eq_on_pair C coeff cycle hfill q h v z' hzNew.symm
            hvq hz'q hvh hzh
          exact hzero _ (by simp [edgeOfFacePair])
        exact hfirst.trans hlast
  exact hgeneral b hpath g hbv hvg hbg

/-- This is the precise finite consequence of a connected outer link and
its actual boundary edge. The two hypotheses concern existing geometric
incidence only and are discharged by ActualBoundary, not by a certificate
that contains the desired inner-disk conclusion. -/
theorem filling_zero_at_site_of_link
    (coeff : ActualFace C.center → ZMod 2) (cycle : ActualEdge C.center → ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=cycle)
    (v a₀ : Fin C.m) (hva₀ : v ≠ a₀)
    (hzero : ∀ e : ActualEdge C.center,v ∈ e.val → cycle e=0)
    (hlink : ∀ a b, (actualLinkSkeleton C.center).Adj v a →
      (actualLinkSkeleton C.center).Adj v b →
      (triangleLinkGraph (fun f : ActualFace C.center => f.linkTriangle) v).Reachable a b)
    (g : ActualFace C.center) (hvg : v ∈ g.val) (hag : a₀ ∈ g.val)
    (hunique : ∀ h : ActualFace C.center,v ∈ h.val → a₀ ∈ h.val → h=g) :
    ∀ f : ActualFace C.center,v ∈ f.val → coeff f=0 := by
  classical
  let e := edgeOfFacePair C g v a₀ hva₀ hvg hag
  have hgzero : coeff g=0 := by
    apply filling_coeff_zero_at_boundary_edge coeff cycle hfill e g
    · intro h
      change s(v,a₀) ∈ h.linkTriangle.edges ↔ h=g
      rw [h.linkTriangle_edge]
      constructor
      · rintro ⟨_,hvh,hah⟩
        exact hunique h hvh hah
      · intro heq
        subst h
        exact ⟨hva₀,hvg,hag⟩
    · exact hzero e (by simp [e,edgeOfFacePair])
  intro f hvf
  obtain ⟨a,ha,hav⟩ : ∃ a : Fin C.m,a ∈ f.val ∧ a ≠ v := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by rw [f.card]; decide)
    by_cases he : a=v
    · exact ⟨b,hb,by intro hb'; exact hab (he.trans hb'.symm)⟩
    · exact ⟨a,ha,he⟩
  have hfa : (actualLinkSkeleton C.center).Adj v a := by
    exact ⟨hav.symm,f.witness,
      f.witness_mem C.general_position.no_three v hvf,
      f.witness_mem C.general_position.no_three a ha⟩
  have hga : (actualLinkSkeleton C.center).Adj v a₀ := by
    exact ⟨hva₀,g.witness,
      g.witness_mem C.general_position.no_three v hvg,
      g.witness_mem C.general_position.no_three a₀ hag⟩
  have heq := filling_coeff_eq_along_link C coeff cycle hfill v hzero
    (hlink a a₀ hfa hga) f g hav hva₀.symm hvf ha hvg hag
  exact heq.trans hgzero

/-- The actual outer-link hypotheses above are now constructed from the
same prepared covering. A chain supported only on II pairs cannot have an
outer-containing face in its unique F₂ filling. -/
theorem actual_filling_outer_face_zero {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (coeff : ActualFace D.prepared.center → ZMod 2)
    (cycle : ActualEdge D.prepared.center → ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=cycle)
    (hinner : ∀ e : ActualEdge D.prepared.center, ∀ v : Fin D.prepared.m,
      v ∈ e.val → v ∈ unitBoundaryCells D.prepared.center → cycle e=0)
    (f : ActualFace D.prepared.center) (v : Fin D.prepared.m)
    (hvf : v ∈ f.val) (hv : v ∈ unitBoundaryCells D.prepared.center) : coeff f=0 := by
  let M := D.boundaryModel hRU
  obtain ⟨i,hi⟩ := (D.cycle.owner_range v).1 hv
  let a₀ := D.cycle.owner (D.cycle.next i)
  have hva₀ : v ≠ a₀ := by
    rw [← hi]
    exact D.cycle.neighbor_labels_ne (by have := D.owners_lower; omega) i
  obtain ⟨g,hg,hunique⟩ := M.actualLink_boundary_face_unique
    D.prepared.general_position.no_three D.prepared.general_position.no_four
    D.prepared.general_position.no_boundary_three i
  have hg' : s(v,a₀) ∈ g.linkTriangle.edges := by
    simpa only [M,DiskCovering.N20.Lower.Classification.Data.boundaryModel,hi,a₀] using hg
  obtain ⟨_,hvg,hag⟩ := (g.linkTriangle_edge v a₀).1 hg'
  apply filling_zero_at_site_of_link D.prepared.toPreparedCover coeff cycle hfill
    v a₀ hva₀ (fun e he => hinner e v he hv)
    (M.actualLink_connected D.prepared.general_position.no_three
      D.prepared.general_position.no_four D.prepared.general_position.no_boundary_three v)
    g hvg hag ?_ f hvf
  intro h hvh hah
  apply hunique h
  have he := (h.linkTriangle_edge v a₀).2 ⟨hva₀,hvh,hah⟩
  simpa only [M,DiskCovering.N20.Lower.Classification.Data.boundaryModel,hi,a₀] using he

def selectedFilling {m : ℕ} {c : Fin m → Point} (coeff : ActualFace c → ZMod 2) :
    Finset (ActualFace c) := by
  classical
  exact Finset.univ.filter (fun f => coeff f ≠ 0)

theorem selectedFilling_boundary {m : ℕ} {c : Fin m → Point}
    (coeff : ActualFace c → ZMod 2) :
    (∑ f ∈ selectedFilling coeff,actualEdgeFaceBoundary f)=
      ∑ f,coeff f • actualEdgeFaceBoundary f := by
  classical
  rw [selectedFilling,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  have htwo : ∀ z : ZMod 2,z=0 ∨ z=1 := by decide
  rcases htwo (coeff f) with h | h
  · simp [h]
  · simp [h]

theorem selectedFilling_all_inner {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (coeff : ActualFace D.prepared.center → ZMod 2)
    (cycle : ActualEdge D.prepared.center → ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=cycle)
    (hinner : ∀ e : ActualEdge D.prepared.center, ∀ v : Fin D.prepared.m,
      v ∈ e.val → v ∈ unitBoundaryCells D.prepared.center → cycle e=0)
    {f : ActualFace D.prepared.center} (hf : f ∈ selectedFilling coeff) :
    ∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center := by
  intro v hvf hv
  have hn := (Finset.mem_filter.mp hf).2
  exact hn (actual_filling_outer_face_zero D hRU coeff cycle hfill hinner f v hvf hv)

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
