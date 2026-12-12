module

public import DiskCovering.N17.Lower.Classification.OuterEars
public import DiskCovering.N17.Lower.Classification.ActualGuardCount

@[expose] public section

/-! Actual B13 outer triangles from the connected inner kernel.

Four distinct guards force every three-edge cycle on outer sites to be
one original face.  Its F₂ filling is zero at every omitted outer site,
because such a site's complete link reaches a boundary edge; it is also
zero at all inner sites, because one of the four guards is omitted.
This proves the span-two ear assertion without choosing a geometric side
of a chord or assuming a triangulation of its cap.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators Classical

noncomputable section

namespace LocalCycle

theorem repeated_capacity_of_length_four {ρ : ℝ} {G : PreparedCover ρ}
    {k : ℕ} (L : LocalCycle G k) (hk : k=4)
    (hn : ¬ Function.Injective L.support) : |L.angleSum|<2*Real.pi := by
  subst k
  exact L.four_repeated hn

end LocalCycle

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem support_injective_B13 (hB : G.boundary.count=13) :
    Function.Injective S.support := by
  have hlen : S.cycle.length=4 := by
    have hs := G.counts_sum
    have hi := S.length_eq_inner
    change G.boundary.count+G.innerCount=17 at hs
    omega
  by_contra hn
  exact S.excludes_of_capacity (S.toLocal.repeated_capacity_of_length_four hlen hn)

theorem guard_outside_three (hinj : Function.Injective S.support)
    (a b c : Fin 17) :
    ∃ i : Fin S.cycle.length,
      G.boundary.owner (S.support i)≠a ∧
      G.boundary.owner (S.support i)≠b ∧
      G.boundary.owner (S.support i)≠c := by
  let guards := Finset.univ.image (G.boundary.owner ∘ S.support)
  have hg : guards.card=S.cycle.length := by
    simp only [guards,Finset.card_image_of_injective _
      (G.boundary.owner_injective.comp hinj),Finset.card_fin]
  by_contra hn
  have hsub : guards⊆{a,b,c} := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have hi : ¬ (G.boundary.owner (S.support i)≠a ∧
        G.boundary.owner (S.support i)≠b ∧
        G.boundary.owner (S.support i)≠c) := fun h => hn ⟨i,h⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,Function.comp_apply]
    tauto
  have hcard := Finset.card_le_card hsub
  have hthree : ({a,b,c}:Finset (Fin 17)).card≤3 := by
    calc
      _ ≤ ({b,c}:Finset (Fin 17)).card+1 := Finset.card_insert_le _ _
      _ ≤ ({c}:Finset (Fin 17)).card+1+1 := by
        exact Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  rw [hg] at hcard
  have hfour := S.length_ge_four
  omega

end SupportedCycle

namespace PreparedCover
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem filling_on_boundary_face (coeff : G.Face→ZMod 2)
    (z : ActualEdge G.centers→ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=z)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i∈f.val)
    (hj : G.boundary.owner (G.next i)∈f.val) :
    coeff f=z ⟨s(G.boundary.owner i,G.boundary.owner (G.next i)),
      by simpa only [SimpleGraph.mem_edgeSet] using G.boundary_step_adj i⟩ := by
  let e : ActualEdge G.centers :=
    ⟨s(G.boundary.owner i,G.boundary.owner (G.next i)),
      by simpa only [SimpleGraph.mem_edgeSet] using G.boundary_step_adj i⟩
  have hmem : ({G.boundary.owner i,G.boundary.owner (G.next i)}:Finset (Fin 17))∈
      G.boundaryEdges :=
    (G.pair_mem_boundaryEdges (G.adjacent_owners_ne i)).mpr (G.boundaryPair_next i)
  have hc := G.actualLink_pair_incidence G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    (G.boundary.owner i) (G.boundary.owner (G.next i)) (G.boundary_step_adj i)
  have hone : (Finset.univ.filter (fun q : G.Face =>
      e.val∈q.linkTriangle.edges)).card=1 := by simpa only [e,hmem,ite_true] using hc
  exact actualFace_coeff_on_oneface_edge coeff z hfill e hone f
    ((f.linkTriangle_edge _ _).mpr ⟨G.adjacent_owners_ne i,hi,hj⟩)

namespace EdgeTriangle
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {G} (T : G.EdgeTriangle)

/-- Every omitted outer vertex reads zero from its original boundary
edge and propagates that value through its complete actual link. -/
theorem filling_zero_at_outer (coeff : G.Face→ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=T.chain)
    (i : Fin G.boundary.count)
    (ha : G.boundary.owner i≠T.a) (hb : G.boundary.owner i≠T.b)
    (hc : G.boundary.owner i≠T.c) (f : G.Face)
    (hf : G.boundary.owner i∈f.val) : coeff f=0 := by
  obtain ⟨q,hiq,hjq⟩ := G.boundary_pair_face_exists (G.adjacent_owners_ne i)
    (G.boundaryPair_next i)
  have hstar := G.filling_constant_at_site coeff T.chain hfill (G.boundary.owner i)
    (T.chain_zero_at _ ha hb hc) f q hf hiq
  rw [hstar,G.filling_on_boundary_face coeff T.chain hfill i q hiq hjq]
  apply T.chain_zero_at _ ha hb hc
  simp

theorem filling_zero_at_inner (S : SupportedCycle G)
    (hinj : Function.Injective S.support)
    (ha : ¬G.InnerSite T.a) (hb : ¬G.InnerSite T.b) (hc : ¬G.InnerSite T.c)
    (coeff : G.Face→ZMod 2)
    (hfill : (∑ f,coeff f • actualEdgeFaceBoundary f)=T.chain) :
    ∀ f : G.Face,(∃ v∈f.val,G.InnerSite v)→coeff f=0 := by
  obtain ⟨color,hcolor⟩ := G.filling_constant_on_inner_incident_faces S coeff T.chain hfill
    (by
      intro v hv e he
      exact T.chain_zero_at v (fun h => ha (h ▸ hv))
        (fun h => hb (h ▸ hv)) (fun h => hc (h ▸ hv)) e he)
  obtain ⟨i,hia,hib,hic⟩ := S.guard_outside_three hinj T.a T.b T.c
  have hzero := T.filling_zero_at_outer coeff hfill (S.support i) hia hib hic
    (S.supportFace i) (S.owner_mem i)
  have hsupport := hcolor (S.supportFace i)
    ⟨S.cycle.vertex i,S.first_mem i,S.vertex_inner i⟩
  have hcolor0 : color=0 := hsupport.symm.trans hzero
  intro f hf
  exact (hcolor f hf).trans hcolor0

/-- The exact original face is forced, with no supplied cap or side. -/
theorem actual_face (S : SupportedCycle G) (hinj : Function.Injective S.support)
    (ha : ¬G.InnerSite T.a) (hb : ¬G.InnerSite T.b) (hc : ¬G.InnerSite T.c) :
    ∃ f : G.Face,f.val={T.a,T.b,T.c} := by
  obtain ⟨coeff,hfill,_⟩ := G.cycle_filling T.chain T.chain_closed
  have hinner := T.filling_zero_at_inner S hinj ha hb hc coeff hfill
  by_contra hn
  have hcoeff (f : G.Face) : coeff f=0 := by
    have hnot : ¬f.val⊆{T.a,T.b,T.c} := by
      intro hsub
      have he : f.val={T.a,T.b,T.c} := Finset.eq_of_subset_of_card_le hsub (by
        rw [f.card]
        simp [T.ab.1,T.ac.1,T.bc.1])
      exact hn ⟨f,he⟩
    change ¬ (∀ v,v∈f.val→v∈({T.a,T.b,T.c}:Finset (Fin 17))) at hnot
    push Not at hnot
    obtain ⟨v,hvf,hv⟩ := hnot
    have hneq : v≠T.a ∧ v≠T.b ∧ v≠T.c := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hv
    by_cases hin : G.InnerSite v
    · exact hinner f ⟨v,hvf,hin⟩
    · have hout : v∈unitBoundaryCells G.centers := by
        simpa only [InnerSite,not_not] using hin
      obtain ⟨i,hi⟩ := (G.boundary.owner_range v).mp hout
      exact T.filling_zero_at_outer coeff hfill i
        (by simpa only [hi] using hneq.1) (by simpa only [hi] using hneq.2.1)
        (by simpa only [hi] using hneq.2.2) f (by simpa only [hi] using hvf)
  have hzero : T.chain=0 := by
    rw [←hfill]
    simp only [hcoeff,zero_smul,Finset.sum_const_zero]
  have h := congrFun hzero T.edgeAC
  rw [T.chain_at_chord] at h
  exact one_ne_zero h

end EdgeTriangle

/-- Every B13 span-two chord is a real three-consecutive-owner face. -/
theorem thirteen_ear_face_exists (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    ∃ f : G.Face,f.val={G.boundary.owner i,G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))} := by
  obtain ⟨S⟩ := G.supported_cycle_exists
  let T : G.EdgeTriangle := ⟨G.boundary.owner i,G.boundary.owner (G.next i),
    G.boundary.owner (G.next (G.next i)),G.boundary_step_adj i,
    G.boundary_step_adj (G.next i),hear⟩
  exact T.actual_face S (S.support_injective_B13 hB)
    (G.outer_owner_not_inner i) (G.outer_owner_not_inner (G.next i))
    (G.outer_owner_not_inner (G.next (G.next i)))

/-- A specified real consecutive outer triangle is the entire middle
star, independently of the number of boundary owners. -/
theorem face_at_true_ear_middle (i : Fin G.boundary.count) (f : G.Face)
    (hf : f.val={G.boundary.owner i,G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))}) (g : G.Face)
    (hg : G.boundary.owner (G.next i)∈g.val) : g=f := by
  have hm : G.boundary.owner (G.next i)∈f.val := by rw [hf]; simp
  have hfixed (a : Fin 17) (q : G.Face)
      (hadj : VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) a)
      (haf : a∈f.val) (hmq : G.boundary.owner (G.next i)∈q.val) (haq : a∈q.val) : q=f := by
    rw [hf] at haf
    simp only [Finset.mem_insert,Finset.mem_singleton] at haf
    rcases haf with rfl | rfl | rfl
    · exact G.boundary_pair_face_unique (G.adjacent_owners_ne i) (G.boundaryPair_next i)
        q f haq hmq (by rw [hf]; simp) hm
    · exact (hadj.1 rfl).elim
    · exact G.boundary_pair_face_unique (G.adjacent_owners_ne (G.next i))
        (G.boundaryPair_next (G.next i)) q f hmq haq hm (by rw [hf]; simp)
  have hglue : ∀ a (q r : G.Face),
      VoronoiAdjacent G.centers (G.boundary.owner (G.next i)) a →
      G.boundary.owner (G.next i)∈q.val → a∈q.val →
      G.boundary.owner (G.next i)∈r.val → a∈r.val → (q=f)=(r=f) := by
    intro a q r hadj hmq haq hmr har
    apply propext
    constructor
    · rintro rfl
      exact hfixed a r hadj haq hmr har
    · rintro rfl
      exact hfixed a q hadj har hmq haq
  have hlabels := G.actualFace_labels_at_vertex G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    (fun q : G.Face => q=f) (G.boundary.owner (G.next i)) hglue g f hg hm
  exact Eq.mpr hlabels rfl

theorem true_ear_middle_not_guard (S : SupportedCycle G)
    (i : Fin G.boundary.count) (f : G.Face)
    (hf : f.val={G.boundary.owner i,G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))}) (j : Fin S.cycle.length) :
    S.support j≠G.next i := by
  intro hj
  have hs : S.supportFace j=f := G.face_at_true_ear_middle i f hf (S.supportFace j)
    (by simpa only [hj] using S.owner_mem j)
  have hi := S.first_mem j
  rw [hs,hf] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with h | h | h
  all_goals
    exact G.outer_owner_not_inner _ (h ▸ S.vertex_inner j)

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
