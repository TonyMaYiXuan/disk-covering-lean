module

public import DiskCovering.N17.Lower.Classification.B13OuterCaps

@[expose] public section

/-! Two local facts about the actual clipped Voronoi complex: an outer
four-edge cycle has a BBB face on each nonboundary chord; two triangles
whose outside edges are the two boundary edges at a site exhaust that
site's full link.  Both facts retain the original face witnesses. -/

namespace DiskCovering.N17.Lower.Classification.PreparedCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical

noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

structure EdgeQuadrilateral where
  a : Fin 17
  b : Fin 17
  c : Fin 17
  d : Fin 17
  ac_ne : a≠c
  bd_ne : b≠d
  ab : VoronoiAdjacent G.centers a b
  bc : VoronoiAdjacent G.centers b c
  cd : VoronoiAdjacent G.centers c d
  ad : VoronoiAdjacent G.centers a d

namespace EdgeQuadrilateral

variable {G} (Q : G.EdgeQuadrilateral)

def edgeAB : ActualEdge G.centers := ⟨s(Q.a,Q.b),by simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using Q.ab⟩
def edgeBC : ActualEdge G.centers := ⟨s(Q.b,Q.c),by simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using Q.bc⟩
def edgeCD : ActualEdge G.centers := ⟨s(Q.c,Q.d),by simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using Q.cd⟩
def edgeAD : ActualEdge G.centers := ⟨s(Q.a,Q.d),by simpa only [SimpleGraph.mem_edgeSet, actualLinkSkeleton, voronoiDualGraph] using Q.ad⟩

def chain : ActualEdge G.centers→ZMod 2 :=
  DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain Q.edgeAB+DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain Q.edgeBC+
    DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain Q.edgeCD+DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain Q.edgeAD

theorem chain_closed :
    (incidence (@actualEdgeSrc 17 G.centers) (@actualEdgeDst 17 G.centers)).mulVecLin
      Q.chain=0 := by
  rw [chain,map_add,map_add,map_add]
  funext v
  simp only [Pi.add_apply,DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singleton_incidence,Pi.zero_apply,
    edgeAB,edgeBC,edgeCD,edgeAD,Sym2.mem_iff]
  have hab := Q.ab.1
  have hbc := Q.bc.1
  have hcd := Q.cd.1
  have had := Q.ad.1
  have hac := Q.ac_ne
  have hbd := Q.bd_ne
  by_cases ha : v=Q.a <;> by_cases hb : v=Q.b <;>
    by_cases hc : v=Q.c <;> by_cases hd : v=Q.d
  all_goals simp_all
  all_goals exact ZMod.natCast_self 2

theorem chord_distinct : Q.edgeAD≠Q.edgeAB ∧ Q.edgeAD≠Q.edgeBC ∧ Q.edgeAD≠Q.edgeCD := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he := congrArg Subtype.val h
    change s(Q.a,Q.d)=s(Q.a,Q.b) at he
    rcases Sym2.eq_iff.mp he with ⟨_,hdb⟩ | ⟨hab,_⟩
    · exact Q.bd_ne hdb.symm
    · exact Q.ab.1 hab
  · intro h
    have he := congrArg Subtype.val h
    change s(Q.a,Q.d)=s(Q.b,Q.c) at he
    rcases Sym2.eq_iff.mp he with ⟨hab,_⟩ | ⟨hac,_⟩
    · exact Q.ab.1 hab
    · exact Q.ac_ne hac
  · intro h
    have he := congrArg Subtype.val h
    change s(Q.a,Q.d)=s(Q.c,Q.d) at he
    rcases Sym2.eq_iff.mp he with ⟨hac,_⟩ | ⟨had,_⟩
    · exact Q.ac_ne hac
    · exact Q.ad.1 had

theorem chain_at_chord : Q.chain Q.edgeAD=1 := by
  simp only [chain,Pi.add_apply,DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain,Q.chord_distinct.1,
    Q.chord_distinct.2.1,Q.chord_distinct.2.2,ite_false,ite_true,zero_add]

theorem chain_zero_at (v : Fin 17) (ha : v≠Q.a) (hb : v≠Q.b)
    (hc : v≠Q.c) (hd : v≠Q.d) (e : ActualEdge G.centers) (he : v∈e.val) : Q.chain e=0 := by
  have hab : e≠Q.edgeAB := by
    rintro rfl
    exact (show v=Q.a ∨ v=Q.b by simpa only [edgeAB,Sym2.mem_iff] using he).elim ha hb
  have hbc : e≠Q.edgeBC := by
    rintro rfl
    exact (show v=Q.b ∨ v=Q.c by simpa only [edgeBC,Sym2.mem_iff] using he).elim hb hc
  have hcd : e≠Q.edgeCD := by
    rintro rfl
    exact (show v=Q.c ∨ v=Q.d by simpa only [edgeCD,Sym2.mem_iff] using he).elim hc hd
  have had : e≠Q.edgeAD := by
    rintro rfl
    exact (show v=Q.a ∨ v=Q.d by simpa only [edgeAD,Sym2.mem_iff] using he).elim ha hd
  simp only [chain,Pi.add_apply,DiskCovering.N17.Lower.Classification.PreparedCover.EdgeTriangle.singletonChain,hab,hbc,hcd,had,ite_false,add_zero]

theorem chord_has_outer_face (S : SupportedCycle G)
    (ha : ¬G.InnerSite Q.a) (hb : ¬G.InnerSite Q.b)
    (hc : ¬G.InnerSite Q.c) (hd : ¬G.InnerSite Q.d)
    (hnonboundary : ¬G.BoundaryPair Q.a Q.d) :
    ∃ f : G.Face,Q.a∈f.val ∧ Q.d∈f.val ∧ ∀ v∈f.val,¬G.InnerSite v := by
  obtain ⟨coeff,hfill,_⟩ := G.cycle_filling Q.chain Q.chain_closed
  obtain ⟨color,hcolor⟩ := G.filling_constant_on_inner_incident_faces S coeff Q.chain hfill
    (by
      intro v hv e he
      exact Q.chain_zero_at v (fun h => ha (h ▸ hv)) (fun h => hb (h ▸ hv))
        (fun h => hc (h ▸ hv)) (fun h => hd (h ▸ hv)) e he)
  let faces := Finset.univ.filter (fun f : G.Face => Q.edgeAD.val∈f.linkTriangle.edges)
  have hcard : faces.card=2 := by
    have h := G.actualLink_pair_incidence G.normalized.no_three_collinear
      G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter Q.a Q.d Q.ad
    have hn : ({Q.a,Q.d}:Finset (Fin 17))∉G.boundaryEdges :=
      fun h => hnonboundary ((G.pair_mem_boundaryEdges Q.ad.1).mp h)
    simp only [faces,edgeAD,hn,ite_false] at h ⊢
    exact h
  by_contra hnone
  have hinner (f : G.Face) (hf : f∈faces) : ∃ v∈f.val,G.InnerSite v := by
    have hends := (f.linkTriangle_edge Q.a Q.d).mp (Finset.mem_filter.mp hf).2
    by_contra hn
    have hout : ∀ v∈f.val,¬G.InnerSite v := fun v hv hin => hn ⟨v,hv,hin⟩
    exact hnone ⟨f,hends.2.1,hends.2.2,hout⟩
  have hsum := actualFace_coeff_sum_at_edge coeff Q.chain hfill Q.edgeAD
  have hzero : (∑ f∈faces,coeff f)=0 := by
    calc
      _ = ∑ _f∈faces,color := Finset.sum_congr rfl (fun f hf => hcolor f (hinner f hf))
      _ = 0 := by
        simp only [Finset.sum_const,hcard,nsmul_eq_mul]
        have hz : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [hz, zero_mul]
  change (∑ f∈faces,coeff f)=Q.chain Q.edgeAD at hsum
  rw [hzero,Q.chain_at_chord] at hsum
  exact zero_ne_one hsum

end EdgeQuadrilateral

theorem face_pair_only_two {u v : Fin 17} (hne : u≠v)
    (f g : G.Face) (hfg : f≠g)
    (huf : u∈f.val) (hvf : v∈f.val) (hug : u∈g.val) (hvg : v∈g.val)
    (q : G.Face) (huq : u∈q.val) (hvq : v∈q.val) : q=f ∨ q=g := by
  by_contra hn
  have hqf : q.val≠f.val := fun h => hn (Or.inl (Subtype.ext h))
  have hqg : q.val≠g.val := fun h => hn (Or.inr (Subtype.ext h))
  have hfg' : f.val≠g.val := fun h => hfg (Subtype.ext h)
  have hsub : ({q.val,f.val,g.val}:Finset (Finset (Fin 17)))⊆
      voronoiPairFaces G.centers u v := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simp [voronoiPairFaces,q.property,huq,hvq]
    · simp [voronoiPairFaces,f.property,huf,hvf]
    · simp [voronoiPairFaces,g.property,hug,hvg]
  have hc := Finset.card_le_card hsub
  have hu := G.pair_face_card_le_two hne
  simp only [Finset.card_insert_of_notMem,Finset.mem_insert,Finset.mem_singleton,
    hqf,hqg,hfg',or_self,not_false_eq_true,Finset.card_singleton] at hc
  omega

/-- Two actual triangles close the entire boundary-site star. -/
theorem two_triangle_boundary_star (a b c d : Fin 17)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (hpab : G.BoundaryPair a b) (hpbc : G.BoundaryPair b c)
    (f g : G.Face) (hf : f.val={a,b,d}) (hg : g.val={b,c,d}) :
    ∀ q : G.Face,b∈q.val→q=f ∨ q=g := by
  have hfg : f≠g := by
    intro he
    have hmem : a∈g.val := by rw [←he,hf]; simp
    rw [hg] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton,hab,hac,had,or_false] at hmem
  have hbf : b∈f.val := by rw [hf]; simp
  have hbg : b∈g.val := by rw [hg]; simp
  have hdf : d∈f.val := by rw [hf]; simp
  have hdg : d∈g.val := by rw [hg]; simp
  have hclosed (x : Fin 17) (q : G.Face)
      (hedge : VoronoiAdjacent G.centers b x)
      (hbq : b∈q.val) (hxq : x∈q.val)
      (r : G.Face) (hbr : b∈r.val) (hxr : x∈r.val)
      (hq : q=f ∨ q=g) : r=f ∨ r=g := by
    rcases hq with hqf | hqg <;> subst q
    · rw [hf] at hxq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxq
      rcases hxq with rfl | rfl | rfl
      · exact Or.inl (G.boundary_pair_face_unique hab hpab r f hxr hbr
          (by rw [hf]; simp) hbf)
      · exact False.elim (hedge.1 rfl)
      · exact G.face_pair_only_two hbd f g hfg hbf hdf hbg hdg r hbr hxr
    · rw [hg] at hxq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxq
      rcases hxq with rfl | rfl | rfl
      · exact False.elim (hedge.1 rfl)
      · exact Or.inr (G.boundary_pair_face_unique hbc hpbc r g hbr hxr
          hbg (by rw [hg]; simp))
      · exact G.face_pair_only_two hbd f g hfg hbf hdf hbg hdg r hbr hxr
  intro q hbq
  have hlabel := G.actualFace_labels_at_vertex G.normalized.no_three_collinear
    G.normalized.no_four_cocircular G.normalized.no_boundary_circumcenter
    (fun q : G.Face => q=f ∨ q=g) b (by
      intro x q r hedge hbq hxq hbr hxr
      apply propext
      exact ⟨hclosed x q hedge hbq hxq r hbr hxr,
        hclosed x r hedge hbr hxr q hbq hxq⟩) q f hbq hbf
  exact Eq.mpr hlabel (Or.inl rfl)

end
end DiskCovering.N17.Lower.Classification.PreparedCover
