module

public import DiskCovering.N27.Lower.Classification.AvoidingChains

@[expose] public section

/-!
Local parity of actual face fillings.  A filling whose boundary at v is
exactly va + vb gives a path from a to b in the link of its actual selected
triangles.  The proof uses actual triangle incidence counts and the public
two-odd-vertices theorem, allowing disconnected extra cycle components.
-/

namespace DiskCovering.N27.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

theorem actualPairEdge_right_injective {v a b : Fin C.siteCount}
    (ha : (actualLinkSkeleton C.centers).Adj v a)
    (hb : (actualLinkSkeleton C.centers).Adj v b)
    (he : C.actualPairEdge v a ha = C.actualPairEdge v b hb) : a = b := by
  have hp : s(v,a) = s(v,b) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hp with ⟨_,hab⟩ | ⟨hvb,hav⟩
  · exact hab
  · exact hav.trans hvb

end ActualCompetitor

namespace NonownerFilling

variable {R : ℝ} {C : ActualCompetitor R} (F : NonownerFilling C)

def link (v : Fin C.siteCount) : SimpleGraph (Fin C.siteCount) :=
  triangleLinkGraph (fun f : ↥F.faces => f.val.linkTriangle) v

theorem link_degree_card (v a : Fin C.siteCount) (hva : v ≠ a) :
    (F.link v).degree a = (F.faces.filter (fun f => v ∈ f.val ∧ a ∈ f.val)).card := by
  have hd := triangleLink_degree (fun f : ↥F.faces => f.val.linkTriangle)
    (actualLinkSkeleton C.centers) v a hva
    (fun f => f.val.linkTriangle_valid C.prepared.general_position.no_three)
    (by
      intro f g hfg
      apply Subtype.ext
      apply Subtype.ext
      simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using hfg)
  let S : Finset ↥F.faces := Finset.univ.filter
    (fun f => v ∈ f.val.linkTriangle.vertices ∧ a ∈ f.val.linkTriangle.vertices)
  have himage : S.image Subtype.val = F.faces.filter (fun f => v ∈ f.val ∧ a ∈ f.val) := by
    ext f
    constructor
    · intro hf
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      have h := (Finset.mem_filter.mp hg).2
      exact Finset.mem_filter.mpr ⟨g.property,
        by simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using h⟩
    · intro hf
      have h := Finset.mem_filter.mp hf
      let g : ↥F.faces := ⟨f,h.1⟩
      refine Finset.mem_image.mpr ⟨g,?_,rfl⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa only [ActualFaceGeometry.Face.linkTriangle_vertices] using h.2⟩
  have hcard := Finset.card_image_of_injective S (@Subtype.val_injective _ _)
  rw [himage] at hcard
  exact hd.trans hcard.symm

theorem link_degree_self (v : Fin C.siteCount) : (F.link v).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := ((F.link v).mem_neighborFinset v a).mp ha
  exact h.2.1 rfl

theorem link_degree_le_two (v a : Fin C.siteCount) : (F.link v).degree a ≤ 2 := by
  by_cases hva : v = a
  · subst a
    rw [F.link_degree_self]
    omega
  rw [F.link_degree_card v a hva]
  have hsub : F.faces.filter (fun f => v ∈ f.val ∧ a ∈ f.val) ⊆
      Finset.univ.filter (fun f : C.Face => s(v,a) ∈ f.linkTriangle.edges) := by
    intro f hf
    have h := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f.linkTriangle_edge v a).mpr ⟨hva,h⟩⟩
  apply (Finset.card_le_card hsub).trans
  rw [actualLink_pair_faces_card C.centers v a hva]
  exact voronoiPairFaces_card_le_two C.centers C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three hva

theorem link_degree_parity (v a : Fin C.siteCount)
    (hva : (actualLinkSkeleton C.centers).Adj v a) :
    ((F.link v).degree a : ZMod 2) = F.chain (C.actualPairEdge v a hva) := by
  rw [F.link_degree_card v a hva.1]
  have hset : F.faces.filter (fun f => v ∈ f.val ∧ a ∈ f.val) =
      F.faces.filter (fun f => (C.actualPairEdge v a hva).val ∈ f.linkTriangle.edges) := by
    ext f
    simp only [Finset.mem_filter,DiskCovering.N27.Lower.Classification.ActualCompetitor.actualPairEdge,ActualFaceGeometry.Face.linkTriangle_edge]
    exact ⟨fun ⟨hf,hv,ha⟩ => ⟨hf,hva.1,hv,ha⟩,
      fun ⟨hf,_,hv,ha⟩ => ⟨hf,hv,ha⟩⟩
  rw [hset]
  exact F.edge_parity (C.actualPairEdge v a hva)

/-- The selected actual triangles have degree one exactly at the two
named local boundary ends, hence their original link connects those ends. -/
theorem link_reachable_of_local_boundary (v a b : Fin C.siteCount)
    (hva : (actualLinkSkeleton C.centers).Adj v a)
    (hvb : (actualLinkSkeleton C.centers).Adj v b) (hab : a ≠ b)
    (hlocal : ∀ e : ActualEdge C.centers, v ∈ e.val →
      F.chain e = C.edgeIndicator (C.actualPairEdge v a hva) e +
        C.edgeIndicator (C.actualPairEdge v b hvb) e) :
    (F.link v).Reachable a b := by
  let ea := C.actualPairEdge v a hva
  let eb := C.actualPairEdge v b hvb
  have heab : ea ≠ eb := fun he => hab (C.actualPairEdge_right_injective hva hvb he)
  have hca : F.chain ea = 1 := by
    have h := hlocal ea (by simp [ea,DiskCovering.N27.Lower.Classification.ActualCompetitor.actualPairEdge])
    simpa [DiskCovering.N27.Lower.Classification.ActualCompetitor.edgeIndicator,ea,eb,heab,Ne.symm heab] using h
  have hda : (F.link v).degree a = 1 := by
    have hp := F.link_degree_parity v a hva
    rw [hca] at hp
    have hle := F.link_degree_le_two v a
    by_contra hne
    have hcases : (F.link v).degree a = 0 ∨ (F.link v).degree a = 2 := by omega
    rcases hcases with h | h
    · rw [h,Nat.cast_zero] at hp
      exact zero_ne_one hp
    · have htwo : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h,htwo] at hp
      exact zero_ne_one hp
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.reachable_of_only_two_odd (F.link v) a b
  · rw [hda]
    exact ⟨0,by norm_num⟩
  · intro x hx
    have hdx : (F.link v).degree x = 1 := by
      obtain ⟨k,hk⟩ := hx
      have hle := F.link_degree_le_two v x
      omega
    have hvx : v ≠ x := by
      intro he
      subst x
      rw [F.link_degree_self] at hdx
      omega
    have hcard : 0 < (F.faces.filter (fun f => v ∈ f.val ∧ x ∈ f.val)).card := by
      rw [← F.link_degree_card v x hvx,hdx]
      omega
    obtain ⟨f,hf⟩ := Finset.card_pos.mp hcard
    have hp := (Finset.mem_filter.mp hf).2
    have hvxAdj := C.face_adjacency f hp.1 hp.2 hvx
    let ex := C.actualPairEdge v x hvxAdj
    have hpx : (1 : ZMod 2) = F.chain ex := by
      simpa only [hdx,Nat.cast_one] using F.link_degree_parity v x hvxAdj
    by_cases hxa : ex = ea
    · exact Or.inl (C.actualPairEdge_right_injective hvxAdj hva hxa)
    by_cases hxb : ex = eb
    · exact Or.inr (C.actualPairEdge_right_injective hvxAdj hvb hxb)
    have hzero : F.chain ex = 0 := by
      have h := hlocal ex (by simp [ex,DiskCovering.N27.Lower.Classification.ActualCompetitor.actualPairEdge])
      change F.chain ex = C.edgeIndicator ea ex + C.edgeIndicator eb ex at h
      simpa only [DiskCovering.N27.Lower.Classification.ActualCompetitor.edgeIndicator,Ne.symm hxa,Ne.symm hxb,
        ite_false,add_zero] using h
    exact False.elim (one_ne_zero (hpx.trans hzero))


end NonownerFilling
end
end DiskCovering.N27.Lower.Classification
