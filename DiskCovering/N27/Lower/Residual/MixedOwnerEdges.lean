module

public import DiskCovering.N27.Lower.Residual.OwnerArcTriangles

@[expose] public section

/-! A physical OO edge belongs to at most one actual mixed face.  A short
internal chord already has a selected owner-only face on its short side;
an original boundary edge has its unique original incident face. -/
namespace DiskCovering.N27.Lower.Residual.OwnerArcFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.N27.Lower.Geometry.FiniteTriangleFan DiskCovering.Geometry.FiniteComplex.FiniteTriangleFan
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

theorem selected_face_on_chord (hB : C.ownerCycle.count≤18)
    (start : Fin C.ownerCycle.count) {length : ℕ} (hl : length≤4)
    (hlower : 2≤length) (hlt : length<C.ownerCycle.count)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length)) :
    ∃ f∈(filling C start length chord).faces,
      site C start 0∈f.val ∧ site C start length∈f.val := by
  let F := filling C start length chord
  let e := C.actualPairEdge (site C start 0) (site C start length) chord
  let S := F.faces.filter (fun f => e.val∈f.linkTriangle.edges)
  let u : Fin (length+1) := ⟨0,by omega⟩
  let v : Fin (length+1) := ⟨length,by omega⟩
  have hring : ringPair u v := by
    right
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [u,v]
    exact Nat.mod_self _
  have he : F.chain e=1 :=
    (arc_chain_ring C hB start hl hlower hlt chord u v chord).trans (ite_eq_left hring)
  have hp := F.edge_parity e
  have hne : S.Nonempty := by
    by_contra hn
    have hz : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (S.card : ZMod 2)=F.chain e at hp
    rw [hz,Finset.card_empty,he] at hp
    exact zero_ne_one hp
  obtain ⟨f,hf⟩ := hne
  have hfp := (Finset.mem_filter.mp hf).2
  refine ⟨f,(Finset.mem_filter.mp hf).1,?_⟩
  exact ((f.linkTriangle_edge _ _).mp hfp).2

theorem mixed_unique_on_arc (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (start : Fin C.ownerCycle.count)
    {length : ℕ} (hl : length≤4) (hlower : 0<length) (hlt : length<C.ownerCycle.count)
    (hcount : length+1<(supporters C).card)
    (f g : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C)
    (hfa : site C start 0∈f.val.val) (hfb : site C start length∈f.val.val)
    (hga : site C start 0∈g.val.val) (hgb : site C start length∈g.val.val) : f=g := by
  have hinj := arc_site_injective C hB start hl hlt
  have hne : site C start 0≠site C start length := by
    intro h
    have he : (⟨0,by omega⟩ : Fin (length+1))=⟨length,by omega⟩ := hinj h
    have hv := congrArg Fin.val he
    dsimp only at hv
    omega
  by_cases hone : length=1
  · subst length
    have hf : s(C.ownerCycle.owner start,C.ownerCycle.owner (C.ownerCycle.next start))∈
        f.val.linkTriangle.edges := by
      apply (f.val.linkTriangle_edge _ _).mpr
      simpa only [site,index_zero,index_succ] using And.intro hne (And.intro hfa hfb)
    have hg : s(C.ownerCycle.owner start,C.ownerCycle.owner (C.ownerCycle.next start))∈
        g.val.linkTriangle.edges := by
      apply (g.val.linkTriangle_edge _ _).mpr
      simpa only [site,index_zero,index_succ] using And.intro hne (And.intro hga hgb)
    have hfu := (C.actualLink_boundary_face_unique start).choose_spec.2 f.val hf
    have hgu := (C.actualLink_boundary_face_unique start).choose_spec.2 g.val hg
    exact Subtype.ext (hfu.trans hgu.symm)
  · have htwo : 2≤length := by omega
    have chord := C.face_adjacency f.val hfa hfb hne
    obtain ⟨q,hq,hqa,hqb⟩ := selected_face_on_chord C hB start hl htwo hlt chord
    have howner : q.val⊆C.owners :=
      (supported_on_arc C ha start length chord hcount q hq).trans
        (vertices_owners C start length)
    have hqf : f.val≠q := by
      intro h
      obtain ⟨v,hv⟩ := f.property.2
      have hv' := Finset.mem_sdiff.mp hv
      exact hv'.2 (howner (h ▸ hv'.1))
    have hqg : g.val≠q := by
      intro h
      obtain ⟨v,hv⟩ := g.property.2
      have hv' := Finset.mem_sdiff.mp hv
      exact hv'.2 (howner (h ▸ hv'.1))
    let e := C.actualPairEdge (site C start 0) (site C start length) chord
    have hpair := C.actualEdge_faces_eq_pair e f.val q hqf
      ((f.val.linkTriangle_edge _ _).mpr ⟨hne,hfa,hfb⟩)
      ((q.linkTriangle_edge _ _).mpr ⟨hne,hqa,hqb⟩)
    have hgm : g.val∈({f.val,q} : Finset C.Face) := by
      rw [← hpair]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (g.val.linkTriangle_edge _ _).mpr ⟨hne,hga,hgb⟩⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hgm
    rcases hgm with h|h
    · exact (Subtype.ext h).symm
    · exact False.elim (hqg h)

theorem mixed_owner_pair_unique (hB : C.ownerCycle.count≤18)
    (ha : C.outsideBlock.card=0) (hcount : 6≤(supporters C).card)
    (u v : Fin C.ownerCycle.count) (huv : u≠v)
    (hspan : Classification.ShortPaths.cyclicSpan u v≤4)
    (f g : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C)
    (hfu : C.ownerCycle.owner u∈f.val.val) (hfv : C.ownerCycle.owner v∈f.val.val)
    (hgu : C.ownerCycle.owner u∈g.val.val) (hgv : C.ownerCycle.owner v∈g.val.val) : f=g := by
  have hlower := C.ownerCycle_count_ge_fourteen
  obtain ⟨length,hpos,hcase⟩ := DiskCovering.N27.Lower.Residual.OwnerArcData.short_arc hB hlower u v huv hspan
  have hl : length.val≤4 := by have := length.isLt; omega
  have hlt : length.val<C.ownerCycle.count := by omega
  have hpaid : length.val+1<(supporters C).card := by omega
  rcases hcase with h|h
  · apply mixed_unique_on_arc C hB ha u hl hpos hlt hpaid f g
    · exact hfu
    · rw [show site C u length.val = C.ownerCycle.owner v from congrArg C.ownerCycle.owner h]
      exact hfv
    · exact hgu
    · rw [show site C u length.val = C.ownerCycle.owner v from congrArg C.ownerCycle.owner h]
      exact hgv
  · apply mixed_unique_on_arc C hB ha v hl hpos hlt hpaid f g
    · exact hfv
    · rw [show site C v length.val = C.ownerCycle.owner u from congrArg C.ownerCycle.owner h]
      exact hfu
    · exact hgv
    · rw [show site C v length.val = C.ownerCycle.owner u from congrArg C.ownerCycle.owner h]
      exact hgu

end
end DiskCovering.N27.Lower.Residual.OwnerArcFilling
