module

public import DiskCovering.N17.Lower.Classification.OuterFourCycle
meta import DiskCovering.N17.Lower.Classification.OuterFourCycle
public import DiskCovering.N17.Lower.Classification.B13EarCapacity
meta import DiskCovering.N17.Lower.Classification.B13EarCapacity

@[expose] public section

/-! Span-three chords are impossible before excluding two-guard ears.
Their actual four-edge filling gives an outer face.  The outer triangle
theorem supplies its other triangle, and the two actual triangles close
one endpoint's full link.  The resulting true ear has at most one guard,
contradicting the already established F/Q budget. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.N17.Lower.Classification.PreparedCover

namespace B13SpanIndices

open DiskCovering.N17.Lower.Classification.B13EarIndices

theorem four_distinct : ∀ i : Fin 13,
    i.val≠next i.val ∧ i.val≠next (next i.val) ∧ i.val≠next (next (next i.val)) ∧
    next i.val≠next (next i.val) ∧ next i.val≠next (next (next i.val)) ∧
    next (next i.val)≠next (next (next i.val)) := by native_decide

theorem three_not_boundary : ∀ i : Fin 13,
    ¬OneNear 13 i.val (next (next (next i.val))) := by
  unfold OneNear
  native_decide

theorem three_common_neighbor : ∀ i k : Fin 13,
    k.val≠i.val → k.val≠next (next (next i.val)) →
    ThreeNear 13 i.val k.val → ThreeNear 13 (next (next (next i.val))) k.val →
    k.val=next i.val ∨ k.val=next (next i.val) := by
  unfold ThreeNear TwoNear OneNear
  native_decide

end B13SpanIndices

noncomputable section

open scoped Classical

namespace PreparedCover
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable {ρ : ℝ} (G : PreparedCover ρ)

theorem thirteen_four_distinct (hB : G.boundary.count=13) (i : Fin G.boundary.count) :
    i≠G.next i ∧ i≠G.next (G.next i) ∧ i≠G.next (G.next (G.next i)) ∧
    G.next i≠G.next (G.next i) ∧ G.next i≠G.next (G.next (G.next i)) ∧
    G.next (G.next i)≠G.next (G.next (G.next i)) := by
  have hn := DiskCovering.N17.Lower.Classification.B13SpanIndices.four_distinct ⟨i.val,by simpa only [hB] using i.isLt⟩
  simp only [DiskCovering.N17.Lower.Classification.B13EarIndices.next] at hn
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    have hv := congrArg Fin.val h
    simp only [PreparedCover.next,Fin.val_mk,hB] at hv
    tauto

theorem boundary_pair_oneNear (i j : Fin G.boundary.count)
    (hne : i≠j) (hp : G.BoundaryPair (G.boundary.owner i) (G.boundary.owner j)) :
    OneNear G.boundary.count i.val j.val := by
  obtain ⟨k,h | h⟩ := (G.boundaryPair_iff_neighbors (G.boundary.owner_injective.ne hne)).mp hp
  · have hi := G.boundary.owner_injective h.1
    have hj := G.boundary.owner_injective h.2
    exact Or.inl (congrArg Fin.val (hj.trans (congrArg G.next hi.symm)))
  · have hj := G.boundary.owner_injective h.1
    have hi := G.boundary.owner_injective h.2
    exact Or.inr (congrArg Fin.val (hi.trans (congrArg G.next hj.symm)))

theorem thirteen_chord3_not_boundary (hB : G.boundary.count=13) (i : Fin G.boundary.count) :
    ¬G.BoundaryPair (G.boundary.owner i)
      (G.boundary.owner (G.next (G.next (G.next i)))) := by
  intro hp
  have h := G.boundary_pair_oneNear i (G.next (G.next (G.next i)))
    (G.thirteen_four_distinct hB i).2.2.1 hp
  have hn := DiskCovering.N17.Lower.Classification.B13SpanIndices.three_not_boundary ⟨i.val,by simpa only [hB] using i.isLt⟩
  apply hn
  simpa only [PreparedCover.next,Fin.val_mk,hB,DiskCovering.N17.Lower.Classification.B13EarIndices.next] using h

theorem outer_face_at_three_chord (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (f : G.Face)
    (hi : G.boundary.owner i∈f.val)
    (hd : G.boundary.owner (G.next (G.next (G.next i)))∈f.val)
    (hout : ∀ v∈f.val,¬G.InnerSite v) :
    f.val={G.boundary.owner i,G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next (G.next i)))} ∨
    f.val={G.boundary.owner i,G.boundary.owner (G.next (G.next i)),
      G.boundary.owner (G.next (G.next (G.next i)))} := by
  let d := G.next (G.next (G.next i))
  have hne := G.boundary.owner_injective.ne (G.thirteen_four_distinct hB i).2.2.1
  have hs := f.linkTriangle.third_spec (actualLinkSkeleton G.centers)
    (f.linkTriangle_valid G.normalized.no_three_collinear) _ _ hne
    (by simpa only [f.linkTriangle_vertices] using hi)
    (by simpa only [f.linkTriangle_vertices] using hd)
  let v := f.linkTriangle.thirdVertex (G.boundary.owner i) (G.boundary.owner d)
  have hv : v∈f.val := by simpa only [f.linkTriangle_vertices] using hs.1
  have hvout : v∈unitBoundaryCells G.centers := by
    simpa only [InnerSite,not_not] using hout v hv
  obtain ⟨k,hk⟩ := (G.boundary.owner_range v).mp hvout
  have hik : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hi
    · simpa only [f.linkTriangle_vertices,hk] using hv
  have hdk : VoronoiAdjacent G.centers (G.boundary.owner d) (G.boundary.owner k) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear)
    · simpa only [hk] using hs.2.2.1.symm
    · simpa only [f.linkTriangle_vertices] using hd
    · simpa only [f.linkTriangle_vertices,hk] using hv
  let i' : Fin 13 := ⟨i.val,by simpa only [hB] using i.isLt⟩
  let k' : Fin 13 := ⟨k.val,by simpa only [hB] using k.isLt⟩
  have hki : k'.val≠i'.val := by
    intro he
    exact hik.1 (congrArg G.boundary.owner (Fin.ext he.symm))
  have hkd : k'.val≠DiskCovering.N17.Lower.Classification.B13EarIndices.next (DiskCovering.N17.Lower.Classification.B13EarIndices.next (DiskCovering.N17.Lower.Classification.B13EarIndices.next i'.val)) := by
    intro he
    have he' : k=d := Fin.ext (by simpa only [d,PreparedCover.next,Fin.val_mk,hB,
      DiskCovering.N17.Lower.Classification.B13EarIndices.next,i',k'] using he)
    exact hdk.1 (congrArg G.boundary.owner he'.symm)
  have hmiddle := DiskCovering.N17.Lower.Classification.B13SpanIndices.three_common_neighbor i' k' hki hkd
    (by simpa only [hB,i',k'] using G.outer_edge_threeNear hB i k hik)
    (by simpa only [hB,d,PreparedCover.next,Fin.val_mk,DiskCovering.N17.Lower.Classification.B13EarIndices.next,i',k'] using
      G.outer_edge_threeNear hB d k hdk)
  have heq : f.val={G.boundary.owner i,G.boundary.owner d,v} := by
    simpa only [f.linkTriangle_vertices] using hs.2.2.2
  rcases hmiddle with hm | hm
  · have hkm : k=G.next i := Fin.ext (by
      simpa only [PreparedCover.next,Fin.val_mk,hB,DiskCovering.N17.Lower.Classification.B13EarIndices.next,i',k'] using hm)
    left
    rw [heq,←hk,hkm]
    exact congrArg (insert (G.boundary.owner i)) (Finset.pair_comm _ _)
  · have hkm : k=G.next (G.next i) := Fin.ext (by
      simpa only [PreparedCover.next,Fin.val_mk,hB,DiskCovering.N17.Lower.Classification.B13EarIndices.next,i',k'] using hm)
    right
    rw [heq,←hk,hkm]
    exact congrArg (insert (G.boundary.owner i)) (Finset.pair_comm _ _)

theorem two_triangle_boundary_star_no_guard
    (S : SupportedCycle G) (a b c d : Fin 17)
    (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (hpab : G.BoundaryPair a b) (hpbc : G.BoundaryPair b c)
    (ha : ¬G.InnerSite a) (hb : ¬G.InnerSite b)
    (hc : ¬G.InnerSite c) (hd : ¬G.InnerSite d)
    (f g : G.Face) (hf : f.val={a,b,d}) (hg : g.val={b,c,d})
    (j : Fin S.cycle.length) : G.boundary.owner (S.support j)≠b := by
  intro hj
  have hmem : b∈(S.supportFace j).val := by simpa only [hj] using S.owner_mem j
  have hcases := G.two_triangle_boundary_star a b c d hab hac had hbc hbd hcd
    hpab hpbc f g hf hg (S.supportFace j) hmem
  have hv := S.first_mem j
  rcases hcases with he | he
  · rw [he,hf] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he | he | he
    · exact ha (he ▸ S.vertex_inner j)
    · exact hb (he ▸ S.vertex_inner j)
    · exact hd (he ▸ S.vertex_inner j)
  · rw [he,hg] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he | he | he
    · exact hb (he ▸ S.vertex_inner j)
    · exact hc (he ▸ S.vertex_inner j)
    · exact hd (he ▸ S.vertex_inner j)

theorem thirteen_no_span_three (hB : G.boundary.count=13) (i : Fin G.boundary.count) :
    ¬VoronoiAdjacent G.centers (G.boundary.owner i)
      (G.boundary.owner (G.next (G.next (G.next i)))) := by
  intro hedge
  obtain ⟨S⟩ := G.supported_cycle_exists
  have hidx := G.thirteen_four_distinct hB i
  let a := G.boundary.owner i
  let b := G.boundary.owner (G.next i)
  let c := G.boundary.owner (G.next (G.next i))
  let d := G.boundary.owner (G.next (G.next (G.next i)))
  have hab : a≠b := G.boundary.owner_injective.ne hidx.1
  have hac : a≠c := G.boundary.owner_injective.ne hidx.2.1
  have had : a≠d := G.boundary.owner_injective.ne hidx.2.2.1
  have hbc : b≠c := G.boundary.owner_injective.ne hidx.2.2.2.1
  have hbd : b≠d := G.boundary.owner_injective.ne hidx.2.2.2.2.1
  have hcd : c≠d := G.boundary.owner_injective.ne hidx.2.2.2.2.2
  let Q : G.EdgeQuadrilateral := ⟨a,b,c,d,hac,hbd,
    G.boundary_step_adj i,G.boundary_step_adj (G.next i),
    G.boundary_step_adj (G.next (G.next i)),hedge⟩
  obtain ⟨f,haf,hdf,hout⟩ := Q.chord_has_outer_face S
    (G.outer_owner_not_inner _) (G.outer_owner_not_inner _)
    (G.outer_owner_not_inner _) (G.outer_owner_not_inner _)
    (G.thirteen_chord3_not_boundary hB i)
  rcases G.outer_face_at_three_chord hB i f haf hdf hout with hf | hf
  · have hear : G.IsEar (G.next i) := by
      apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
        (f.linkTriangle_valid G.normalized.no_three_collinear) hbd
      · rw [f.linkTriangle_vertices,hf]; simp [b]
      · rw [f.linkTriangle_vertices,hf]; simp [d]
    obtain ⟨g,hg⟩ := G.thirteen_ear_face_exists hB (G.next i) hear
    obtain ⟨j,hj⟩ := (S.ear_endpoints_guards hB (G.next i) hear).1
    have hno := G.two_triangle_boundary_star_no_guard S a b c d hab hac had hbc hbd hcd
      (G.boundaryPair_next i) (G.boundaryPair_next (G.next i))
      (G.outer_owner_not_inner _) (G.outer_owner_not_inner _)
      (G.outer_owner_not_inner _) (G.outer_owner_not_inner _) f g hf hg j
    exact hno (by simp only [hj,b])
  · have hear : G.IsEar i := by
      apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
        (f.linkTriangle_valid G.normalized.no_three_collinear) hac
      · rw [f.linkTriangle_vertices,hf]; simp [a]
      · rw [f.linkTriangle_vertices,hf]; simp [c]
    obtain ⟨g,hg⟩ := G.thirteen_ear_face_exists hB i hear
    obtain ⟨j,hj⟩ := (S.ear_endpoints_guards hB i hear).2
    have hpdc : G.BoundaryPair d c := by
      obtain ⟨q,hq,hqc,hqd⟩ := G.boundaryPair_next (G.next (G.next i))
      exact ⟨q,hq,hqd,hqc⟩
    have hpcb : G.BoundaryPair c b := by
      obtain ⟨q,hq,hqb,hqc⟩ := G.boundaryPair_next (G.next i)
      exact ⟨q,hq,hqc,hqb⟩
    have hf' : f.val={d,c,a} := by
      rw [hf]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton,a,c,d]
      tauto
    have hg' : g.val={c,b,a} := by
      rw [hg]
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton,a,b,c]
      tauto
    have hno := G.two_triangle_boundary_star_no_guard S d c b a
      hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm hpdc hpcb
      (G.outer_owner_not_inner _) (G.outer_owner_not_inner _)
      (G.outer_owner_not_inner _) (G.outer_owner_not_inner _) f g hf' hg' j
    exact hno (by simp only [hj,c])

/-- All remaining BB adjacencies have cyclic span one or two. -/
theorem thirteen_outer_edge_twoNear (hB : G.boundary.count=13)
    (i j : Fin G.boundary.count)
    (hedge : VoronoiAdjacent G.centers (G.boundary.owner i) (G.boundary.owner j)) :
    TwoNear G.boundary.count i.val j.val := by
  rcases G.outer_edge_threeNear hB i j hedge with h | h | h
  · exact h
  · have he : j=G.next (G.next (G.next i)) := by
      apply Fin.ext
      simp only [PreparedCover.next,Fin.val_mk,hB] at h ⊢
      omega
    exact False.elim (G.thirteen_no_span_three hB i (he ▸ hedge))
  · have he : i=G.next (G.next (G.next j)) := by
      apply Fin.ext
      simp only [PreparedCover.next,Fin.val_mk,hB] at h ⊢
      omega
    have hsym : VoronoiAdjacent G.centers (G.boundary.owner j) (G.boundary.owner i) := by
      obtain ⟨hne,p,hpi,hpj⟩ := hedge
      exact ⟨hne.symm,p,hpj,hpi⟩
    exact False.elim (G.thirteen_no_span_three hB j (he ▸ hsym))

end PreparedCover
end
end DiskCovering.N17.Lower.Classification
