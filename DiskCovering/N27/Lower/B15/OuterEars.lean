module

public import DiskCovering.N27.Lower.B15.DeepColors
meta import DiskCovering.N27.Lower.B15.DeepColors

@[expose] public section


/-!
The 122 ear exclusions apply to actual ears.  At a boundary owner, an
ear joins the two ends of its connected actual link, so that owner has
no shell neighbour.  The support word therefore selects one of the
maintained ear sources.  The two-edge owner span bound then removes
every owner chord.  All labels refer to the same competitor.
-/
namespace DiskCovering.N27.Lower.B15.Classification
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.N27.Lower.Residual DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0

namespace ActualNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : ActualNineShellDiagram C)

theorem owner_next_prev (_D : ActualNineShellDiagram C) (i : Fin 15) : ownerNext (ownerPrev i)=i := by
  have h : ∀ i : Fin 15, ownerNext (ownerPrev i)=i := by native_decide
  exact h i

theorem owner_prev_next (_D : ActualNineShellDiagram C) (i : Fin 15) : ownerPrev (ownerNext i)=i := by
  have h : ∀ i : Fin 15, ownerPrev (ownerNext i)=i := by native_decide
  exact h i

theorem owner_next_ne (_D : ActualNineShellDiagram C) (i : Fin 15) : i≠ownerNext i := by
  have h : ∀ i : Fin 15, i≠ownerNext i := by native_decide
  exact h i

theorem owner_prev_ne (_D : ActualNineShellDiagram C) (i : Fin 15) : ownerPrev i≠i := by
  have h : ∀ i : Fin 15, ownerPrev i≠i := by native_decide
  exact h i

theorem owner_step_cells (i : Fin 15) : ∃ p, sqNorm p=1 ∧
    VoronoiCell C.centers (D.owner i) p ∧
    VoronoiCell C.centers (D.owner (ownerNext i)) p := by
  let k := Residual.CompetitorGeometry.cycleIndex C D.count
    (Elimination.Residual.B15SupportRelabel.anchor D.relabel i)
  refine ⟨C.ownerCycle.switch k,C.ownerCycle.switch_unit k,?_⟩
  have h := C.ownerCycle.switch_cells k
  have hn := Residual.CompetitorGeometry.cycleIndex_next C D.count
    (Elimination.Residual.B15SupportRelabel.anchor D.relabel i)
  change C.ownerCycle.next k=Residual.CompetitorGeometry.cycleIndex C D.count
    (Elimination.Residual.B15SupportRelabel.nextOwner (Elimination.Residual.B15SupportRelabel.anchor D.relabel i)) at hn
  rw [hn] at h
  have hnext : ownerNext i = Elimination.Residual.B15SupportRelabel.nextOwner i := rfl
  rw [hnext, D.owner_binding,D.owner_binding]
  rcases Elimination.Residual.B15SupportRelabel.owner_edge D.relabel i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha, hb, Residual.CompetitorGeometry.owner, Residual.CompetitorGeometry.owner]
    exact h
  · rw [ha, hb, Residual.CompetitorGeometry.owner, Residual.CompetitorGeometry.owner]
    exact h.symm

theorem owner_step_adj (i : Fin 15) :
    VoronoiAdjacent C.centers (D.owner i) (D.owner (ownerNext i)) := by
  obtain ⟨p,_,ha,hb⟩ := D.owner_step_cells i
  exact ⟨fun he => D.owner_next_ne i (D.owner_injective he),p,ha,hb⟩

theorem owner_step_boundary (i : Fin 15) :
    ({D.owner i,D.owner (ownerNext i)} : Finset (Fin C.siteCount))∈C.ownerBoundaryPairs :=
  (C.pair_mem_ownerBoundaryPairs_iff (D.owner_step_adj i).1).mpr (D.owner_step_cells i)

theorem owner_step_face_unique (i : Fin 15) (f g : C.Face)
    (hf : D.owner i∈f.val ∧ D.owner (ownerNext i)∈f.val)
    (hg : D.owner i∈g.val ∧ D.owner (ownerNext i)∈g.val) : f=g := by
  obtain ⟨p,hp,ha,hb⟩ := D.owner_step_cells i
  exact DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique C.prepared.normalizedCover
    (D.owner_step_adj i).1 hp ha hb f g hf.1 hf.2 hg.1 hg.2

/-- An actual owner ear isolates its middle owner from every shell site.
The proof uses connectivity of the complete actual link, not a drawing
or an assumed cyclic ordering of its nonboundary neighbours. -/
theorem ear_middle_unused (i : Fin 15) (f : C.Face)
    (hf : f.val={D.owner (ownerPrev i),D.owner i,D.owner (ownerNext i)}) :
    ∀ j : Fin 9, Elimination.Residual.B15SupportTargets.support D.word j≠i := by
  let ends : Finset (Fin C.siteCount) := {D.owner (ownerPrev i),D.owner (ownerNext i)}
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun g : C.Face => g.linkTriangle) (D.owner i)).Adj a b)
      (ha : a∈ends) : b∈ends := by
    obtain ⟨_hne,hao,hbo,g,hog,hag,hbg⟩ := hab
    simp only [DiskCovering.N27.Lower.Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hog hag hbg
    have hgf : g=f := by
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · apply D.owner_step_face_unique (ownerPrev i) g f
        · simpa only [D.owner_next_prev] using And.intro hag hog
        · rw [D.owner_next_prev,hf]; simp
      · apply D.owner_step_face_unique i g f
        · exact ⟨hog,hag⟩
        · rw [hf]; simp
    rw [hgf,hf] at hbg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hbg
    rcases hbg with h | h | h
    · simp [ends,h]
    · exact False.elim (hbo h)
    · simp [ends,h]
  have hwalk {a b : Fin C.siteCount}
      (p : (triangleLinkGraph (fun g : C.Face => g.linkTriangle) (D.owner i)).Walk a b) :
      a∈ends → b∈ends := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun ha => ih (hstep h ha)
  intro j hj
  have hleft : VoronoiAdjacent C.centers (D.owner i) (D.owner (ownerPrev i)) := by
    have h := D.owner_step_adj (ownerPrev i)
    rw [D.owner_next_prev] at h
    exact voronoiDualGraph_symmetric C.centers h
  have hright : VoronoiAdjacent C.centers (D.owner i) (D.shell j) := by
    simpa only [hj] using D.support_left_adj j
  obtain ⟨p⟩ := C.actualLink_connected (D.owner i) _ _ hleft hright
  have hm := hwalk p (by simp [ends])
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact D.owner_ne_shell (ownerPrev i) j h.symm
  · exact D.owner_ne_shell (ownerNext i) j h.symm

theorem owner_path_span_one {u v : Fin 15}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤1) : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan u v≤2 := by
  let p' := p.copy (D.owner_binding u) (D.owner_binding v)
  have hp' : p'.length ≤ 1 := by simpa only [p', SimpleGraph.Walk.length_copy] using hp
  have h := C.owner_one_edge_span p' hp'
  have hr : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15SupportRelabel.owner D.relabel u)
      (Elimination.Residual.B15SupportRelabel.owner D.relabel v)≤2 := by
    simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,Residual.CompetitorGeometry.cycleIndex,Fin.val_cast,
      D.count,D.owner_count] using h
  rwa [owner_span_invariant] at hr

theorem owner_path_span_two {u v : Fin 15}
    (p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤2) : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan u v≤3 := by
  let p' := p.copy (D.owner_binding u) (D.owner_binding v)
  have hp' : p'.length ≤ 2 := by simpa only [p', SimpleGraph.Walk.length_copy] using hp
  have h := C.owner_two_edge_span p' hp'
  have hr : DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan (Elimination.Residual.B15SupportRelabel.owner D.relabel u)
      (Elimination.Residual.B15SupportRelabel.owner D.relabel v)≤3 := by
    simpa only [DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan,Residual.CompetitorGeometry.cycleIndex,Fin.val_cast,
      D.count,D.owner_count] using h
  rwa [owner_span_invariant] at hr

end ActualNineShellDiagram

namespace ColoredNineShellDiagram
variable {R : ℝ} {C : ActualCompetitor R} (E : ColoredNineShellDiagram C)

theorem no_owner_ear (i : Fin 15) (f : C.Face)
    (hf : f.val={E.base.owner (ownerPrev i),E.base.owner i,E.base.owner (ownerNext i)}) : False := by
  have hu := E.base.ear_middle_unused i f hf
  rw [← E.word_binding] at hu
  obtain ⟨e,hes,hei⟩ := ears_complete E.state i hu
  apply DiskCovering.N27.Lower.B15.Classification.B15SourceRealization.excluded C E.base.count (earSource e) E.base.relabel E.vertex
  · intro j
    change E.base.vertex E.deep (ownerLabel j)=_
    rw [E.base.vertex_owner]
    exact E.base.owner_binding j
  · rw [DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.ear_binding,hes,hei]
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hq with hs | hi
      · exact E.support_realized q hs
      · exact E.inner_realized q hi
    · have hq' : q={(ownerPrev i).val,i.val,(ownerNext i).val} := by simpa using hq
      subst q
      apply face_of_actual C E.vertex _ f
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · have he : a=ownerLabel (ownerPrev i) := Fin.ext ha
        rw [he,vertex,E.base.vertex_owner,hf]; simp
      · have he : a=ownerLabel i := Fin.ext ha
        rw [he,vertex,E.base.vertex_owner,hf]; simp
      · have he : a=ownerLabel (ownerNext i) := Fin.ext ha
        rw [he,vertex,E.base.vertex_owner,hf]; simp

theorem no_owner_chord {a b : Fin 15}
    (hab : VoronoiAdjacent C.centers (E.base.owner a) (E.base.owner b)) :
    ownerNext a=b ∨ ownerNext b=a := by
  by_contra hh
  have hne : a≠b := fun h => hab.1 (congrArg E.base.owner h)
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (E.base.owner a) (E.base.owner b) :=
    .cons hab .nil
  have hs := E.base.owner_path_span_one p (Nat.le_refl 1)
  have finite : ∀ a b : Fin 15, a≠b → DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan a b≤2 →
      ¬(ownerNext a=b ∨ ownerNext b=a) →
      ∃ i : Fin 15, (a=ownerPrev i ∧ b=ownerNext i) ∨
        (b=ownerPrev i ∧ a=ownerNext i) := by native_decide
  obtain ⟨i,hi⟩ := finite a b hne hs hh
  have hc : VoronoiAdjacent C.centers (E.base.owner (ownerPrev i))
      (E.base.owner (ownerNext i)) := by
    rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hab
    · exact voronoiDualGraph_symmetric C.centers hab
  have hl : VoronoiAdjacent C.centers (E.base.owner (ownerPrev i)) (E.base.owner i) := by
    simpa only [E.base.owner_next_prev] using E.base.owner_step_adj (ownerPrev i)
  obtain ⟨f,hf⟩ := C.clique_has_actual_face hl (E.base.owner_step_adj i)
    (voronoiDualGraph_symmetric C.centers hc)
  exact E.no_owner_ear i f hf

theorem no_owner_triangle (f : C.Face) {a b c : Fin 15}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : E.base.owner a∈f.val) (hb : E.base.owner b∈f.val)
    (hc : E.base.owner c∈f.val) : False := by
  have eab := E.no_owner_chord (C.face_adjacency f ha hb (fun h => hab (E.base.owner_injective h)))
  have ebc := E.no_owner_chord (C.face_adjacency f hb hc (fun h => hbc (E.base.owner_injective h)))
  have eca := E.no_owner_chord (C.face_adjacency f hc ha (fun h => hac (E.base.owner_injective h).symm))
  have h : ∀ a b c : Fin 15, a≠b → a≠c → b≠c →
      (ownerNext a=b ∨ ownerNext b=a) →
      (ownerNext b=c ∨ ownerNext c=b) →
      (ownerNext c=a ∨ ownerNext a=c) → False := by native_decide
  exact h a b c hab hac hbc eab ebc eca


end ColoredNineShellDiagram
end
end DiskCovering.N27.Lower.B15.Classification
