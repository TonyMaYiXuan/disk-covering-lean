module

public import DiskCovering.N27.Lower.B16.Classification.B16EightTriangle
meta import DiskCovering.N27.Lower.B16.Classification.B16EightTriangle
public import DiskCovering.N27.Lower.Residual.OwnerChordGap
meta import DiskCovering.N27.Lower.Residual.OwnerChordGap
import DiskCovering.N27.Lower.Residual.NoChordDiagram
meta import DiskCovering.N27.Lower.Residual.NoChordDiagram

@[expose] public section


/-! A genuine owner chord has a short arc containing no physical shell
neighbor. Since every even owner supports the balanced shell, a non-edge
chord can only be the two-step chord across an unused odd owner. Its two
boundary edges form one actual ear, excluded by the same triangle source. -/
namespace DiskCovering.N27.Classification
open Residual UnitDiskVoronoi ActualFaceGeometry CentralBarrier
open B16EightLayerData B16EightSourceRealization
open BoundarySourceRealization (FaceRealized FacesRealized face_of_actual face_of_pair)
open scoped Classical
set_option maxHeartbeats 0

namespace B16EightOwnerChord

def Conclusion (a b : Fin 16) : Prop := ownerNext a=b ∨ ownerNext b=a ∨
  ∃ i : Fin 16,i.val%2=1 ∧
    ((a=ownerPrev i ∧ b=ownerNext i) ∨ (a=ownerNext i ∧ b=ownerPrev i))
instance (a b : Fin 16) : Decidable (Conclusion a b) := by unfold Conclusion; infer_instance

def Unused (r : B16EightRelabel.Data) (a : Fin 16) (length : Fin 5) : Prop :=
  ∀ j : Fin 5,0<j.val → j.val<length.val → ∀ p : Fin 8,
    OwnerArcData.point (B16EightRelabel.owner r a) j.val≠
      B16EightRelabel.owner r (B16EightLayerData.support p)
instance (r : B16EightRelabel.Data) (a : Fin 16) (length : Fin 5) : Decidable (Unused r a length) := by
  unfold Unused; infer_instance

theorem classify (r : B16EightRelabel.Data) (a b : Fin 16) (length : Fin 5)
    (hpos : 0<length.val)
    (hend : OwnerArcData.point (B16EightRelabel.owner r a) length.val=B16EightRelabel.owner r b)
    (hu : Unused r a length) : Conclusion a b := by
  have h : ∀ rev : Bool,∀ base a b : Fin 16,∀ length : Fin 5,
    let r : B16EightRelabel.Data := ⟨rev,base,false,0⟩
    0<length.val →
    OwnerArcData.point (B16EightRelabel.owner r a) length.val=B16EightRelabel.owner r b →
    Unused r a length → Conclusion a b := by native_decide
  exact h r.ownerReverse r.ownerBase a b length hpos hend hu

theorem conclusion_symm {a b : Fin 16} (h : Conclusion b a) : Conclusion a b := by
  rcases h with h | h | ⟨i,hi,h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨i,hi,?_⟩)
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inr ⟨hb,ha⟩
    · exact Or.inl ⟨hb,ha⟩

theorem point_cast {n m : ℕ} (h : n=m) (i : Fin m) (j : ℕ) :
    OwnerArcData.point (Fin.cast h.symm i) j=Fin.cast h.symm (OwnerArcData.point i j) := by
  subst m
  rfl
end B16EightOwnerChord

noncomputable section
namespace BalancedEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (D : BalancedEightDiagram C)

theorem owner_next_prev (_D : BalancedEightDiagram C) (i : Fin 16) : ownerNext (ownerPrev i)=i := by
  have h : ∀ i : Fin 16, ownerNext (ownerPrev i)=i := by native_decide
  exact h i

theorem owner_prev_next (_D : BalancedEightDiagram C) (i : Fin 16) : ownerPrev (ownerNext i)=i := by
  have h : ∀ i : Fin 16, ownerPrev (ownerNext i)=i := by native_decide
  exact h i

theorem owner_next_ne (_D : BalancedEightDiagram C) (i : Fin 16) : i≠ownerNext i := by
  have h : ∀ i : Fin 16, i≠ownerNext i := by native_decide
  exact h i

theorem owner_prev_ne (_D : BalancedEightDiagram C) (i : Fin 16) : ownerPrev i≠i := by
  have h : ∀ i : Fin 16, ownerPrev i≠i := by native_decide
  exact h i

theorem owner_step_cells (i : Fin 16) : ∃ p, sqNorm p=1 ∧
    VoronoiCell C.centers (D.owner i) p ∧
    VoronoiCell C.centers (D.owner (ownerNext i)) p := by
  let k := CompetitorGeometry.cycleIndex C D.count
    (B16EightRelabel.anchor D.relabel i)
  refine ⟨C.ownerCycle.switch k,C.ownerCycle.switch_unit k,?_⟩
  have h := C.ownerCycle.switch_cells k
  have hn := CompetitorGeometry.cycleIndex_next C D.count
    (B16EightRelabel.anchor D.relabel i)
  change C.ownerCycle.next k=CompetitorGeometry.cycleIndex C D.count
    (B16EightRelabel.nextOwner (B16EightRelabel.anchor D.relabel i)) at hn
  rw [hn] at h
  rw [D.owner_binding,D.owner_binding]
  change VoronoiCell C.centers
      (CompetitorGeometry.owner C D.count (B16EightRelabel.owner D.relabel i)) (C.ownerCycle.switch k) ∧
    VoronoiCell C.centers
      (CompetitorGeometry.owner C D.count (B16EightRelabel.owner D.relabel (B16EightRelabel.nextOwner i)))
      (C.ownerCycle.switch k)
  rcases B16EightRelabel.owner_edge D.relabel i with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact h
  · rw [ha,hb]
    exact h.symm

theorem owner_step_adj (i : Fin 16) :
    VoronoiAdjacent C.centers (D.owner i) (D.owner (ownerNext i)) := by
  obtain ⟨p,_,ha,hb⟩ := D.owner_step_cells i
  exact ⟨fun he => D.owner_next_ne i (D.owner_injective he),p,ha,hb⟩

theorem owner_step_boundary (i : Fin 16) :
    ({D.owner i,D.owner (ownerNext i)} : Finset (Fin C.siteCount))∈C.ownerBoundaryPairs :=
  (C.pair_mem_ownerBoundaryPairs_iff (D.owner_step_adj i).1).mpr (D.owner_step_cells i)

theorem owner_step_face_unique (i : Fin 16) (f g : C.Face)
    (hf : D.owner i∈f.val ∧ D.owner (ownerNext i)∈f.val)
    (hg : D.owner i∈g.val ∧ D.owner (ownerNext i)∈g.val) : f=g := by
  obtain ⟨p,hp,ha,hb⟩ := D.owner_step_cells i
  exact BoundaryFaceIncidence.boundary_pair_face_unique C.prepared.normalizedCover
    (D.owner_step_adj i).1 hp ha hb f g hf.1 hf.2 hg.1 hg.2

theorem owner_path_span_two {u v : Fin 16}
    (p : (VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner u) (D.owner v))
    (hp : p.length≤2) : ShortPaths.cyclicSpan u v≤4 := by
  let p' := p.copy (D.owner_binding u) (D.owner_binding v)
  have hp' : p'.length ≤ 2 := by simpa only [p',SimpleGraph.Walk.length_copy] using hp
  have h := C.owner_two_edge_span p' hp'
  have hr : ShortPaths.cyclicSpan (B16EightRelabel.owner D.relabel u)
      (B16EightRelabel.owner D.relabel v)≤4 := by
    simpa only [ShortPaths.cyclicSpan,CompetitorGeometry.cycleIndex,Fin.val_cast,
      D.count,D.owner_count] using h
  rwa [owner_span_invariant] at hr

end BalancedEightDiagram

namespace TriangularEightDiagram
variable {R : ℝ} {C : ActualCompetitor R} (T : TriangularEightDiagram C)

private theorem original_gap_conclusion (a b : Fin 16) (length : Fin 5)
    (hpos : 0<length.val)
    (hend : OwnerArcData.point
      (BoundaryLabels.ownerIndex C T.base.base.owner_count (B16EightRelabel.owner T.base.base.relabel a))
      length.val=BoundaryLabels.ownerIndex C T.base.base.owner_count
        (B16EightRelabel.owner T.base.base.relabel b))
    (hu : OwnerArcFilling.InteriorUnused C
      (BoundaryLabels.ownerIndex C T.base.base.owner_count (B16EightRelabel.owner T.base.base.relabel a))
      length.val) : B16EightOwnerChord.Conclusion a b := by
  apply B16EightOwnerChord.classify T.base.base.relabel a b length hpos
  · change OwnerArcData.point
      (Fin.cast T.base.base.count.symm (B16EightRelabel.owner T.base.base.relabel a)) length.val=
        Fin.cast T.base.base.count.symm (B16EightRelabel.owner T.base.base.relabel b) at hend
    rw [B16EightOwnerChord.point_cast T.base.base.count] at hend
    exact Fin.ext (congrArg (fun x : Fin C.ownerCycle.count => x.val) hend)
  · intro j hj0 hjl p he
    have hno := hu j.val hj0 hjl (T.base.base.shell p) (T.base.shell_nonowner p)
    have hb : C.ownerCycle.owner (OwnerArcData.point
        (BoundaryLabels.ownerIndex C T.base.base.owner_count
          (B16EightRelabel.owner T.base.base.relabel a)) j.val)=
        T.base.base.owner (B16EightLayerData.support p) := by
      change C.ownerCycle.owner (OwnerArcData.point
        (Fin.cast T.base.base.count.symm (B16EightRelabel.owner T.base.base.relabel a)) j.val)=_
      rw [B16EightOwnerChord.point_cast T.base.base.count,he]
      exact (T.base.base.owner_binding (B16EightLayerData.support p)).symm
    apply hno
    rw [hb]
    exact T.base.base.support_left_adj p

theorem no_owner_chord {a b : Fin 16}
    (hab : VoronoiAdjacent C.centers (T.base.base.owner a) (T.base.base.owner b)) :
    ownerNext a=b ∨ ownerNext b=a := by
  have hB : C.ownerCycle.count≤17 := by rw [T.base.base.count]; decide
  have ha : C.outsideBlock.card=0 := by rw [T.base.base.outside_empty]; rfl
  have hinj : Function.Injective B16EightLayerData.support := by
    intro i j he
    have ev := congrArg (fun a : Fin 16 => a.val) he
    change 2*i.val = 2*j.val at ev
    exact Fin.ext (by omega)
  have hc : 6≤(OwnerArcFilling.supporters C).card := by
    rw [NoChordDiagram.supporters_card T.base.base.diagram,Finset.card_image_of_injective _ hinj]
    simp
  have hab' : VoronoiAdjacent C.centers
      (CompetitorGeometry.owner C T.base.base.count (B16EightRelabel.owner T.base.base.relabel a))
      (CompetitorGeometry.owner C T.base.base.count (B16EightRelabel.owner T.base.base.relabel b)) := by
    rwa [T.base.base.owner_binding a,T.base.base.owner_binding b] at hab
  obtain ⟨length,hpos,hdir⟩ := OwnerArcFilling.owner_chord_gap C hB ha hc
    (BoundaryLabels.ownerIndex C T.base.base.owner_count (B16EightRelabel.owner T.base.base.relabel a))
    (BoundaryLabels.ownerIndex C T.base.base.owner_count (B16EightRelabel.owner T.base.base.relabel b)) hab'
  have hcase : B16EightOwnerChord.Conclusion a b := by
    rcases hdir with ⟨he,hu⟩ | ⟨he,hu⟩
    · exact T.original_gap_conclusion a b length hpos he hu
    · exact B16EightOwnerChord.conclusion_symm
        (T.original_gap_conclusion b a length hpos he hu)
  rcases hcase with h | h | ⟨i,hi,hends⟩
  · exact Or.inl h
  · exact Or.inr h
  · apply False.elim
    have chord : VoronoiAdjacent C.centers (T.base.base.owner (ownerPrev i))
        (T.base.base.owner (ownerNext i)) := by
      rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab
      · exact voronoiDualGraph_symmetric C.centers hab
    have hleft : VoronoiAdjacent C.centers (T.base.base.owner (ownerPrev i))
        (T.base.base.owner i) := by
      simpa only [T.base.base.owner_next_prev] using T.base.base.owner_step_adj (ownerPrev i)
    obtain ⟨f,hf⟩ := C.clique_has_actual_face hleft (T.base.base.owner_step_adj i)
      (voronoiDualGraph_symmetric C.centers chord)
    exact T.no_owner_ear i hi f hf

end TriangularEightDiagram
end
end DiskCovering.N27.Classification
