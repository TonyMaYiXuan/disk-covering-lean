module

public import DiskCovering.N28.Lower.B16.K9.ShellGraph
public import DiskCovering.N28.Lower.B16.FlatAlternative.Energy
meta import DiskCovering.N28.Lower.B16.K9.ShellGraph
meta import DiskCovering.N28.Lower.B16.FlatAlternative.Energy

@[expose] public section

/-! The six positions inside the three runs give the same alternative
graph. The finite relabeling checks only incidences of the two original
rings and the three deep vertices. -/
namespace DiskCovering.N28.Lower.B16.FlatAlternative

open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B16.CentralRuns Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase K9.NineShellGraph
open scoped Classical BigOperators

def advance (e i : Fin 9) := CentralRuns.Run.minimal i + if i=e then 1 else 0
private def prefixCount (e i : Fin 9) := ((List.ofFn (advance e)).take i.val).sum
private def incoming (e i : Fin 9) := Fin.ofNat 16 (prefixCount e i)

private theorem incoming_step : ∀ e i, incoming e (i+1) =
    incoming e i+Fin.ofNat 16 (advance e i) := by native_decide

open DiskCovering.N28.Lower.B16.CandidateEdges (outer shell)

private def Edge (e : Fin 9) (a b : Fin 28) : Prop := Common a b ∨
  ∃ (i : Fin 9) (j : Fin 4), j.val≤advance e i ∧
    pair a b (shell i) (outer (incoming e i+Fin.ofNat 16 j.val))

private instance (e : Fin 9) (a b : Fin 28) : Decidable (Edge e a b) := by
  unfold Edge
  infer_instance

private def cut (e : Fin 9) : CyclicMap 16 := match e.val%3 with
  | 1 => ⟨Fin.ofNat 16 (2+5*(e.val/3)),false⟩
  | _ => ⟨Fin.ofNat 16 (4+5*(e.val/3)),true⟩

private def sites (e : Fin 9) : Fin 28 → Fin 28 := match e.val with
  | 1 => (#v[2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,17,18,16,25,19,27,24,26,20,22,23,21].get)
  | 2 => (#v[5,4,3,2,1,0,15,14,13,12,11,10,9,8,7,6,18,17,19,25,16,26,20,27,24,22,21,23].get)
  | 4 => (#v[7,8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,20,21,19,26,22,25,18,27,23,16,17,24].get)
  | 5 => (#v[10,9,8,7,6,5,4,3,2,1,0,15,14,13,12,11,21,20,22,26,19,27,23,25,18,16,24,17].get)
  | 7 => (#v[12,13,14,15,0,1,2,3,4,5,6,7,8,9,10,11,23,24,22,27,16,26,21,25,17,19,20,18].get)
  | _ => (#v[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0,24,23,16,27,22,25,17,26,21,19,18,20].get)

private def port (e : Fin 9) (i : Fin 16) : Fin 16 :=
  DiskCovering.N28.Lower.B16.FlatPlacement.index (cut e) i

private theorem rim_pairs : ∀ (e : Fin 9), e.val%3≠0 → ∀ i : Fin 16,
    ({sites e (rim i),sites e (rim (finRotate 16 i))} : Finset (Fin 28)) =
      {outer (port e i),outer (port e i+1)} := by native_decide

private theorem all_edges : ∀ (e : Fin 9), e.val%3≠0 → ∀ f : Fin 38,
    let v := fun i => sites e (corners f i)
    Edge e (v 0) (v 1) ∧ Edge e (v 1) (v 2) ∧ Edge e (v 2) (v 0) := by native_decide

noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

abbrev Original (C : BoundaryCycle d) := DiskCovering.N28.Lower.B16.FlatPlacement.Placement C corners

theorem recognized (R : Run A) (H : K9.DeepCount.Shape A) (h16 : C.count=16)
    (hQ : originalBlock A.root=interiorSites d) (h9 : A.rim.size=9)
    (h3 : (deepSites d).card=3) (ho : IsEmpty (OwnerFace d))
    (e : Fin 9) (he : e.val%3≠0)
    (word : ∀ i,A.advance (R.read i)=advance e i) : Nonempty (Original C) := by
  have steps (i : Fin 9) :
      incoming e (i+1) = incoming e i+Fin.ofNat 16 (A.advance (R.read i)) := by
    rw [word]
    exact incoming_step e i
  have rn (i : Fin 9) : R.read (i+1) = finRotate A.rim.size (R.read i) := by
    calc
      R.read (i+1) = R.read (finRotate 9 i) := congrArg R.read (finRotate_apply i).symm
      _ = _ := (R.next i).symm
  obtain ⟨owner,_,_,owner_next,lab⟩ :=
    A.read_advances h16 hQ ho R.read rn (incoming e) steps
  obtain ⟨L,own,sh,common⟩ := common_labels R H h16 h9 h3 owner owner_next
  have adjacency {a b} (h : Edge e a b) : VoronoiAdjacent d (L a) (L b) := by
    rcases h with h|⟨i,j,hj,h⟩
    · exact common _ _ h
    · apply of_pair h
      rw [sh,own]
      let u : Fin (A.advance (R.read i)+1) := ⟨j.val,by rw [word]; omega⟩
      have a := lab i u
      change A.ownerAt hQ (R.read i) u=owner (incoming e i+Fin.ofNat 16 j.val) at a
      rw [←a]
      exact at_slot hQ _ u
  let frame := DiskCovering.N28.Lower.B16.FlatPlacement.rotateTo (owner 0) (cut e)
  refine ⟨⟨h16,L ∘ sites e,frame,?_,?_⟩⟩
  · intro i
    have h := congrArg (Finset.image L) (rim_pairs e he i)
    simpa only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,own,owner_next,port,
      DiskCovering.N28.Lower.B16.FlatPlacement.rebased_owner h16 owner owner_next,frame] using h
  · intro f
    obtain ⟨a,b,c⟩ := all_edges e he f
    exact ⟨adjacency a,adjacency b,adjacency c⟩

end
end DiskCovering.N28.Lower.B16.FlatAlternative
