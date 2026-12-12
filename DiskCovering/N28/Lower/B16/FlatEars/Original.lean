module

public import DiskCovering.N28.Lower.B16.FlatEars.Energy
public import DiskCovering.N28.Lower.B16.K9.ShellGraph
public import DiskCovering.N28.Lower.B16.OuterEarReading
public import DiskCovering.N28.Lower.Classification.ActualCompetitor
meta import DiskCovering.N28.Lower.B16.FlatEars.Energy
meta import DiskCovering.N28.Lower.B16.K9.ShellGraph
meta import DiskCovering.N28.Lower.B16.OuterEarReading
meta import DiskCovering.N28.Lower.Classification.ActualCompetitor

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatEars
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral
open DiskCovering.N28.Lower.B16.CandidateEdges (outer shell deep)
open DiskCovering.N28.Lower.B16.CentralRuns DiskCovering.N28.Lower.B16.FlatPlacement K9.NineShellGraph DiskCovering.N28.Lower.B16.OuterEarReading Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase
open scoped Classical

private def Edge (p : Fin 15) (a b : Fin 28) : Prop := Common a b ∨
  pair a b (outer (kept p p)) (outer (kept p (finRotate 15 p))) ∨
  ∃ (i : Fin 9) (j : Fin 3),j.val≤CentralRuns.Run.minimal i ∧
    pair a b (shell i) (outer (kept p (Fin.ofNat 15 (pref i+j.val))))

private instance (p : Fin 15) (a b : Fin 28) : Decidable (Edge p a b) := by
  unfold Edge
  infer_instance

private def period (p : Fin 15) : Fin 5 := Fin.ofNat 5 p.val
private def key (p : Fin 15) : Fin 3 := ![2,1,0,0,1] (period p)

private def cut (p : Fin 15) : CyclicMap 16 :=
  ⟨Fin.ofNat 16 ((![0,2,2,4,4] : Fin 5 → ℕ) (period p)+5*(p.val/5)),decide ((period p).val%2=1)⟩

private def representatives : Fin 3 → Fin 28 → Fin 28 := fun i j => (#v[
  #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,24,17,27,25,23,18,22,26,19,21,20],
  #v[3,2,1,0,15,14,13,12,11,10,9,8,7,6,5,4,17,16,18,25,24,27,19,26,23,22,20,21],
  #v[2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,17,18,16,25,19,24,27,26,20,23,22,21]].get i).get j

private def reflect (v : Fin 28) : Fin 28 :=
  if v.val<16 then outer (Fin.ofNat 16 (23-v.val))
  else if v.val<25 then shell (Fin.ofNat 9 (28-v.val))
  else deep (Fin.ofNat 3 (28-v.val))

private def shift (q : ℕ) (v : Fin 28) : Fin 28 :=
  if v.val<16 then outer (Fin.ofNat 16 (v.val+5*q))
  else if v.val<25 then shell (Fin.ofNat 9 (v.val-16+3*q))
  else deep (Fin.ofNat 3 (v.val-25+q))

/-- The three run rotations and one reflection produce all fifteen ear
positions from three representatives on the chronological rings. -/
private def sites (p : Fin 15) (i : Fin 28) : Fin 28 :=
  let k := (period p).val
  let v := representatives (Fin.ofNat 3 (min k (5-k))) i
  shift (p.val/5) (if k<3 then v else reflect v)

private theorem rim_pairs : ∀ (p : Fin 15) (i : Fin 16),
    ({sites p (rim i),sites p (rim (finRotate 16 i))} : Finset (Fin 28)) =
      {outer (index (cut p) i),outer (index (cut p) i+1)} := by native_decide

private theorem graph_edges : ∀ (p : Fin 15) (f : Fin 38),
    let v := fun j => sites p (corners (key p) f j)
    Edge p (v 0) (v 1) ∧ Edge p (v 1) (v 2) ∧ Edge p (v 2) (v 0) := by native_decide

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {F : Frame d σ C}

theorem recognized (R : Run F) (H : K9.DeepCount.Shape F) (h16 : C.count=16)
    (hQ : originalBlock F.root=interiorSites d) (h9 : F.rim.size=9) (h3 : (deepSites d).card=3)
    (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) (one : Fintype.card (OwnerFace d)=1)
    (word : ∀ i,F.advance (R.read i)=CentralRuns.Run.minimal i) : ∃ k,Nonempty (Placement C (corners k)) := by
  obtain ⟨p,owner,owner_next,slots,long⟩ := DiskCovering.N28.Lower.B16.OuterEarReading.read R h16 hQ h9 hd one word
  obtain ⟨L,own,sh,common⟩ := common_labels R H h16 h9 h3 owner owner_next
  have adjacency {a b} (h : Edge p a b) : VoronoiAdjacent d (L a) (L b) := by
    rcases h with h|h|⟨i,j,hj,h⟩
    · exact common _ _ h
    · apply of_pair h
      rw [own,own]
      exact long
    · apply of_pair h
      rw [sh,own]
      let u : Fin (F.advance (R.read i)+1) := ⟨j.val,by rw [word]; omega⟩
      have hu := slots i u
      change F.ownerAt hQ (R.read i) u=owner (kept p (Fin.ofNat 15 (pref i+j.val))) at hu
      rw [←hu]
      exact at_slot hQ _ u
  let frame := rotateTo (owner 0) (cut p)
  refine ⟨key p,⟨⟨h16,L ∘ sites p,frame,?_,?_⟩⟩⟩
  · intro i
    have h := congrArg (Finset.image L) (rim_pairs p i)
    simpa only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,own,owner_next,
      rebased_owner h16 owner owner_next,frame] using h
  · intro f
    obtain ⟨a,b,c⟩ := graph_edges p f
    exact ⟨adjacency a,adjacency b,adjacency c⟩

/-- Exclude the full nine-shell ear branch on the original competitor. -/
theorem excludes_original (A : ActualCompetitor d σ) (F : Frame d σ A.diagram.cycle)
    (hp : PrivateWitnesses d σ) (h16 : A.diagram.cycle.count=16)
    (hQ : originalBlock F.root=interiorSites d) (h9 : F.rim.size=9) (h3 : (deepSites d).card=3)
    (one : Fintype.card (OwnerFace d)=1) (hd : ∀ z∉unitBoundaryCells d,6≤(neighbors d z).card) : False := by
  have H := K9.DeepCount.shape_of_degree F hp hd
  obtain ⟨R⟩ := exists_run F H h9 h3
  rcases R.alternatives H h16 hQ hd h9 h3 with ⟨_,word⟩|⟨ho,_,_⟩
  · obtain ⟨k,⟨P⟩⟩ := recognized R H h16 hQ h9 h3 hd one word
    exact exclude P A.normalized hp A.diagram.normalized
  · have hz := Fintype.card_eq_zero_iff.mpr ho
    omega

end
end DiskCovering.N28.Lower.B16.FlatEars
