module

public import DiskCovering.N26.Lower.B16.K9.Screen
meta import DiskCovering.N26.Lower.B16.K9.Screen

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock

/-- The root has the two end spokes of a two-step pocket and has no
spoke to the intervening shell vertex. -/
def twoStepPocket (m : Fin 512) (i : Shell) : Bool :=
  let j := finRotate 9 i
  m.val.testBit i.val && !m.val.testBit j.val && m.val.testBit (finRotate 9 j).val

def bypassFree (m : Fin 512) (p : Shell → Anchor) : Prop :=
  ∀ i, twoStepPocket m i=true →
    p (finRotate 9 i) ≠ p (finRotate 9 (finRotate 9 i))

private def stepFaces : Vector (List Face) 9 :=
  Vector.ofFn fun i : Shell => (List.finRange 120).filter fun f =>
    decide (shellLabel i∈triple f ∧ shellLabel (finRotate 9 (finRotate 9 i))∈triple f)

private theorem step_faces {i : Shell} {c : Nat}
    (hit : ((stepFaces.get i).any (fun f => c.testBit f.val))=true) :
    shellEdge c i (finRotate 9 (finRotate 9 i))=true := by
  obtain ⟨f,hf, bit⟩ := List.any_eq_true.mp hit
  rw [stepFaces,DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn] at hf
  obtain ⟨inRange, pair⟩ := List.mem_filter.mp hf
  exact List.any_eq_true.mpr ⟨f,inRange,Bool.and_eq_true_iff.mpr ⟨bit,pair⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pocket_faces : (List.finRange 512).all (fun m =>
    (cores m).all (fun c => (List.finRange 9).all (fun i =>
      !twoStepPocket m i || ((stepFaces.get i).any (fun f => c.testBit f.val)))))=true := by
  native_decide

private theorem distinct_steps (i : Shell) :
    i≠finRotate 9 (finRotate 9 i) ∧
    finRotate 9 i≠finRotate 9 (finRotate 9 i) ∧
    finRotate 9 (finRotate 9 (finRotate 9 i))≠i := by
  exact (show ∀ j : Shell, j≠finRotate 9 (finRotate 9 j) ∧
    finRotate 9 j≠finRotate 9 (finRotate 9 j) ∧
    finRotate 9 (finRotate 9 (finRotate 9 j))≠j by decide) i

/-- A zero fan between the two actual spokes would give the two endpoints
of the pocket a common physical exterior owner. Their census edge would
then have to be a boundary edge of the shell, which is impossible. -/
theorem actual_bypass_free {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)
    (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10) (cap : R≤workingUpper) :
    bypassFree (neighborMask (actualFaces A s9)) (position A s9 hb) := by
  intro i pocket same
  let m := neighborMask (actualFaces A s9)
  let c := code (actualFaces A s9)
  have member : c∈cores m := (classified A s9 hm hb ten).1
  have masks := List.all_eq_true.mp pocket_faces m (List.mem_finRange _)
  have charts := List.all_eq_true.mp masks c member
  have result := List.all_eq_true.mp charts i (List.mem_finRange _)
  have edge : shellEdge c i (finRotate 9 (finRotate 9 i))=true := by
    apply step_faces
    change twoStepPocket m i=true at pocket
    simpa [pocket] using result
  let p := position A s9 hb
  let j := finRotate 9 (finRotate 9 i)
  have onLeft : p (finRotate 9 i)∈guards p i := by simp [guards]
  have onRight : p (finRotate 9 i)∈guards p j := by
    change p (finRotate 9 i)=p j at same
    rw [same]
    simp [guards]
  have adj := ((actual_screen A s9 hm hb ten cap).2 i j (distinct_steps i).1 edge).2
    (p (finRotate 9 i)) onLeft onRight
  exact adj.elim (distinct_steps i).2.1 (distinct_steps i).2.2

end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
