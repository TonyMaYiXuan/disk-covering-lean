module

public import DiskCovering.N26.Lower.B16.Caps.Incidence
public import DiskCovering.N26.Lower.B16.K9.Linked.Recut

@[expose] public section

namespace DiskCovering.N26.Residual.B16NineFront
open Classification Classification.ActualCentral Classification.Uniform Candidate Candidate.Response UnitDiskVoronoi
open B16Ring B16Uniform B16Nine B16NineLinked CentralRootBlock TwoLayerBoundaryCount
open Exact.IntegerDifferenceClosure

instance (a b : Anchor) : Decidable (B16Nine.long a b) := by
  unfold B16Nine.long
  infer_instance

def sectors (w : List Nat) (i : Shell) : Finset Anchor :=
  ordinaryPins (address w i) (width w i)

def topology (w : List Nat) (c : Nat) : Bool :=
  (List.finRange 9).all fun i =>
    (List.finRange 16).all (fun a => (List.finRange 16).all fun b =>
      decide (a∈sectors w i → b∈sectors w i → ¬long a b)) &&
    (List.finRange 9).all fun j =>
      if i≠j ∧ shellEdge c i j=true then
        ((List.finRange 16).all (fun a => decide (a∈guards (address w) i →
          a∈guards (address w) j → finRotate 9 i=j ∨ finRotate 9 j=i))) &&
        (List.finRange 16).all (fun a => (List.finRange 16).all fun b =>
          decide (a∈sectors w i → b∈sectors w j → (relative a b).val≠8))
      else true

abbrev CostMatrix := Array (Array ℤ)

def bareMatrix (w : List Nat) := Metric.initial (ringFaces (wordPins w))

def jointWith (bare : CostMatrix) (w : List Nat) (c : Nat) :=
  let shell := windowMatrix (sectors w) c
  matrixOfFn (B:=16) fun i j => min (matrixGet Metric.D0 bare i j) (matrixGet Metric.D0 shell i j)

def angularWith (bare : CostMatrix) (w : List Nat) (c : Nat) :=
  let matrix := closeFrom 16 Metric.D0 (jointWith bare w c)
  (List.finRange 16).all fun i => decide (0≤matrixGet Metric.D0 matrix i i)

def angular (w : List Nat) (c : Nat) := angularWith (bareMatrix w) w c

private theorem closed_le_initial (M : CostMatrix) (i j : Anchor) :
    matrixGet Metric.D0 (closeFrom 16 Metric.D0 M) i j ≤ matrixGet Metric.D0 M i j := by
  suffices h : ∀ (ks : List Anchor) (N : CostMatrix),
      matrixGet Metric.D0 (ks.foldl (relax Metric.D0) N) i j ≤ matrixGet Metric.D0 N i j from
    h (List.finRange 16) M
  intro ks
  induction ks with
  | nil => intro N; exact le_rfl
  | cons k ks ih =>
    intro N
    exact (ih (relax Metric.D0 N k)).trans (by
      rw [relax,matrixOfFn_get]
      exact min_le_left _ _)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (cap : R≤workingUpper)

include hm cap in
private theorem sector_labels :
    starPins (recut A cut) s9 hb full = sectors (word D A hb cut) := by
  funext i
  rw [B16Caps.Fans.all_pins D (recut A cut) hb s9 cap hm full i,
    actual_position A cut s9 hb,actual_width A cut s9 hb]
  rfl

include hm cap ten full s9 in
theorem topology_ok : topology (word D A hb cut) (centralCode D A hb cut)=true := by
  have a := actual_screen (recut A cut) s9 hm hb ten cap
  have b := actual_full_window (recut A cut) s9 hb full cap
  rw [actual_core A cut s9 hb,show position (recut A cut) s9 hb=address (word D A hb cut) from
    funext (actual_position A cut s9 hb)] at a
  rw [actual_core A cut s9 hb,sector_labels D A hm hb cut s9 full cap] at b
  apply List.all_eq_true.mpr
  intro i _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro x _
    apply List.all_eq_true.mpr
    intro y _
    exact decide_eq_true (b.1 i x · y ·)
  · apply List.all_eq_true.mpr
    intro j _
    split
    · rename_i h
      exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun x _ => decide_eq_true ((a.2 i j h.1 h.2).2 x),
        List.all_eq_true.mpr fun x _ => List.all_eq_true.mpr fun y _ =>
          decide_eq_true (b.2 i j h.1 h.2 x · y ·)⟩
    · rfl

include hm cap full s9 in
/-- The bare support graph and the complete six- and eight-rod sector windows
bound the same original switch angles after moving the cut. -/
theorem angular_ok : angular (word D A hb cut) (centralCode D A hb cut)=true := by
  obtain ⟨θ,ord,pin,windows⟩ := actual_window_cost (recut A cut) s9 hb full cap
  rw [actual_core A cut s9 hb,sector_labels D A hm hb cut s9 full cap] at windows
  let fs := ringFaces (wordPins (word D A hb cut))
  obtain ⟨T,lab⟩ : ∃ T : RealizationOf D fs,T.label=label D A hb cut := by
    dsimp only [fs]
    rw [pins_eq D A hb cut]
    exact labelled_ring D A hb (by omega) cut
  have pts (i : Anchor) : B16Uniform.q T i=unitAt (θ i) := by
    have owner : T.arc i=B16Uniform.Census.arcOf D hb (B16Ring.firstOwner (D:=D) A cut) i := by
      apply D.boundary.owner_injective
      rw [←T.outer,lab,lab_outer]
    simpa only [B16Uniform.q,owner,actualPin,recut_arcs A cut s9 hb] using pin i
  let X := fun n : Nat => (Metric.D0:ℝ)*(θ ⟨n%16,by omega⟩/(2*Real.pi))
  have val (i : Anchor) : X i.val=(Metric.D0:ℝ)*(θ i/(2*Real.pi)) := by simp [X,Nat.mod_eq_of_lt i.isLt]
  let w := word D A hb cut
  let c := centralCode D A hb cut
  let M := jointWith (bareMatrix w) w c
  have initial (a b : Anchor) : X b.val-X a.val≤(matrixGet Metric.D0 M a b:ℝ) := by
    have one := Metric.valid T cap ord pts a b
    have two := windows a b
    rw [val,val]
    simp only [M,jointWith,matrixOfFn_get,Int.cast_min]
    apply le_min
    · have bound : (Metric.cost fs a b:ℝ)≤(matrixGet Metric.D0 (bareMatrix w) a b:ℝ) := by
        exact_mod_cast closed_le_initial (Metric.initial fs) a b
      simpa only [mul_sub] using one.trans bound
    · have bound : (windowCost (sectors w) c a b:ℝ)≤
          (matrixGet Metric.D0 (windowMatrix (sectors w) c) a b:ℝ) := by
        exact_mod_cast closed_le_initial (windowMatrix (sectors w) c) a b
      simpa only [mul_sub] using two.trans bound
  apply List.all_eq_true.mpr
  intro i _
  have o := closeFrom_sound (B:=16) Metric.D0 M X initial i i
  simp only [sub_self] at o
  exact decide_eq_true (by exact_mod_cast o)

end
end DiskCovering.N26.Residual.B16NineFront
