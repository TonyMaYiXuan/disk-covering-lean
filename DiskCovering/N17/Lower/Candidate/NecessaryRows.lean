module

public import DiskCovering.N17.Lower.Candidate.LinearInput
meta import DiskCovering.N17.Lower.Candidate.LinearInput
public import DiskCovering.N17.Lower.Candidate.Stages
meta import DiskCovering.N17.Lower.Candidate.Stages
public import DiskCovering.N17.Lower.Candidate.AllDescriptions
meta import DiskCovering.N17.Lower.Candidate.AllDescriptions

@[expose] public section

/-! Every row of every original candidate certificate is necessary.

The only real inputs are the full physical realization and its frozen parent
state.  Norm and rod rows bind to the original 49 nodes and 84 rods.  Every
linear row and every cosine domain binds to a checked affine proof in
`LinearInput`; every cosine dot product binds to the actual two unit anchors.
This is the continuous interpretation of the complete 26-input range.
-/

namespace DiskCovering.N17.Lower.Candidate.Necessary
open Geometry.Basic (dot sqNorm)

open scoped BigOperators
open DiskCovering.N17.Lower.Candidate.LinearBounds
open DiskCovering.N17.Lower.Residual

def coefficients (a : Array (Nat × ℚ)) (j : Fin 12) : ℚ :=
  (a.toList.map (fun t => if j.val=t.1 then t.2 else 0)).sum

def arcCoefficients (u : CosineUse) (j : Fin 12) : ℚ :=
  (u.gapIndices.map (fun i => if j.val=i then (1 : ℚ) else 0)).sum

theorem linear_coefficients (a : Array (Nat × ℚ))
    (ha : ∀ t ∈ a.toList, t.1<12) (gap : Fin 12 → ℝ) :
    DiskCovering.N17.Lower.Candidate.LinearBounds.linear (coefficients a) gap =
      (a.toList.map (fun t => (t.2 : ℝ)*extend gap t.1)).sum :=
  phaseList_eval a.toList ha gap

theorem linear_arc (u : CosineUse) (hu : ∀ j ∈ u.gapIndices, j<12)
    (gap : Fin 12 → ℝ) : DiskCovering.N17.Lower.Candidate.LinearBounds.linear (arcCoefficients u) gap = u.arc gap := by
  have hh : ∀ t ∈ u.gapIndices.map (fun j => (j,(1 : ℚ))), t.1<12 := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact hu j hj
  have h := phaseList_eval (u.gapIndices.map (fun j => (j,(1 : ℚ)))) hh gap
  simpa [DiskCovering.N17.Lower.Candidate.LinearBounds.linear,arcCoefficients,Residual.CosineUse.arc,List.map_map,Function.comp_def] using h

/-- Search is over explicit finite rational proofs, with all twelve
coefficients and the frozen stage checked. -/
def boundCheck (stage : Fin 4) (target : Fin 12 → ℚ) (rhs : ℚ) : Bool :=
  decide (∃ r : Fin LinearBounds.Input.recordCount,
    (LinearBounds.Input.records r).stage.val = stage.val ∧
    (∀ j, (LinearBounds.Input.records r).target j = target j) ∧
    (LinearBounds.Input.records r).rhs ≤ rhs)

theorem boundCheck_sound (stage : Fin 4) (target : Fin 12 → ℚ) (rhs : ℚ)
    (hc : boundCheck stage target rhs = true) (X : PhysicalRealization)
    (hs : (Stages.Input.state stage).Holds (phase X.gap)) :
    DiskCovering.N17.Lower.Candidate.LinearBounds.linear target X.gap ≤ (rhs : ℝ) := by
  have hh : ∃ r : Fin LinearBounds.Input.recordCount,
      (LinearBounds.Input.records r).stage.val=stage.val ∧
      (∀ j,(LinearBounds.Input.records r).target j=target j) ∧
      (LinearBounds.Input.records r).rhs≤rhs := by
    simpa only [boundCheck,decide_eq_true_eq] using hc
  obtain ⟨r,hr,ht,hbound⟩ := hh
  have hi : (⟨(LinearBounds.Input.records r).stage.val,by omega⟩ : Fin 4)=stage :=
    Fin.ext hr
  have h := LinearBounds.Input.record_sound r X (by simpa only [hi] using hs)
  have he : (LinearBounds.Input.records r).target=target := funext ht
  rw [he] at h
  exact h.trans (by exact_mod_cast hbound)

def cosineCheck (stage : Fin 4) (u : CosineUse) : Bool :=
  decide (u.left<12 ∧ u.right<12 ∧ (∀ j ∈ u.gapIndices,j<12) ∧
    (∀ j, arcCoefficients u j=«prefix» u.right j-«prefix» u.left j)) &&
  boundCheck stage (fun j => -arcCoefficients u j)
    (-(Residual.CosineEnvelope.Actual.sourceEnvelope u.envelope).lo) &&
  boundCheck stage (arcCoefficients u)
    (Residual.CosineEnvelope.Actual.sourceEnvelope u.envelope).hi

private theorem circle_dot (u v : ℝ) :
    dot (Geometry.Circle.CirclePhaseBall.point u) (Geometry.Circle.CirclePhaseBall.point v) =
      Real.cos (2*Real.pi*(v-u)) := by
  rw [show 2*Real.pi*(v-u)=2*Real.pi*v-2*Real.pi*u by ring,Real.cos_sub]
  dsimp [Geometry.Circle.CirclePhaseBall.point,dot]
  ring

theorem cosineCheck_sound (stage : Fin 4) (u : CosineUse)
    (hc : cosineCheck stage u = true) (X : PhysicalRealization)
    (hs : (Stages.Input.state stage).Holds (phase X.gap)) (lower : Bool) :
    (RowDescriptor.cosine u lower).eval
      (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap ≤
      (RowDescriptor.cosine u lower).rhs := by
  have hh : (u.left<12 ∧ u.right<12 ∧ (∀ j ∈ u.gapIndices,j<12) ∧
      (∀ j,arcCoefficients u j=«prefix» u.right j-«prefix» u.left j)) ∧
      boundCheck stage (fun j => -arcCoefficients u j)
        (-(Residual.CosineEnvelope.Actual.sourceEnvelope u.envelope).lo)=true ∧
      boundCheck stage (arcCoefficients u)
        (Residual.CosineEnvelope.Actual.sourceEnvelope u.envelope).hi=true := by
    have h := hc
    simp only [cosineCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  obtain ⟨⟨hl,hr,hgaps,hcoef⟩,hlo,hhi⟩ := hh
  have hlow := boundCheck_sound stage _ _ hlo X hs
  have hhigh := boundCheck_sound stage _ _ hhi X hs
  rw [DiskCovering.N17.Lower.Candidate.LinearBounds.linear_neg,linear_arc u hgaps] at hlow
  rw [linear_arc u hgaps] at hhigh
  have harc : u.arc X.gap =
      phase X.gap ⟨u.right,hr⟩-phase X.gap ⟨u.left,hl⟩ := by
    rw [← linear_arc u hgaps]
    have he : arcCoefficients u=(fun j => «prefix» u.right j-«prefix» u.left j) := funext hcoef
    rw [he,DiskCovering.N17.Lower.Candidate.LinearBounds.linear_sub,
      linear_prefix (⟨u.right,hr⟩ : Fin 12),linear_prefix (⟨u.left,hl⟩ : Fin 12)]
  apply Residual.RowDescriptor.cosine_le
  · have hl49 : u.left<49 := by omega
    have hr49 : u.right<49 := by omega
    have hleft : X.node ⟨u.left,hl49⟩=Geometry.Circle.CirclePhaseBall.point (phase X.gap ⟨u.left,hl⟩) :=
      X.anchor ⟨u.left,hl⟩
    have hright : X.node ⟨u.right,hr49⟩=Geometry.Circle.CirclePhaseBall.point (phase X.gap ⟨u.right,hr⟩) :=
      X.anchor ⟨u.right,hr⟩
    simp only [extend,dite_eq_left hl49,dite_eq_left hr49]
    change dot (X.node ⟨u.left,hl49⟩) (X.node ⟨u.right,hr49⟩)=_
    rw [hleft,hright,circle_dot,harc]
  · push_cast at hlow
    exact ⟨by linarith, hhigh⟩

def rodCheck (i j : Nat) (rhs : ℚ) : Bool := decide (
  i<49 ∧ j<49 ∧ localizationRadiusUpper^2≤rhs ∧
  ∃ e : Fin 84,
    (i=(Root.OriginalData.fullEdges e).1.val ∧ j=(Root.OriginalData.fullEdges e).2.val) ∨
    (i=(Root.OriginalData.fullEdges e).2.val ∧ j=(Root.OriginalData.fullEdges e).1.val))

theorem rodCheck_sound (i j : Nat) (rhs : ℚ) (hc : rodCheck i j rhs=true)
    (X : PhysicalRealization) :
    (RowDescriptor.rod i j rhs).eval
      (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap ≤
      (RowDescriptor.rod i j rhs).rhs := by
  have hh : i<49 ∧ j<49 ∧ localizationRadiusUpper^2≤rhs ∧
      ∃ e : Fin 84,
      (i=(Root.OriginalData.fullEdges e).1.val ∧ j=(Root.OriginalData.fullEdges e).2.val) ∨
      (i=(Root.OriginalData.fullEdges e).2.val ∧ j=(Root.OriginalData.fullEdges e).1.val) := by
    simpa only [rodCheck,decide_eq_true_eq] using hc
  obtain ⟨hi,hj,hbudget,e,he⟩ := hh
  have hb : (localizationRadiusUpper : ℝ)^2≤(rhs : ℝ) := by exact_mod_cast hbudget
  simp only [Residual.RowDescriptor.eval,Residual.RowDescriptor.rhs,Residual.RowDescriptor.template,
    extend,dite_eq_left hi,dite_eq_left hj]
  change sqDist (X.node ⟨i,hi⟩) (X.node ⟨j,hj⟩)≤_
  rcases he with ⟨he1,he2⟩ | ⟨he1,he2⟩
  · have hv1 : (⟨i,hi⟩ : Fin 49)=(Root.OriginalData.fullEdges e).1 := Fin.ext he1
    have hv2 : (⟨j,hj⟩ : Fin 49)=(Root.OriginalData.fullEdges e).2 := Fin.ext he2
    rw [hv1,hv2]
    exact (X.rod e).trans hb
  · have hv1 : (⟨i,hi⟩ : Fin 49)=(Root.OriginalData.fullEdges e).2 := Fin.ext he1
    have hv2 : (⟨j,hj⟩ : Fin 49)=(Root.OriginalData.fullEdges e).1 := Fin.ext he2
    rw [hv1,hv2]
    have hsym : sqDist (X.node (Root.OriginalData.fullEdges e).2)
        (X.node (Root.OriginalData.fullEdges e).1)=sqDist (X.node (Root.OriginalData.fullEdges e).1)
        (X.node (Root.OriginalData.fullEdges e).2) := by dsimp [sqDist]; ring
    rw [hsym]
    exact (X.rod e).trans hb

def leCheck (stage : Fin 4) : RowDescriptor → Bool
  | .norm i rhs => decide (i<49 ∧ 1≤rhs)
  | .rod i j rhs => rodCheck i j rhs
  | .linear a rhs => decide (∀ t∈a.toList,t.1<12) && boundCheck stage (coefficients a) rhs
  | .cosine u _ => cosineCheck stage u

def eqCheck : RowDescriptor → Bool
  | .norm i rhs => decide (i<12 ∧ rhs=1)
  | .linear a rhs => decide ((∀ t∈a.toList,t.1<12) ∧ (∀ j,coefficients a j=1) ∧ rhs=1)
  | _ => false

theorem leCheck_sound (stage : Fin 4) (d : RowDescriptor) (hd : leCheck stage d=true)
    (X : PhysicalRealization) (hs : (Stages.Input.state stage).Holds (phase X.gap)) :
    d.eval (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap≤d.rhs := by
  cases d with
  | norm i rhs =>
      have hh : i<49 ∧ 1≤rhs := by simpa only [leCheck,decide_eq_true_eq] using hd
      have hb : (1 : ℝ)≤(rhs : ℝ) := by exact_mod_cast hh.2
      simpa only [Residual.RowDescriptor.eval,Residual.RowDescriptor.rhs,Residual.RowDescriptor.template,
        extend,dite_eq_left hh.1,sqNorm] using (X.norm ⟨i,hh.1⟩).trans hb
  | rod i j rhs => exact rodCheck_sound i j rhs hd X
  | linear a rhs =>
      have hh : (∀ t∈a.toList,t.1<12) ∧ boundCheck stage (coefficients a) rhs=true := by
        simpa only [leCheck,Bool.and_eq_true,decide_eq_true_eq] using hd
      have h := boundCheck_sound stage (coefficients a) rhs hh.2 X hs
      rwa [linear_coefficients a hh.1] at h
  | cosine u lower => exact cosineCheck_sound stage u hd X hs lower

theorem eqCheck_sound (d : RowDescriptor) (hd : eqCheck d=true) (X : PhysicalRealization) :
    d.eval (fun j => (X.node j).1) (fun j => (X.node j).2) X.gap=d.rhs := by
  cases d with
  | norm i rhs =>
      have hh : i<12 ∧ rhs=1 := by simpa only [eqCheck,decide_eq_true_eq] using hd
      have hi49 : i<49 := by omega
      have hnode : X.node ⟨i,hi49⟩=Geometry.Circle.CirclePhaseBall.point (phase X.gap ⟨i,hh.1⟩) :=
        X.anchor ⟨i,hh.1⟩
      simp only [Residual.RowDescriptor.eval,Residual.RowDescriptor.rhs,Residual.RowDescriptor.template,
        extend,dite_eq_left hi49,hnode,hh.2,Rat.cast_one]
      exact Geometry.Basic.UnitReflection.point_unit _
  | rod i j rhs => simp [eqCheck] at hd
  | linear a rhs =>
      have hh : (∀ t∈a.toList,t.1<12) ∧ (∀ j,coefficients a j=1) ∧ rhs=1 := by
        simpa only [eqCheck,decide_eq_true_eq] using hd
      change (a.toList.map (fun t => (t.2 : ℝ)*extend X.gap t.1)).sum=(rhs : ℝ)
      rw [← linear_coefficients a hh.1]
      simp only [DiskCovering.N17.Lower.Candidate.LinearBounds.linear,hh.2.1,Rat.cast_one,one_mul,hh.2.2]
      exact X.gap_sum
  | cosine u lower => simp [eqCheck] at hd

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_le_checks : ∀ i : Fin 26,
    ∀ k : Fin (DiskCovering.N17.Lower.Candidate.AllData.input i).leRows.size,
      leCheck (DiskCovering.N17.Lower.Candidate.Stages.parentIndex i) ((DiskCovering.N17.Lower.Candidate.AllDescriptions.descriptions i).leAt k.val)=true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_eq_checks : ∀ i : Fin 26,
    ∀ k : Fin (DiskCovering.N17.Lower.Candidate.AllData.input i).eqRows.size,
      eqCheck ((DiskCovering.N17.Lower.Candidate.AllDescriptions.descriptions i).eqAt k.val)=true := by
  native_decide

theorem all_necessary_rows (i : Fin 26) (X : PhysicalRealization)
    (hs : (Stages.Input.state (DiskCovering.N17.Lower.Candidate.Stages.parentIndex i)).Holds (phase X.gap)) :
    DiskCovering.N17.Lower.Candidate.Stages.NecessaryRows i X := by
  constructor
  · apply (DiskCovering.N17.Lower.Candidate.AllDescriptions.descriptions i).le_sound (DiskCovering.N17.Lower.Candidate.AllData.input i)
      (DiskCovering.N17.Lower.Candidate.AllDescriptions.description_check i)
    intro k
    exact leCheck_sound (DiskCovering.N17.Lower.Candidate.Stages.parentIndex i) _ (actual_le_checks i k) X hs
  · apply (DiskCovering.N17.Lower.Candidate.AllDescriptions.descriptions i).eq_sound (DiskCovering.N17.Lower.Candidate.AllData.input i)
      (DiskCovering.N17.Lower.Candidate.AllDescriptions.description_check i)
    intro k
    exact eqCheck_sound _ (actual_eq_checks i k) X

/-- All real candidate realizations obey the final rectangle, with the
complete original 12+12+2 sequence and no semantic premises remaining. -/
theorem full_domain_final_box (X : PhysicalRealization) :
    DiskCovering.N17.Lower.Candidate.Localization.PhaseBox (fun i : Fin 11 => phase X.gap i.succ) :=
  DiskCovering.N17.Lower.Candidate.Stages.final_box_of_rows all_necessary_rows X

end DiskCovering.N17.Lower.Candidate.Necessary
