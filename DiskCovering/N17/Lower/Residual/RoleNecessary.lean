module

public import DiskCovering.N17.Lower.Residual.AllRoleData
meta import DiskCovering.N17.Lower.Residual.AllRoleData

@[expose] public section

/-! All original necessary rows, and hence all 62 exclusions, for arbitrary
physical realizations of the original role graphs.  B11 wraparound cosine
arcs are transported by `cos(2π(1-x))=cos(2πx)`, not by a symmetry assumption
on the unknown configuration. -/

namespace DiskCovering.N17.Lower.Residual.Roles
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap sqNorm vsub)

open scoped BigOperators
open Energy.Graph.Exact.SparseGram
open Geometry.UnitDiskVoronoi

def coefficients {b : Nat} (a : Array (Nat × ℚ)) (j : Fin b) : ℚ :=
  (a.toList.map (fun t => if j.val=t.1 then t.2 else 0)).sum
def arcCoefficients {b : Nat} (u : CosineUse) (j : Fin b) : ℚ :=
  (u.gapIndices.map (fun i => if j.val=i then (1 : ℚ) else 0)).sum

theorem linear_coefficients {b : Nat} (a : Array (Nat × ℚ))
    (ha : ∀ t∈a.toList,t.1<b) (gap : Fin b → ℝ) :
    linear (coefficients a) gap=(a.toList.map (fun t => (t.2 : ℝ)*extend gap t.1)).sum :=
  phaseList_eval a.toList ha gap

theorem linear_arc {b : Nat} (u : CosineUse) (hu : ∀ j∈u.gapIndices,j<b)
    (gap : Fin b → ℝ) : linear (arcCoefficients u) gap=u.arc gap := by
  have hh : ∀ t∈u.gapIndices.map (fun j => (j,(1 : ℚ))),t.1<b := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact hu j hj
  have h := phaseList_eval (u.gapIndices.map (fun j => (j,(1 : ℚ)))) hh gap
  simpa [linear,arcCoefficients,DiskCovering.N17.Lower.Residual.CosineUse.arc,List.map_map,Function.comp_def] using h

def cosineCheck (B : Bundle) (u : CosineUse) : Bool :=
  decide (u.left<B.graph.n ∧ u.right<B.graph.n ∧
    u.left<B.graph.b ∧ u.right<B.graph.b ∧ (∀ j∈u.gapIndices,j<B.graph.b) ∧
    ((∀ j : Fin B.graph.b,arcCoefficients u j=
        prefixCoefficient u.right j-prefixCoefficient u.left j) ∨
     (∀ j : Fin B.graph.b,arcCoefficients u j=
        1-(prefixCoefficient u.right j-prefixCoefficient u.left j)))) &&
  B.boundCheck (fun j => -arcCoefficients u j)
    (-(CosineEnvelope.Actual.sourceEnvelope u.envelope).lo) &&
  B.boundCheck (arcCoefficients u) (CosineEnvelope.Actual.sourceEnvelope u.envelope).hi

private theorem circle_dot (u v : ℝ) :
    dot (boundaryPoint u) (boundaryPoint v)=Real.cos (2*Real.pi*(v-u)) := by
  rw [boundaryPoint_dot]
  rw [show 2*Real.pi*(u-v)= -(2*Real.pi*(v-u)) by ring,Real.cos_neg]

private theorem cos_complement (t : ℝ) :
    Real.cos (2*Real.pi*(1-t))=Real.cos (2*Real.pi*t) := by
  rw [show 2*Real.pi*(1-t)=2*Real.pi-2*Real.pi*t by ring,
    Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
  ring

theorem cosineCheck_sound (B : Bundle) (input : Input) (hB : B.check input=true)
    (u : CosineUse) (hc : cosineCheck B u=true) (X : PhysicalRealization B.graph)
    (lower : Bool) : (RowDescriptor.cosine u lower).eval X.x X.y X.gap≤
      (RowDescriptor.cosine u lower).rhs := by
  have hh : (u.left<B.graph.n ∧ u.right<B.graph.n ∧
      u.left<B.graph.b ∧ u.right<B.graph.b ∧ (∀ j∈u.gapIndices,j<B.graph.b) ∧
      ((∀ j : Fin B.graph.b,arcCoefficients u j=prefixCoefficient u.right j-prefixCoefficient u.left j) ∨
       (∀ j : Fin B.graph.b,arcCoefficients u j=1-(prefixCoefficient u.right j-prefixCoefficient u.left j)))) ∧
      B.boundCheck (fun j => -arcCoefficients u j)
        (-(CosineEnvelope.Actual.sourceEnvelope u.envelope).lo)=true ∧
      B.boundCheck (arcCoefficients u) (CosineEnvelope.Actual.sourceEnvelope u.envelope).hi=true := by
    have h := hc
    simp only [cosineCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  obtain ⟨⟨hln,hrn,hl,hr,hgaps,hcoef⟩,hlo,hhi⟩ := hh
  have hlow := B.bound_sound input hB _ _ hlo X
  have hhigh := B.bound_sound input hB _ _ hhi X
  rw [linear_neg,linear_arc u hgaps] at hlow
  rw [linear_arc u hgaps] at hhigh
  have harc : u.arc X.gap=«prefix» X.gap u.right-«prefix» X.gap u.left ∨
      u.arc X.gap=1-(«prefix» X.gap u.right-«prefix» X.gap u.left) := by
    rcases hcoef with hcoef | hcoef
    · left
      rw [← linear_arc u hgaps]
      have he : arcCoefficients u=(fun j : Fin B.graph.b =>
          prefixCoefficient u.right j-prefixCoefficient u.left j) := funext hcoef
      rw [he,linear_sub,linear_prefix,linear_prefix]
    · right
      rw [← linear_arc u hgaps]
      have he : arcCoefficients u=(fun j : Fin B.graph.b =>
          1-(prefixCoefficient u.right j-prefixCoefficient u.left j)) := funext hcoef
      rw [he,linear_sub,linear_sub,linear_prefix,linear_prefix]
      simp only [linear,Rat.cast_one,one_mul,X.gap_sum]
  apply DiskCovering.N17.Lower.Residual.RowDescriptor.cosine_le
  · simp only [extend,dite_eq_left hln,dite_eq_left hrn,PhysicalRealization.x,PhysicalRealization.y]
    change dot (X.node u.left) (X.node u.right)=_
    rw [X.anchor u.left hl,X.anchor u.right hr,circle_dot]
    rcases harc with ha | ha
    · rw [ha]
    · rw [ha,cos_complement]
  · push_cast at hlow
    exact ⟨by linarith,hhigh⟩

def rodCheck (g : Graph) (i j : Nat) (rhs : ℚ) : Bool :=
  decide (i<g.n ∧ j<g.n ∧ U^2≤rhs ∧ ((i,j)∈g.edges ∨ (j,i)∈g.edges))

theorem rodCheck_sound (g : Graph) (i j : Nat) (rhs : ℚ)
    (hc : rodCheck g i j rhs=true) (X : PhysicalRealization g) :
    (RowDescriptor.rod i j rhs).eval X.x X.y X.gap≤(RowDescriptor.rod i j rhs).rhs := by
  have hh : i<g.n ∧ j<g.n ∧ U^2≤rhs ∧ ((i,j)∈g.edges ∨ (j,i)∈g.edges) :=
    of_decide_eq_true hc
  obtain ⟨hi,hj,hbudget,hedge⟩ := hh
  have hrod : length (vsub (X.node i) (X.node j))≤(U : ℝ) := by
    rcases hedge with he | he
    · exact X.rod (i,j) he
    · simpa only [length_vsub_swap] using X.rod (j,i) he
  have hs := (sq_le_sq₀ (length_nonneg _) (by norm_num [U] : (0 : ℝ)≤U)).2 hrod
  rw [length_sq] at hs
  have hb : (U : ℝ)^2≤(rhs : ℝ) := by exact_mod_cast hbudget
  simpa only [DiskCovering.N17.Lower.Residual.RowDescriptor.eval,DiskCovering.N17.Lower.Residual.RowDescriptor.rhs,DiskCovering.N17.Lower.Residual.RowDescriptor.template,
    extend,dite_eq_left hi,dite_eq_left hj,PhysicalRealization.x,PhysicalRealization.y,sqNorm,vsub,sqDist]
    using hs.trans hb

def leCheck (B : Bundle) : RowDescriptor → Bool
  | .norm i rhs => decide (i<B.graph.n ∧ (1≤rhs ∨ (i∈B.graph.originNodes ∧ U^2≤rhs)))
  | .rod i j rhs => rodCheck B.graph i j rhs
  | .linear a rhs => decide (∀ t∈a.toList,t.1<B.graph.b) && B.boundCheck (coefficients a) rhs
  | .cosine u _ => cosineCheck B u

def eqCheck (g : Graph) : RowDescriptor → Bool
  | .norm i rhs => decide (i<g.n ∧ i<g.b ∧ rhs=1)
  | .linear a rhs => decide ((∀ t∈a.toList,t.1<g.b) ∧
      (∀ j : Fin g.b,coefficients a j=1) ∧ rhs=1)
  | _ => false

theorem leCheck_sound (B : Bundle) (input : Input) (hB : B.check input=true)
    (d : RowDescriptor) (hd : leCheck B d=true) (X : PhysicalRealization B.graph) :
    d.eval X.x X.y X.gap≤d.rhs := by
  cases d with
  | norm i rhs =>
    have hh : i<B.graph.n ∧ (1≤rhs ∨ (i∈B.graph.originNodes ∧ U^2≤rhs)) := of_decide_eq_true hd
    have h : sqNorm (X.node i)≤(rhs : ℝ) := by
      rcases hh.2 with hb | ⟨hi,hb⟩
      · exact (X.norm i hh.1).trans (by exact_mod_cast hb)
      · exact (X.origin i hi).trans (by exact_mod_cast hb)
    simpa only [DiskCovering.N17.Lower.Residual.RowDescriptor.eval,DiskCovering.N17.Lower.Residual.RowDescriptor.rhs,DiskCovering.N17.Lower.Residual.RowDescriptor.template,
      extend,dite_eq_left hh.1,PhysicalRealization.x,PhysicalRealization.y,sqNorm] using h
  | rod i j rhs => exact rodCheck_sound B.graph i j rhs hd X
  | linear a rhs =>
    have hh : (∀ t∈a.toList,t.1<B.graph.b) ∧ B.boundCheck (coefficients a) rhs=true := by
      simpa only [leCheck,Bool.and_eq_true,decide_eq_true_eq] using hd
    have h := B.bound_sound input hB (coefficients a) rhs hh.2 X
    rwa [linear_coefficients a hh.1] at h
  | cosine u lower => exact cosineCheck_sound B input hB u hd X lower

theorem eqCheck_sound (g : Graph) (d : RowDescriptor) (hd : eqCheck g d=true)
    (X : PhysicalRealization g) : d.eval X.x X.y X.gap=d.rhs := by
  cases d with
  | norm i rhs =>
    have hh : i<g.n ∧ i<g.b ∧ rhs=1 := of_decide_eq_true hd
    simp only [DiskCovering.N17.Lower.Residual.RowDescriptor.eval,DiskCovering.N17.Lower.Residual.RowDescriptor.rhs,DiskCovering.N17.Lower.Residual.RowDescriptor.template,
      extend,dite_eq_left hh.1,PhysicalRealization.x,PhysicalRealization.y,hh.2.2,Rat.cast_one]
    change sqNorm (X.node i)=1
    rw [X.anchor i hh.2.1,boundaryPoint_sqNorm]
  | rod i j rhs => simp [eqCheck] at hd
  | linear a rhs =>
    have hh : (∀ t∈a.toList,t.1<g.b) ∧ (∀ j : Fin g.b,coefficients a j=1) ∧ rhs=1 :=
      of_decide_eq_true hd
    change (a.toList.map (fun t => (t.2 : ℝ)*extend X.gap t.1)).sum=(rhs : ℝ)
    rw [← linear_coefficients a hh.1]
    simp only [linear,hh.2.1,Rat.cast_one,one_mul,hh.2.2]
    exact X.gap_sum
  | cosine u lower => simp [eqCheck] at hd

namespace Actual

set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem actual_le_checks : ∀ i : Fin 62,∀ k : Fin (physicalInput i).leRows.size,
    leCheck (bundle i) ((descriptions i).leAt k.val)=true := by native_decide

theorem actual_eq_checks : ∀ i : Fin 62,∀ k : Fin (physicalInput i).eqRows.size,
    eqCheck (bundle i).graph ((descriptions i).eqAt k.val)=true := by native_decide

/-- Every inequality in the unchanged original array follows from the same
physical nodes and independent gap variables. -/
theorem necessary_le (i : Fin 62) (X : PhysicalRealization (bundle i).graph) :
    ∀ k, ((physicalInput i).problem.leRow k).eval
      (Energy.Graph.GramAffineBound.coordinates X.x X.y X.gap) ≤
        ((physicalInput i).problem.leRow k).rhs :=
  (descriptions i).le_sound (physicalInput i) (description_check i)
    X.x X.y X.gap (fun k => leCheck_sound (bundle i) (originalInput i)
      (all_bundle_checks i) _ (actual_le_checks i k) X)

/-- The original unit-anchor equations and whole-circle equation are supplied
by that same realization, with no new numerical or geometric premise. -/
theorem necessary_eq (i : Fin 62) (X : PhysicalRealization (bundle i).graph) :
    ∀ k, ((physicalInput i).problem.eqRow k).eval
      (Energy.Graph.GramAffineBound.coordinates X.x X.y X.gap) =
        ((physicalInput i).problem.eqRow k).rhs :=
  (descriptions i).eq_sound (physicalInput i) (description_check i)
    X.x X.y X.gap (fun k => eqCheck_sound (bundle i).graph _ (actual_eq_checks i k) X)

/-- Every one of the original 62 role networks is impossible, on its complete
continuous independent phase domain.  The caller supplies the actual role
realization.  All 62 actual origin-node lists are empty; the generic realization
language still retains that field so no source premise can be silently dropped.
-/
theorem exclusion (i : Fin 62) (X : PhysicalRealization (bundle i).graph) : False := by
  have h := checkInput_sound (physicalInput i) (physicalInput_check i)
    X.x X.y X.gap (necessary_le i X) (necessary_eq i X) (fun j => X.norm j.val j.isLt)
  have hz := DiskCovering.N17.Lower.Residual.AllChecks.actual_objectives i
  have hg : (physicalInput i).objective.gram = #[] := by
    simpa only [physicalInput_eq, originalInput] using hz.1
  have hp : (physicalInput i).objective.phase = #[] := by
    simpa only [physicalInput_eq, originalInput] using hz.2.1
  have heval : ((physicalInput i).objective.toRow
      (bundle i).graph.n (bundle i).graph.b).eval
        (Energy.Graph.GramAffineBound.coordinates X.x X.y X.gap) = 0 := by
    simp [Energy.Graph.GramAffineBound.Row.eval, Energy.Graph.GramAffineBound.linear,
      Energy.Graph.Exact.SparseGram.PackedRow.toRow, Energy.Graph.Exact.SparseGram.PackedRow.gramCoefficient, Energy.Graph.Exact.SparseGram.PackedRow.phaseCoefficient, hg, hp]
  change ((physicalInput i).objective.toRow (bundle i).graph.n (bundle i).graph.b).eval
    (Energy.Graph.GramAffineBound.coordinates X.x X.y X.gap) +
      ((physicalInput i).constant : ℝ) ≤ ((physicalInput i).bound : ℝ) at h
  rw [heval] at h
  have hc : (physicalInput i).constant = 0 := by
    simpa only [physicalInput_eq, originalInput] using hz.2.2.1
  have hnQ : (physicalInput i).bound < 0 := by
    simpa only [physicalInput_eq, originalInput] using hz.2.2.2
  have hn : ((physicalInput i).bound : ℝ) < 0 := by exact_mod_cast hnQ
  rw [hc] at h
  norm_num at h
  linarith

end Actual
end DiskCovering.N17.Lower.Residual.Roles
