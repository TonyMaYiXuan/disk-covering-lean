module

public import DiskCovering.N24.Lower.B16.PhaseSamples
public import DiskCovering.N24.Lower.B15.Rings.Phase.Payments

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhaseSamples
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section

def node (a : Axis → ℚ) : Port → ℚ := Fin.cases 0 a
def arg (a : Axis → ℚ) (q : Pairs) := node a q.2-node a q.1
def ordered (a : Axis → ℚ) := decide (∀ q : Pairs, q.1<q.2 →
  lo (q.2.val-q.1.val)≤arg a q ∧ arg a q≤hi (q.2.val-q.1.val))

theorem angle_cast (a : Axis → ℚ) (q : Pairs) :
    (arg a q:ℝ)=DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q (fun i => (a i:ℝ)) := by
  have val (i : Port) : (node a i:ℝ)=θ (fun i => (a i:ℝ)) i := by
    cases i using Fin.cases <;> simp [node,θ]
  simp [arg,DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle,val]

theorem in_range (a : Axis → ℚ) (h : ordered a=true) : InRange (fun i => (a i:ℝ)) := by
  intro p hp
  obtain ⟨u,v⟩ := of_decide_eq_true h p hp
  rw [←angle_cast]
  exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩

export B16.PhaseSamples (Sample sample sample_sound)

abbrev Packet := Array (Array Sample)
def response (n : Net) : DiskCovering.Energy.Graph.RoundedSchur.Table :=
  let W:=result n
  DiskCovering.Energy.Graph.RoundedSchur.tableOfMatrix (fun i j : Port=>W (port i) (port j))

def packetFor (W : DiskCovering.Energy.Graph.RoundedSchur.Table) (a : Axis → ℚ) : Packet :=
  Array.ofFn (fun i : Port => Array.ofFn (fun j : Port =>
    if i < j then sample ((DiskCovering.Energy.Graph.RoundedSchur.tableView W i j:ℚ)/scale) (arg a (i,j)) else ⟨0,pointBounds 0⟩))

def packet (n : Net) (a : Axis → ℚ) := packetFor (response n) a

def cell (s : Packet) (q : Pairs) : Sample :=
  (s.getD q.1.val #[]).getD q.2.val ⟨0,pointBounds 0⟩

def energyLower (s : Packet) := ∑ q : Pairs,(cell s q).lower
def gradient (s : Packet) (i : Axis) : Bounds :=
  ⟨∑ q : Pairs,(scaleBounds (cell s q).derivative (pairForm q i)).lo,
   ∑ q : Pairs,(scaleBounds (cell s q).derivative (pairForm q i)).hi⟩
def actualDerivative (n : Net) (a : Axis → ℝ) (i : Axis) : ℝ :=
  ∑ q : Pairs,4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q a)*(pairForm q i:ℝ)

private theorem in_unit (a : Axis → ℚ) (h : ordered a=true) (q : Pairs) (p : q.1<q.2) :
    0≤arg a q ∧ arg a q≤1 := by
  obtain ⟨l,t⟩:=of_decide_eq_true h q p
  exact ⟨(le_max_left _ _).trans l,t.trans (min_le_left _ _)⟩

theorem pair_sample (n : Net) (a : Axis → ℚ) (h : ordered a=true) (q : Pairs) :
    ((cell (packet n a) q).lower:ℝ)≤2*(weight n q:ℝ)*(1-Real.cos (2*Real.pi*DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q (fun i=>(a i:ℝ)))) ∧
    Contains (cell (packet n a) q).derivative
      (4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q (fun i=>(a i:ℝ)))) := by
  have slot (W : DiskCovering.Energy.Graph.RoundedSchur.Table) :
      cell (packetFor W a) q =
      if q.1 < q.2 then sample ((DiskCovering.Energy.Graph.RoundedSchur.tableView W q.1 q.2 : ℚ) / scale) (arg a q)
      else ⟨0, pointBounds 0⟩ := by
    simp only [cell, packetFor, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
      dite_eq_left q.1.isLt, dite_eq_left q.2.isLt, Option.getD_some]
  have entry := slot (response n)
  change cell (packet n a) q = _ at entry
  by_cases e : q.1 < q.2
  · rw [ite_eq_left e] at entry
    have eq : ((DiskCovering.Energy.Graph.RoundedSchur.tableView (response n) q.1 q.2 : ℚ) / scale) = weight n q := by
      simp only [response, DiskCovering.Energy.Graph.RoundedSchur.tableView_ofMatrix, weight, conductance, ite_eq_left e]
    rw [eq] at entry
    rw [entry, ← angle_cast]
    exact sample_sound (weight n q) (arg a q) (by unfold weight; positivity) (in_unit a h q e)
  · rw [ite_eq_right e] at entry
    rw [entry]
    simp [weight, conductance, e, Contains, pointBounds]

theorem energy_bound (n : Net) (a : Axis → ℚ) (h : ordered a=true) :
    (energyLower (packet n a):ℝ)≤E n (fun i=>(a i:ℝ)) := by
  simpa [energyLower,E] using Finset.sum_le_sum (s:=Finset.univ) (fun q _=> (pair_sample n a h q).1)

theorem gradient_mem (n : Net) (a : Axis → ℚ) (h : ordered a=true) (i : Axis) :
    Contains (gradient (packet n a) i) (actualDerivative n (fun j=>(a j:ℝ)) i) := by
  have one (q : Pairs) := scaleBounds_contains (pair_sample n a h q).2 (pairForm q i)
  dsimp [gradient,Contains,actualDerivative]
  push_cast
  exact ⟨Finset.sum_le_sum (fun q _ => by simpa [mul_comm,mul_assoc,mul_left_comm] using (one q).1),
    Finset.sum_le_sum (fun q _ => by simpa [mul_comm,mul_assoc,mul_left_comm] using (one q).2)⟩

theorem linear_eval (n : Net) (a y : Axis → ℝ) :
    DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.linear n a y = ∑ i,actualDerivative n a i*(y i-a i) := by
  have step (q : Pairs) : DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q y-DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle q a = ∑ i,(pairForm q i:ℝ)*(y i-a i) := by
    have applyUnit (p : Port) (u : Axis → ℝ) : (∑ i,(unit p i:ℝ)*u i)=θ u p := by
      cases p using Fin.cases <;> simp [unit,θ,apply_ite,ite_mul]
    simp only [pairForm,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,mul_sub,applyUnit,DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.angle]
  simp only [DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.linear,step,Finset.mul_sum,actualDerivative,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro q _
  ring

end
end DiskCovering.N24.Lower.B15.Rings.Phase.PhaseSamples
