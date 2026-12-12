module

public import DiskCovering.N24.Lower.B16.PhasePayments

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseSamples
open DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseTaylor DiskCovering.Exact.Interval
open scoped BigOperators
noncomputable section

def node (a : Axis → ℚ) : Port → ℚ := Fin.cases 0 a
def arg (a : Axis → ℚ) (q : Pairs) := node a q.2-node a q.1
def ordered (a : Axis → ℚ) := decide (∀ q : Pairs, q.1<q.2 →
  lo (q.2.val-q.1.val)≤arg a q ∧ arg a q≤hi (q.2.val-q.1.val))

theorem angle_cast (a : Axis → ℚ) (q : Pairs) :
    (arg a q:ℝ)=angle q (fun i => (a i:ℝ)) := by
  have val (i : Port) : (node a i:ℝ)=θ (fun i => (a i:ℝ)) i := by
    cases i using Fin.cases <;> simp [node,θ]
  simp [arg,angle,val]

theorem in_range (a : Axis → ℚ) (h : ordered a=true) : InRange (fun i => (a i:ℝ)) := by
  intro p hp
  obtain ⟨u,v⟩ := of_decide_eq_true h p hp
  rw [←angle_cast]
  exact ⟨by exact_mod_cast u,by exact_mod_cast v⟩

abbrev piBox : Bounds := ⟨314159265358979323846/10^20,314159265358979323847/10^20⟩
theorem pi_mem : Contains piBox Real.pi := by
  dsimp [Contains,piBox]
  push_cast
  exact ⟨by linarith [Real.pi_gt_d20],by linarith [Real.pi_lt_d20]⟩

def prec : ℚ := 10^18
def down (a : ℚ) : ℚ := (⌊a*prec⌋:ℚ)/prec
def up (a : ℚ) : ℚ := (-⌊(-a)*prec⌋:ℚ)/prec

theorem down_le (a : ℚ) : down a≤a := by
  apply (div_le_iff₀ (by norm_num [prec] : (0:ℚ)<prec)).mpr
  exact Int.floor_le _
theorem le_up (a : ℚ) : a≤up a := by
  apply (le_div_iff₀ (by norm_num [prec] : (0:ℚ)<prec)).mpr
  have h:=Int.floor_le ((-a)*prec)
  linarith

def sine (u : ℚ) : Bounds := ⟨down (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).1,up (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).2⟩
def cosUpper (u : ℚ) := up (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds u).2

theorem sine_mem (u : ℚ) (h : 0≤u ∧ u≤1) : Contains (sine u) (Real.sin (2*Real.pi*u)) := by
  obtain ⟨a,b⟩:=DiskCovering.Exact.Interval.RationalTrig.sinTurn_enclosed u h
  have lo : ((sine u).lo : ℝ) ≤ ((DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).1 : ℝ) := by
    exact_mod_cast down_le (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).1
  have hi : ((DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).2 : ℝ) ≤ ((sine u).hi : ℝ) := by
    exact_mod_cast le_up (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds u).2
  exact ⟨lo.trans a, b.trans hi⟩
theorem cos_le (u : ℚ) (h : 0≤u ∧ u≤1) : Real.cos (2*Real.pi*u)≤(cosUpper u:ℝ) :=
  (DiskCovering.Exact.Interval.RationalTrig.cosTurn_enclosed u h).2.trans (by exact_mod_cast le_up (DiskCovering.Exact.Interval.RationalTrig.cosTurnBounds u).2)

structure Sample where
  lower : ℚ
  derivative : Bounds

def sample (w u : ℚ) : Sample := ⟨2*w*(1-cosUpper u),scaleBounds (mulBounds piBox (sine u)) (4*w)⟩

theorem sample_sound (w u : ℚ) (hw : 0≤w) (hu : 0≤u ∧ u≤1) :
    ((sample w u).lower:ℝ)≤2*(w:ℝ)*(1-Real.cos (2*Real.pi*u)) ∧
    Contains (sample w u).derivative (4*Real.pi*(w:ℝ)*Real.sin (2*Real.pi*u)) := by
  obtain ⟨c,s⟩ := And.intro (cos_le u hu) (sine_mem u hu)
  constructor
  · have hwR : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hw2 : 0 ≤ 2 * (w : ℝ) := mul_nonneg (by norm_num) hwR
    have b := mul_le_mul_of_nonneg_left (sub_le_sub_left c 1) hw2
    simpa only [sample, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one] using b
  · have b:=scaleBounds_contains (mulBounds_contains pi_mem s) (4*w)
    change Contains (scaleBounds (mulBounds piBox (sine u)) (4 * w)) _
    convert b using 1
    push_cast
    ring

abbrev Packet := Array (Array Sample)
def packet (n : Net) (a : Axis → ℚ) : Packet :=
  let W:=result n
  Array.ofFn (fun i : Port => Array.ofFn (fun j : Port =>
    if i < j then sample ((W (port i) (port j):ℚ)/scale) (arg a (i,j)) else ⟨0,pointBounds 0⟩))
def cell (s : Packet) (q : Pairs) : Sample :=
  (s.getD q.1.val #[]).getD q.2.val ⟨0,pointBounds 0⟩

def energyLower (s : Packet) := ∑ q : Pairs,(cell s q).lower
def gradient (s : Packet) (i : Axis) : Bounds :=
  ⟨∑ q : Pairs,(scaleBounds (cell s q).derivative (pairForm q i)).lo,
   ∑ q : Pairs,(scaleBounds (cell s q).derivative (pairForm q i)).hi⟩
def actualDerivative (n : Net) (a : Axis → ℝ) (i : Axis) : ℝ :=
  ∑ q : Pairs,4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*angle q a)*(pairForm q i:ℝ)

private theorem in_unit (a : Axis → ℚ) (h : ordered a=true) (q : Pairs) (p : q.1<q.2) :
    0≤arg a q ∧ arg a q≤1 := by
  obtain ⟨l,t⟩:=of_decide_eq_true h q p
  exact ⟨(le_max_left _ _).trans l,t.trans (min_le_left _ _)⟩

theorem pair_sample (n : Net) (a : Axis → ℚ) (h : ordered a=true) (q : Pairs) :
    ((cell (packet n a) q).lower:ℝ)≤2*(weight n q:ℝ)*(1-Real.cos (2*Real.pi*angle q (fun i=>(a i:ℝ)))) ∧
    Contains (cell (packet n a) q).derivative
      (4*Real.pi*(weight n q:ℝ)*Real.sin (2*Real.pi*angle q (fun i=>(a i:ℝ)))) := by
  by_cases e : q.1<q.2
  · have hs:=sample_sound (weight n q) (arg a q) (by unfold weight; positivity) (in_unit a h q e)
    simpa [cell,packet,weight,conductance,e,Array.getD_eq_getD_getElem?,q.1.isLt,q.2.isLt,angle_cast] using hs
  · simp [cell,packet,weight,conductance,e,Array.getD_eq_getD_getElem?,q.1.isLt,q.2.isLt,Contains,pointBounds]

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
    DiskCovering.N24.Lower.B16.PhaseTaylor.linear n a y = ∑ i,actualDerivative n a i*(y i-a i) := by
  have step (q : Pairs) : angle q y-angle q a = ∑ i,(pairForm q i:ℝ)*(y i-a i) := by
    have applyUnit (p : Port) (u : Axis → ℝ) : (∑ i,(unit p i:ℝ)*u i)=θ u p := by
      cases p using Fin.cases <;> simp [unit,θ,apply_ite,ite_mul]
    simp only [pairForm,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,mul_sub,applyUnit,angle]
  simp only [DiskCovering.N24.Lower.B16.PhaseTaylor.linear,step,Finset.mul_sum,actualDerivative,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro q _
  ring

end
end DiskCovering.N24.Lower.B16.PhaseSamples
