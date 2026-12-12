module

public import DiskCovering.N27.Lower.Residual.OrdinaryRodTable
public import DiskCovering.N27.Lower.Residual.OrdinaryHomogeneous
public import DiskCovering.N27.Lower.Residual.PhysicalPositions
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! One common physical center map for arbitrary finite owner counts. Only the
positive original rods are premises. The deficit domain includes every
closed cyclic gap between zero and `cap`, with its exact total angle 2π. -/
namespace DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical
open DiskCovering.Energy.Graph (weightedEnergy)
open scoped BigOperators
open DiskCovering.N27.Lower.Residual.OrdinaryEnergy DiskCovering.Exact.Interval
variable {B : ℕ}

def cap : ℚ := 465791/1000000

def massBounds (B : ℕ) : Bounds :=
  subBounds (pointBounds ((B : ℚ)*cap)) (scaleBounds DiskCovering.Exact.Interval.ScalarTrigInterval.piBounds 2)

def system (B : ℕ) : DiskCovering.Exact.Interval.AffineBound.System B 2 where
  A := fun i _ => if i=0 then 1 else -1
  rhs := ![(massBounds B).lo, -(massBounds B).hi]
  box := fun _ => ⟨0,cap⟩

def «prefix» (i j : Fin B) : ℚ := if j.val < i.val then 1 else 0

def frequency (p : Fin B × Fin B) (j : Fin B) : ℚ :=
  «prefix» p.1 j-«prefix» p.2 j

def constant (p : Fin B × Fin B) : ℚ := ((p.2.val : ℚ)-(p.1.val : ℚ))*cap

noncomputable def angles (x : RVec B) (i : Fin B) : ℝ :=
  (i.val : ℝ)*(cap : ℝ)-DiskCovering.N27.Lower.Residual.OrdinaryEnergy.dot («prefix» i) x

/-- The actual boundary need not start at angle zero, and its orientation
may be reversed. This frame does not alter the physical center map. -/
noncomputable def framedAngle (origin : ℝ) (reverse : Bool) (a : ℝ) : ℝ :=
  origin + if reverse then -a else a

def Deficits (x : RVec B) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ (cap : ℝ)) ∧ ∑ i, x i= (B : ℝ)*(cap : ℝ)-2*Real.pi

theorem deficits_holds {x : RVec B} (hx : Deficits x) : (system B).Holds x := by
  have hm : Contains (massBounds B) (∑ i, x i) := by
    rw [hx.2]
    have hh := subBounds_contains (pointBounds_contains ((B : ℚ)*cap))
      (scaleBounds_contains DiskCovering.Exact.Interval.ScalarTrigInterval.pi_contains 2)
    convert hh using 1 <;> simp [massBounds, mul_comm]
  constructor
  · intro i
    simpa only [system, Contains, Rat.cast_zero] using hx.1 i
  · intro i
    fin_cases i
    · simpa [system, DiskCovering.Exact.Interval.AffineBound.dot] using hm.1
    · have hh := neg_le_neg hm.2
      simpa [system, DiskCovering.Exact.Interval.AffineBound.dot, Finset.sum_neg_distrib] using hh

theorem phase_identity (p : Fin B × Fin B) (x : RVec B) :
    (constant p : ℝ)+DiskCovering.N27.Lower.Residual.OrdinaryEnergy.dot (frequency p) x=angles x p.2-angles x p.1 := by
  simp only [constant, frequency, «prefix», angles, DiskCovering.N27.Lower.Residual.OrdinaryEnergy.dot, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
  ring

/-- A compact finite LP proposal; its full residual is always rechecked. -/
def price (g : Fin B → Bounds) (tau : ℚ) : DiskCovering.Exact.Interval.AffineBound.Certificate B 2 :=
  DiskCovering.N27.Lower.Exact.AffineReplay.propose (system B) g (.explicit ![max tau 0,max (-tau) 0])

structure Certificate (B free rods pairs : ℕ) where
  data : Data
  harmonic : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate B free rods pairs
  rawRod : Fin rods → data.Rod
  vertex : Fin (B+free) → Hub ⊕ ℕ
  model : Model B pairs 2
  evidence : Evidence B 2

namespace Certificate

def check {f e k : ℕ} (c : Certificate B f e k) (target : ℚ) : Bool :=
  c.data.check && DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic &&
  c.evidence.check c.model target && decide (
    c.data.geometry.B=B ∧ c.data.positiveScope=true ∧
    c.model.system.A=(system B).A ∧ c.model.system.rhs=(system B).rhs ∧ c.model.system.box=(system B).box ∧
    (∀ e, (c.vertex (c.harmonic.edges e).1,c.vertex (c.harmonic.edges e).2)=
      c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e=(c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i, c.vertex (Fin.castAdd f i)=.inl (.anchor i.val)) ∧
    (∀ e, c.model.weight e=c.harmonic.coefficients e ∧
      c.model.frequency e=frequency (c.harmonic.pairs e) ∧
      c.model.constant e=constant (c.harmonic.pairs e)))

/-- One actual arm table for all harmonic edges at the original physical addresses. -/
def binding {f e k : ℕ} (c : Certificate B f e k) : Bool :=
  let table := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.materialize c.data.geometry
  decide (
    c.data.geometry.B=B ∧ c.data.positiveScope=true ∧
    c.model.system.A=(system B).A ∧ c.model.system.rhs=(system B).rhs ∧ c.model.system.box=(system B).box ∧
    (∀ e, (c.vertex (c.harmonic.edges e).1,c.vertex (c.harmonic.edges e).2)=
      DiskCovering.N27.Lower.Residual.OrdinaryRodTable.ends table (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e=(c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i, c.vertex (Fin.castAdd f i)=.inl (.anchor i.val)) ∧
    (∀ e, c.model.weight e=c.harmonic.coefficients e ∧
      c.model.frequency e=frequency (c.harmonic.pairs e) ∧
      c.model.constant e=constant (c.harmonic.pairs e)))

def checkPacked {f e k : ℕ} (c : Certificate B f e k) (target : ℚ) : Bool :=
  c.data.check && DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic &&
  c.evidence.check c.model target && c.binding

theorem checkPacked_eq {f e k : ℕ} (c : Certificate B f e k) (target : ℚ) :
    c.checkPacked target=c.check target := by
  simp only [checkPacked,binding,DiskCovering.N27.Lower.Residual.OrdinaryRodTable.ends_eq,check]

@[csimp] theorem check_eq_packed : @check = @checkPacked := by
  funext B f e k c target
  exact (c.checkPacked_eq target).symm

private theorem circle_chord (a b : ℝ) :
    sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b)=2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith [Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b]

theorem circle_chord_framed (origin a b : ℝ) (reverse : Bool) :
    sqDist (Real.cos (framedAngle origin reverse a),Real.sin (framedAngle origin reverse a))
      (Real.cos (framedAngle origin reverse b),Real.sin (framedAngle origin reverse b)) =
      2*(1-Real.cos (b-a)) := by
  rw [circle_chord]
  cases reverse
  · change 2*(1-Real.cos (origin+b-(origin+a)))=2*(1-Real.cos (b-a))
    rw [show origin+b-(origin+a)=b-a by ring]
  · change 2*(1-Real.cos (origin+ -b-(origin+ -a)))=2*(1-Real.cos (b-a))
    rw [show origin+ -b-(origin+ -a)=-(b-a) by ring, Real.cos_neg]

theorem sound_framed {f e k actualCount : ℕ} (c : Certificate B f e k) (target : ℚ)
    (h : c.check target=true) (C : Fin actualCount → Point) (p : Placement actualCount)
    (s : ℝ) (x : RVec B) (origin : ℝ) (reverse : Bool) (hp : p.Premises c.data C s)
    (hanchors : ∀ i : Fin B, p.anchors i.val=
      (Real.cos (framedAngle origin reverse (angles x i)),
       Real.sin (framedAngle origin reverse (angles x i))))
    (hx : Deficits x) (hs : s^2 ≤ (target : ℝ)) : False := by
  have hh : c.data.check=true ∧ DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic=true ∧
      c.evidence.check c.model target=true ∧ (
      c.data.geometry.B=B ∧ c.data.positiveScope=true ∧
      c.model.system.A=(system B).A ∧ c.model.system.rhs=(system B).rhs ∧ c.model.system.box=(system B).box ∧
      (∀ e, (c.vertex (c.harmonic.edges e).1,c.vertex (c.harmonic.edges e).2)=
        c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
        c.harmonic.weights e=(c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
      (∀ i, c.vertex (Fin.castAdd f i)=.inl (.anchor i.val)) ∧
      (∀ e, c.model.weight e=c.harmonic.coefficients e ∧
        c.model.frequency e=frequency (c.harmonic.pairs e) ∧
        c.model.constant e=constant (c.harmonic.pairs e))) := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  rcases hh with ⟨_,hH,hE,_,_,hA,hrhs,hbox,hrods,hboundary,hmodel⟩
  let z : Fin (B+f) → Point := fun v => p.position C (c.vertex v)
  have hz (e : Fin e) : sqDist (z (c.harmonic.edges e).1) (z (c.harmonic.edges e).2) ≤ s^2 := by
    have left : c.vertex (c.harmonic.edges e).1 = (c.data.geometry.endpoints (c.rawRod e)).1 :=
      congrArg Prod.fst (hrods e).1
    have right : c.vertex (c.harmonic.edges e).2 = (c.data.geometry.endpoints (c.rawRod e)).2 :=
      congrArg Prod.snd (hrods e).1
    dsimp [z]
    rw [left,right]
    exact hp (c.rawRod e) (hrods e).2.1
  have hb (i : Fin B) : z (Fin.castAdd f i)=
      (Real.cos (framedAngle origin reverse (angles x i)),
       Real.sin (framedAngle origin reverse (angles x i))) := by
    simpa only [z,hboundary i,DiskCovering.N27.Lower.Residual.Placement.position_roles] using hanchors i
  have hu := DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.sound c.harmonic hH
    (fun i => framedAngle origin reverse (angles x i)) z (s^2) hb hz
  have heq : weightedEnergy c.harmonic.pairs (fun e => (c.harmonic.coefficients e : ℝ))
      (fun i => (Real.cos (framedAngle origin reverse (angles x i)),
                 Real.sin (framedAngle origin reverse (angles x i))))=c.model.energy x := by
    unfold weightedEnergy OrdinaryEnergy.Model.energy
    apply Finset.sum_congr rfl
    intro e _
    rw [circle_chord_framed,← phase_identity]
    simp only [OrdinaryEnergy.Model.phase,(hmodel e).1,(hmodel e).2.1,(hmodel e).2.2]
    ring
  rw [heq] at hu
  have hsys : c.model.system.Holds x := by
    have hd := deficits_holds hx
    constructor
    · simpa only [hbox] using hd.1
    · intro i
      simpa only [hA,hrhs] using hd.2 i
  have hl := c.evidence.sound c.model target hE x hsys
  exact (not_lt_of_ge (hu.trans hs)) hl

theorem sound {f e k actualCount : ℕ} (c : Certificate B f e k) (target : ℚ)
    (h : c.check target=true) (C : Fin actualCount → Point) (p : Placement actualCount)
    (s : ℝ) (x : RVec B) (hp : p.Premises c.data C s)
    (hanchors : ∀ i : Fin B, p.anchors i.val=(Real.cos (angles x i),Real.sin (angles x i)))
    (hx : Deficits x) (hs : s^2 ≤ (target : ℝ)) : False := by
  apply c.sound_framed target h C p s x 0 false hp _ hx hs
  intro i
  simpa [framedAngle] using hanchors i

end Certificate

structure Entry (B : ℕ) where
  free : ℕ
  rods : ℕ
  pairs : ℕ
  certificate : Certificate B free rods pairs

def Entry.check (entry : Entry B) (target : ℚ) : Bool := entry.certificate.check target

end DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical
