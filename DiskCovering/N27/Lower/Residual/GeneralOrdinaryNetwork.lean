module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-! Physical harmonic upper energy, independent of the lower-bound
backend and of any additional angular domain. Every positive source rod
uses the same center map and the same witness. -/
namespace DiskCovering.N27.Lower.Residual.GeneralOrdinaryNetwork
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical DiskCovering.N27.Lower.Residual.OrdinaryEnergy
open scoped BigOperators

structure Certificate (B free rods pairs : ℕ) where
  data : Data
  harmonic : DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.Certificate B free rods pairs
  rawRod : Fin rods → data.Rod
  vertex : Fin (B+free) → Hub ⊕ ℕ
  model : Model B pairs 2

namespace Certificate
def check {B f e k : ℕ} (c : Certificate B f e k) : Bool :=
  c.data.check && DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic && decide (
    c.data.geometry.B=B ∧
    (∀ e,(c.vertex (c.harmonic.edges e).1,c.vertex (c.harmonic.edges e).2)=
      c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
      c.harmonic.weights e=(c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
    (∀ i,c.vertex (Fin.castAdd f i)=.inl (.anchor i.val)) ∧
    (∀ e,c.model.weight e=c.harmonic.coefficients e ∧
      c.model.frequency e=frequency (c.harmonic.pairs e) ∧
      c.model.constant e=constant (c.harmonic.pairs e)))

theorem energy_upper {B f e k actualCount : ℕ} (c : Certificate B f e k)
    (h : c.check=true) (C : Fin actualCount → Point) (p : Placement actualCount)
    (s : ℝ) (x : RVec B) (origin : ℝ) (reverse : Bool) (hp : p.Premises c.data C s)
    (hanchors : ∀ i : Fin B,p.anchors i.val=
      (Real.cos (framedAngle origin reverse (angles x i)),
       Real.sin (framedAngle origin reverse (angles x i)))) : c.model.energy x≤s^2 := by
  have hh : c.data.check=true ∧ DiskCovering.Energy.Harmonic.RationalHarmonicCertificate.check c.harmonic=true ∧ (
      c.data.geometry.B=B ∧
      (∀ e,(c.vertex (c.harmonic.edges e).1,c.vertex (c.harmonic.edges e).2)=
        c.data.geometry.endpoints (c.rawRod e) ∧ c.data.Required (c.rawRod e) ∧
        c.harmonic.weights e=(c.data.weightNat (c.rawRod e) : ℚ)/(c.data.denominator : ℚ)) ∧
      (∀ i,c.vertex (Fin.castAdd f i)=.inl (.anchor i.val)) ∧
      (∀ e,c.model.weight e=c.harmonic.coefficients e ∧
        c.model.frequency e=frequency (c.harmonic.pairs e) ∧
        c.model.constant e=constant (c.harmonic.pairs e))) := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
  rcases hh with ⟨_,hH,_,hrods,hboundary,hmodel⟩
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
    rw [GeneralOrdinaryPhysical.Certificate.circle_chord_framed,← phase_identity]
    simp only [OrdinaryEnergy.Model.phase,(hmodel e).1,(hmodel e).2.1,(hmodel e).2.2]
    ring
  rw [heq] at hu
  exact hu

end Certificate

end DiskCovering.N27.Lower.Residual.GeneralOrdinaryNetwork
