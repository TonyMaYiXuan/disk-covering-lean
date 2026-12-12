module

public import DiskCovering.N21.Lower.Residual.WholeArcTerm
public import DiskCovering.N21.Lower.Residual.QuadraticWitness

@[expose] public section

namespace DiskCovering.N21.Lower.Residual.WholeArcEnergy
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Analytic.QuadraticSimplex

def checkTaylor {a e : ℕ} (C : ℚ) (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 14 a e) : Bool :=
  decide ((∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.WholeArcTerm.check C (d.terms k) = true) ∧
    (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
    (∀ k i, (d.terms k).phase i =
      d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i))

theorem lower_bound {a e : ℕ} (C : ℚ) (d : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 14 a e)
    (hd : checkTaylor C d = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hcap : ∀ i, x i ≤ (C : ℝ)) (hs : ∑ i, x i = 1) :
    average x (fun i j => (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix d i j : ℝ)) ≤
      weightedEnergy d.pairs (fun k => (d.weights k : ℝ)) (DiskCovering.N21.Lower.Residual.AngleEnergy.point d x) := by
  have h : (∀ k, 0 ≤ d.weights k ∧ DiskCovering.N21.Lower.Residual.WholeArcTerm.check C (d.terms k) = true) ∧
      (∀ k, (d.terms k).reference = d.base (d.pairs k).2 - d.base (d.pairs k).1) ∧
      (∀ k i, (d.terms k).phase i =
        d.displacement (d.pairs k).2 i - d.displacement (d.pairs k).1 i) := by
    simpa only [checkTaylor, decide_eq_true_eq] using hd
  rcases h with ⟨hw,href,hphase⟩
  have hterm (k : Fin e) :
      average x (fun i j => ((d.terms k).lower i j : ℝ)) ≤
        sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point d x (d.pairs k).1)
          (DiskCovering.N21.Lower.Residual.AngleEnergy.point d x (d.pairs k).2) := by
    have ht := DiskCovering.N21.Lower.Residual.WholeArcTerm.sound C (d.terms k) (hw k).2 x hx hcap hs
    have hangle : DiskCovering.N21.Lower.Residual.AngleEnergy.angle d x (d.pairs k).2 -
        DiskCovering.N21.Lower.Residual.AngleEnergy.angle d x (d.pairs k).1 =
        2 * Real.pi * (((d.terms k).reference : ℝ) +
          ∑ i, x i * ((d.terms k).phase i : ℝ)) := by
      simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.angle,href k,hphase k,Rat.cast_sub,mul_sub,
        Finset.sum_sub_distrib]
      ring
    simpa only [DiskCovering.N21.Lower.Residual.AngleEnergy.point,DiskCovering.N21.Lower.Residual.AngleEnergy.circle_distance,hangle] using ht
  have hmatrix : average x (fun i j => (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix d i j : ℝ)) =
      ∑ k, (d.weights k : ℝ) *
        average x (fun i j => ((d.terms k).lower i j : ℝ)) := by
    simp only [DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix,Rat.cast_sum,Rat.cast_mul]
    rw [DiskCovering.N21.Lower.Residual.AngleEnergy.average_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact average_smul x _ _
  rw [hmatrix]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hterm k)
    (by exact_mod_cast (hw k).1))

def certificateCheck {n r p f s : ℕ} (C : ℚ) (c : Certificate n 14 r p)
    (w : DiskCovering.N21.Lower.Residual.QuadraticWitness.Data 14 f s) : Bool :=
  DiskCovering.N21.Lower.Residual.Network.check (networkCertificate c) && checkTaylor C c.angles &&
    DiskCovering.N21.Lower.Residual.QuadraticWitness.check w (DiskCovering.N21.Lower.Residual.AngleEnergy.lowerMatrix c.angles)
      c.angles.target c.angles.margin

theorem certificate_sound {n r p f s : ℕ} (C : ℚ)
    (c : Certificate n 14 r p) (w : DiskCovering.N21.Lower.Residual.QuadraticWitness.Data 14 f s)
    (h : certificateCheck C c w = true) (x : Fin 14 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hcap : ∀ i, x i ≤ (C : ℝ)) (hs : ∑ i, x i = 1)
    (hl : ∀ k, 0 ≤ ∑ i, x i * (w.left k i : ℝ))
    (hr : ∀ k, 0 ≤ ∑ i, x i * (w.right k i : ℝ))
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ k,
      sqDist (z (c.anchor (c.angles.pairs k).1)) (z (c.anchor (c.angles.pairs k).2)) =
      sqDist (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).1)
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x (c.angles.pairs k).2))
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t) :
    (c.angles.target : ℝ) < t := by
  obtain ⟨hab,hquadratic⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hnetwork,htaylor⟩ := Bool.and_eq_true_iff.mp hab
  have hupper := DiskCovering.N21.Lower.Residual.Network.sound (networkCertificate c) hnetwork z t hrods
  have hlower := (DiskCovering.N21.Lower.Residual.QuadraticWitness.sound w _ _ _ hquadratic x hx hs hl hr).trans_le
    (lower_bound C c.angles htaylor x hx hcap hs)
  have heq : Energy.Graph.networkEnergy (DiskCovering.N21.Lower.Residual.Network.castMat (networkCertificate c).lower) z =
      weightedEnergy c.angles.pairs (fun k => (c.angles.weights k : ℝ))
        (DiskCovering.N21.Lower.Residual.AngleEnergy.point c.angles x) := by
    change Energy.Graph.networkEnergy
      (DiskCovering.N21.Lower.Residual.Network.castMat (DiskCovering.N21.Lower.Residual.Network.edgeMatrix (anchorPairs c) c.angles.weights)) z = _
    rw [DiskCovering.N21.Lower.Residual.Network.edgeMatrix_cast, Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [show (anchorPairs c k).1 = c.anchor (c.angles.pairs k).1 from rfl,
      show (anchorPairs c k).2 = c.anchor (c.angles.pairs k).2 from rfl, hanchor k]
  rw [heq] at hupper
  exact hlower.trans_le hupper

end DiskCovering.N21.Lower.Residual.WholeArcEnergy
