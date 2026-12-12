module

public import DiskCovering.N21.Lower.Residual.Network
public import DiskCovering.N21.Lower.Residual.AngleEnergy

@[expose] public section

namespace DiskCovering.N21.Lower.Residual
open Energy.Graph (weightedEnergy)

open scoped BigOperators

/-- A pure finite certificate.  The two networks share the literal anchor
embedding.  A geometric realization is supplied only to the soundness
theorem, never stored as a certificate field. -/
structure Certificate (n a r p : ℕ) where
  rods : Fin r → Fin n × Fin n
  weights : Fin r → ℚ
  order : List (Fin n)
  anchor : Fin a → Fin n
  angles : AngleEnergy.Data a a p

def anchorPairs {n a r p : ℕ} (c : Certificate n a r p) :
    Fin p → Fin n × Fin n := fun k =>
  (c.anchor (c.angles.pairs k).1, c.anchor (c.angles.pairs k).2)

def networkCertificate {n a r p : ℕ} (c : Certificate n a r p) :
    Network.Certificate n r where
  edges := c.rods
  weight := c.weights
  order := c.order
  lower := Network.edgeMatrix (anchorPairs c) c.angles.weights

def check {n a r p : ℕ} (c : Certificate n a r p) : Bool :=
  Network.check (networkCertificate c) && AngleEnergy.check c.angles

/-- Complete continuous exclusion for the network actually supplied by the
geometry.  All finite gates are consumed, and every rod and anchor keeps
its original vertex identity. -/
theorem sound {n a r p : ℕ} (c : Certificate n a r p) (hc : check c = true)
    (x : Fin a → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ i, z (c.anchor i) = AngleEnergy.point c.angles x i)
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t) :
    (c.angles.target : ℝ) < t := by
  obtain ⟨hnetwork, hangle⟩ := Bool.and_eq_true_iff.mp hc
  have hupper := Network.sound (networkCertificate c) hnetwork z t hrods
  have hlower := AngleEnergy.sound c.angles hangle x hx hs
  have hidentity :
      Energy.Graph.networkEnergy (Network.castMat (networkCertificate c).lower) z =
        weightedEnergy c.angles.pairs (fun k => (c.angles.weights k : ℝ))
          (AngleEnergy.point c.angles x) := by
    change Energy.Graph.networkEnergy
      (Network.castMat (Network.edgeMatrix (anchorPairs c) c.angles.weights)) z = _
    rw [Network.edgeMatrix_cast, Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    simp only [anchorPairs, hanchor]
  rw [hidentity] at hupper
  exact hlower.trans_le hupper

theorem excludes {n a r p : ℕ} (c : Certificate n a r p)
    (hc : check c = true) (x : Fin a → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ i, z (c.anchor i) = AngleEnergy.point c.angles x i)
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t)
    (hsmall : t ≤ (c.angles.target : ℝ)) : False :=
  (not_lt_of_ge hsmall) (sound c hc x hx hs z t hanchor hrods)

/-- The energy calculation only needs the actual anchor distances.  This
version permits an arbitrary common rotation or reflection without choosing
new physical circle points independently for different rods. -/
theorem sound_distances {n a r p : ℕ} (c : Certificate n a r p)
    (hc : check c = true) (x : Fin a → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (z : Fin n → Point) (t : ℝ)
    (hanchor : ∀ k,
      sqDist (z (c.anchor (c.angles.pairs k).1))
        (z (c.anchor (c.angles.pairs k).2)) =
      sqDist (AngleEnergy.point c.angles x (c.angles.pairs k).1)
        (AngleEnergy.point c.angles x (c.angles.pairs k).2))
    (hrods : ∀ k, sqDist (z (c.rods k).1) (z (c.rods k).2) ≤ t) :
    (c.angles.target : ℝ) < t := by
  obtain ⟨hnetwork, hangle⟩ := Bool.and_eq_true_iff.mp hc
  have hupper := Network.sound (networkCertificate c) hnetwork z t hrods
  have hlower := AngleEnergy.sound c.angles hangle x hx hs
  have hidentity :
      Energy.Graph.networkEnergy (Network.castMat (networkCertificate c).lower) z =
        weightedEnergy c.angles.pairs (fun k => (c.angles.weights k : ℝ))
          (AngleEnergy.point c.angles x) := by
    change Energy.Graph.networkEnergy
      (Network.castMat (Network.edgeMatrix (anchorPairs c) c.angles.weights)) z = _
    rw [Network.edgeMatrix_cast, Energy.Graph.networkEnergy_edgeNetwork]
    unfold weightedEnergy
    apply Finset.sum_congr rfl
    intro k _
    rw [show (anchorPairs c k).1 = c.anchor (c.angles.pairs k).1 from rfl,
      show (anchorPairs c k).2 = c.anchor (c.angles.pairs k).2 from rfl, hanchor k]
  rw [hidentity] at hupper
  exact hlower.trans_le hupper

end DiskCovering.N21.Lower.Residual
