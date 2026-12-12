module

public import DiskCovering.N22.Lower.Certificates.EnergyInterface

@[expose] public section

/-! An exact binding from face incidences and physical circle endpoints
to every rod of an energy certificate.  A retained face has one shared
witness vertex for all three distance inequalities. -/

namespace DiskCovering.N22.Lower.Certificates.FaceRodTransport

structure Certificate (vertices rods centers faces pins boundaryRods : ℕ) where
  center : Fin centers → Fin vertices
  witness : Fin faces → Fin vertices
  pin : Fin pins → Fin vertices
  face : Fin faces → Fin 3 → Fin centers
  boundary : Fin boundaryRods → Fin pins × Fin centers
  kind : Fin rods → (Fin faces × Fin 3) ⊕ Fin boundaryRods

def endpoints {v r c f p b : ℕ} (s : Certificate v r c f p b) (e : Fin r) :
    Fin v × Fin v :=
  match s.kind e with
  | Sum.inl face => (s.witness face.1, s.center (s.face face.1 face.2))
  | Sum.inr boundary => (s.pin (s.boundary boundary).1, s.center (s.boundary boundary).2)

def check {v r c f p b : ℕ} (rods : Fin r → DiskCovering.N22.Lower.Exact.RationalSchurCertificate.Rod v)
    (s : Certificate v r c f p b) : Bool :=
  decide (∀ e, (rods e).source=(endpoints s e).1 ∧ (rods e).target=(endpoints s e).2)

theorem rods_from_faces {v r c f p b : ℕ}
    (rods : Fin r → DiskCovering.N22.Lower.Exact.RationalSchurCertificate.Rod v)
    (s : Certificate v r c f p b) (hcheck : check rods s = true)
    (z : Fin v → Point) (cap : ℝ)
    (hface : ∀ f j, sqDist (z (s.witness f)) (z (s.center (s.face f j))) ≤ cap^2)
    (hboundary : ∀ e, sqDist (z (s.pin (s.boundary e).1))
      (z (s.center (s.boundary e).2)) ≤ cap^2) :
    ∀ e, sqDist (z (rods e).source) (z (rods e).target) ≤ cap^2 := by
  unfold check at hcheck
  have hc : ∀ e, (rods e).source=(endpoints s e).1 ∧
      (rods e).target=(endpoints s e).2 := of_decide_eq_true hcheck
  intro e
  rw [(hc e).1, (hc e).2]
  cases hk : s.kind e with
  | inl face => simpa [endpoints, hk] using hface face.1 face.2
  | inr boundary => simpa [endpoints, hk] using hboundary boundary

end DiskCovering.N22.Lower.Certificates.FaceRodTransport
