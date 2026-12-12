module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialEnergy

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
open DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices (angular_all charts face_eq index price_all role_eq)
open Geometry.Basic (vsmul)
open Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

/-- Every 3/6 or 4/5 physical two-fan price uses the same unprojected nine
anchors, eleven site centers and eleven face witnesses throughout. -/
theorem canonical_excluded (n : Fin 2) (role : Fin 10) (z : Fin 31 → Point) (φ : ℝ)
    (g a t : Fin 9 → ℝ) (hcap : ∀ i, g i ≤ (gapCap role i:ℝ)) (hs : ∑ i,g i=2*Real.pi)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (usableCap role i:ℝ)) (hb : (required role:ℝ) ≤ ∑ i,a i)
    (ht : ∀ i, load (a (group role i)) ≤ t i)
    (hex : role ≠ 0 → (extraRate:ℝ)*(g (repeated role))^2 ≤
      t (repeated role)-load (a (group role (repeated role)))+
      (t (next (repeated role))-load (a (group role (next (repeated role))))))
    (hz : ∀ i, z (anchorNode i) = vsmul ((L:ℝ)+t i) (circle (φ+anglePrefix g i)))
    (hl : ∀ e, sqDist (z (rod (zeroFace 0 (n.val+3)) e).1)
      (z (rod (zeroFace 0 (n.val+3)) e).2) ≤ 1) : False := by
  let i := index n role
  have eqr : (charts i).role = role := role_eq n role
  have eqf : (charts i).graph.faces = zeroFace 0 (n.val+3) :=
    funext (fun f => funext (face_eq n role f))
  exact chart_excluded (charts i) (angular_all i) (price_all i) z φ g a t
    (by simpa only [eqr] using hcap) hs (by simpa only [eqr] using ha)
    (by simpa only [eqr] using hb) (by simpa only [eqr] using ht)
    (by simpa only [eqr] using hex) hz (by simpa only [eqf] using hl)

end DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial
