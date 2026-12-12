module

public import DiskCovering.N26.Lower.Candidate.Incidence
public import DiskCovering.Energy.Graph.Stationarity
public import DiskCovering.Energy.Harmonic.HarmonicFourierDifferential

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open Geometry.Basic (cross dot sqNorm vsmul vsub)
open Energy.Graph (divergence force_work_identity weightedForce)
open scoped BigOperators

def nodeForce (w : Rod → ℝ) (z : Node → Point) (v : Node) : Point :=
  divergence (fun e => (edge e).1) (fun e => (edge e).2) (weightedForce edge w z) v

/-- Sum the equal differentiated squared contact lengths with their shares.
    Here the common witness velocity cancels for both kinds of contact. -/
theorem contact_variation {I : Type*} [Fintype I]
    (β : I → ℝ) (c u : I → Point) (q v : Point) (df : ℝ)
    (hs : ∑ k, β k = 1)
    (ht : ∑ k, β k * dot (vsub (c k) q) v = 0)
    (he : ∀ k, df = 2 * dot (vsub (c k) q) (vsub (u k) v)) :
    df = 2 * ∑ k, β k * dot (vsub (c k) q) (u k) := by
  calc
    df = ∑ k, β k * df := by rw [← Finset.sum_mul, hs, one_mul]
    _ = 2 * (∑ k, β k * dot (vsub (c k) q) (u k)) -
        2 * ∑ k, β k * dot (vsub (c k) q) v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [he k]
      dsimp [dot, vsub]
      ring
    _ = _ := by rw [ht]; ring

theorem barycentric_expansion (a b p : Point) (hn : cross a b ≠ 0) :
    (cross p b / cross a b * a.1 + cross a p / cross a b * b.1,
     cross p b / cross a b * a.2 + cross a p / cross a b * b.2) = p := by
  apply Prod.ext <;> dsimp <;> field_simp [hn] <;> dsimp [cross] <;> ring

theorem witness_work_of_barycenter {I : Type*} [Fintype I]
    (β : I → ℝ) (c : I → Point) (q v : Point)
    (hs : ∑ k, β k = 1)
    (hx : ∑ k, β k * (c k).1 = q.1) (hy : ∑ k, β k * (c k).2 = q.2) :
    ∑ k, β k * dot (vsub (c k) q) v = 0 := by
  have expand (k : I) : β k * dot (vsub (c k) q) v =
      (β k * (c k).1) * v.1 + (β k * (c k).2) * v.2 - β k * dot q v := by
    dsimp [dot, vsub]
    ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, hx, hy, hs]
  dsimp [dot]
  ring

theorem normal_work_zero (q f v : Point) (hu : sqNorm q = 1)
    (hr : cross q f = 0) (hv : dot q v = 0) : dot f v = 0 := by
  have id : sqNorm q * dot f v = dot q f * dot q v + cross q f * cross q v := by
    dsimp [sqNorm, dot, cross]
    ring
  rw [hu, hr, hv] at id
  simpa using id

/-- The two actual tangent shares computed from an intersection of the
    perpendicular bisector with the unit circle make the witness force radial. -/
theorem boundary_share_normal (q a b : Point)
    (hd : cross q a - cross q b ≠ 0) :
    let s := -(cross q b) / (cross q a - cross q b)
    cross q (s * (a.1-q.1) + (1-s) * (b.1-q.1),
             s * (a.2-q.2) + (1-s) * (b.2-q.2)) = 0 := by
  dsimp
  dsimp [cross] at hd ⊢
  field_simp [hd]
  ring

theorem total_torque_zero (w : Rod → ℝ) (z : Node → Point) :
    ∑ v, cross (z v) (nodeForce w z v) = 0 := by
  calc
    _ = ∑ v, dot (nodeForce w z v) (Energy.Graph.Stationarity.tangent (z v)) := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp [cross, dot, Energy.Graph.Stationarity.tangent]
      ring
    _ = ∑ e, dot (weightedForce edge w z e)
        (vsub (Energy.Graph.Stationarity.tangent (z (edge e).1)) (Energy.Graph.Stationarity.tangent (z (edge e).2))) :=
      force_work_identity (fun e => (edge e).1) (fun e => (edge e).2)
        (weightedForce edge w z) (fun v => Energy.Graph.Stationarity.tangent (z v))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      dsimp [weightedForce, dot, vsmul, vsub, Energy.Graph.Stationarity.tangent]
      ring

/-- With zero torque already known at every other node, the KKT gauge needs
    only the x component of the force at the first center. -/
theorem recover_omitted (w : Rod → ℝ) (z : Node → Point)
    (hx : (z (centerNode 0)).1 ≠ 0) (hf : (nodeForce w z (centerNode 0)).1 = 0)
    (hother : ∀ v, v ≠ centerNode 0 → cross (z v) (nodeForce w z v) = 0) :
    nodeForce w z (centerNode 0) = (0,0) := by
  have h := total_torque_zero w z
  rw [Finset.sum_eq_single (centerNode 0) (fun v _ hn => hother v hn)
    (by simp)] at h
  dsimp [cross] at h
  rw [hf, mul_zero, sub_zero] at h
  exact Prod.ext hf ((mul_eq_zero.mp h).resolve_left hx)

end DiskCovering.N26.Lower.Candidate
