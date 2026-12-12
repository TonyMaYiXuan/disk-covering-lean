module

public import DiskCovering.N26.Lower.Candidate.RootNetwork

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Root (centersAt anchorsAt anchors)
open Geometry.Basic (cross dot sqNorm vsmul vsub)
open Energy.Graph (force_work_identity weightedForce)
open scoped BigOperators
noncomputable section

def centerVariation (x : Root.Variables) (faceWeights : Fin 36 → ℝ) (u : Center → Point) : ℝ :=
  (∑ j : Fin 16, faceWeights (Fin.castAdd 20 j) * ∑ k : Fin 2, pairShares x j k *
    dot (vsub (centersAt x (ownersOfPair j k)) (anchorsAt x (anchorOfPair j)))
      (u (ownersOfPair j k))) +
  ∑ j : Interior, faceWeights (Fin.natAdd 16 j) * ∑ k : Fin 3, tripleShares x j k *
    dot (vsub (tripleCenters x j k) (innerAt x j)) (u (ownersOfTriple j k))

private theorem triple_work (a b c q v : Point)
    (hd : cross (vsub b a) (vsub c a) ≠ 0) :
    let b1 := cross (vsub q a) (vsub c a) / cross (vsub b a) (vsub c a)
    let b2 := cross (vsub b a) (vsub q a) / cross (vsub b a) (vsub c a)
    (1-b1-b2) * dot (vsub a q) v + b1 * dot (vsub b q) v +
      b2 * dot (vsub c q) v = 0 := by
  have he := barycentric_expansion (vsub b a) (vsub c a) (vsub q a) hd
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp only [Prod.fst, Prod.snd, vsub, dot] at hx hy ⊢
  linear_combination v.1*hx + v.2*hy

private theorem pair_work (q a b v : Point) (hu : sqNorm q = 1)
    (hd : cross q a - cross q b ≠ 0) (hv : dot q v = 0) :
    let s := -(cross q b)/(cross q a-cross q b)
    s*dot (vsub a q) v + (1-s)*dot (vsub b q) v = 0 := by
  let s := -(cross q b)/(cross q a-cross q b)
  let f : Point := (s*(a.1-q.1)+(1-s)*(b.1-q.1),s*(a.2-q.2)+(1-s)*(b.2-q.2))
  have hn : cross q f = 0 := boundary_share_normal q a b hd
  have hh := normal_work_zero q f v hu hn hv
  change s*dot (vsub a q) v + (1-s)*dot (vsub b q) v = 0
  calc
    _ = dot f v := by dsimp [dot, vsub, f]; ring
    _ = 0 := hh

def PairTransverse (x : Root.Variables) (j : Fin 16) : Prop :=
  cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 0)) -
  cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 1)) ≠ 0

def TripleNondegenerate (x : Root.Variables) (j : Interior) : Prop :=
  cross (vsub (tripleCenters x j 1) (tripleCenters x j 0))
    (vsub (tripleCenters x j 2) (tripleCenters x j 0)) ≠ 0

theorem pair_witness_work (x : Root.Variables) (j : Fin 16) (v : Point)
    (hu : sqNorm (anchorsAt x (anchorOfPair j)) = 1) (hd : PairTransverse x j)
    (hv : dot (anchorsAt x (anchorOfPair j)) v = 0) :
    ∑ k, pairShares x j k * dot
      (vsub (centersAt x (ownersOfPair j k)) (anchorsAt x (anchorOfPair j))) v = 0 := by
  simpa [pairShares, Fin.sum_univ_succ] using
    pair_work (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 0))
      (centersAt x (ownersOfPair j 1)) v hu hd hv

theorem triple_witness_work (x : Root.Variables) (j : Interior) (v : Point)
    (hd : TripleNondegenerate x j) :
    ∑ k, tripleShares x j k * dot (vsub (tripleCenters x j k) (innerAt x j)) v = 0 := by
  simpa [tripleShares, Fin.sum_univ_succ, add_assoc] using
    triple_work (tripleCenters x j 0) (tripleCenters x j 1)
      (tripleCenters x j 2) (innerAt x j) v hd

private theorem split_work {I : Type*} [Fintype I] (b : I → ℝ) (c u : I → Point)
    (q v : Point) (hc : ∑ k, b k * dot (vsub (c k) q) v = 0) :
    ∑ k, b k * dot (vsub (c k) q) (vsub (u k) v) =
    ∑ k, b k * dot (vsub (c k) q) (u k) := by
  have h (k : I) : b k * dot (vsub (c k) q) (vsub (u k) v) =
      b k * dot (vsub (c k) q) (u k) - b k * dot (vsub (c k) q) v := by
    dsimp [dot, vsub]
    ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, hc, sub_zero]

/-- The virtual work of all 62 physical nodes with arbitrary free-node
    velocities reduces to the 26 center velocities. Boundary velocities may
    be any tangents, and the 20 interior witness velocities are arbitrary. -/
theorem virtual_work (x : Root.Variables) (faceWeights : Fin 36 → ℝ) (V : Node → Point)
    (hu : ∀ j, sqNorm (anchorsAt x j) = 1)
    (hp : ∀ j, PairTransverse x j) (ht : ∀ j, TripleNondegenerate x j)
    (hv : ∀ j, dot (anchorsAt x j) (V (anchorNode j)) = 0) :
    (∑ v, dot (nodeForce (rodWeight x faceWeights) (rootNodes x) v) (V v)) =
      centerVariation x faceWeights (fun i => V (centerNode i)) := by
  let p (j : Fin 16) (k : Fin 2) := faceWeights (Fin.castAdd 20 j) * (pairShares x j k *
    dot (vsub (centersAt x (ownersOfPair j k)) (anchorsAt x (anchorOfPair j)))
      (vsub (V (centerNode (ownersOfPair j k))) (V (anchorNode (anchorOfPair j)))))
  let t (j : Interior) (k : Fin 3) := faceWeights (Fin.natAdd 16 j) * (tripleShares x j k *
    dot (vsub (tripleCenters x j k) (innerAt x j))
      (vsub (V (centerNode (ownersOfTriple j k))) (V (innerNode j))))
  have hpair (j : Fin 16) := split_work (pairShares x j) (fun k => centersAt x (ownersOfPair j k))
    (fun k => V (centerNode (ownersOfPair j k))) (anchorsAt x (anchorOfPair j))
    (V (anchorNode (anchorOfPair j))) (pair_witness_work x j _ (hu _) (hp j) (hv _))
  have htri (j : Interior) := split_work (tripleShares x j) (tripleCenters x j)
    (fun k => V (centerNode (ownersOfTriple j k))) (innerAt x j)
    (V (innerNode j)) (triple_witness_work x j _ (ht j))
  calc
    _ = ∑ e, dot (weightedForce edge (rodWeight x faceWeights) (rootNodes x) e)
        (vsub (V (edge e).1) (V (edge e).2)) :=
      force_work_identity _ _ _ _
    _ = ∑ e, Sum.elim (fun i => p i.1 i.2) (fun i => t i.1 i.2) (slot e) := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e.val < 32 <;>
        simp [weightedForce, rootNodes, edge, rodWeight, slot, h, p, t, tripleCenters,
          dot, vsmul, vsub] <;> ring
    _ = (∑ j, ∑ k, p j k) + ∑ j, ∑ k, t j k := sum_slots p t
    _ = _ := by
      simp only [p, t, ← Finset.mul_sum, hpair, htri, centerVariation]

private def oneVelocity (o : Node) (p : Point) (v : Node) : Point :=
  if v = o then p else (0,0)

private theorem single_work (F : Node → Point) (o : Node) (p : Point) :
    (∑ v, dot (F v) (oneVelocity o p v)) = dot (F o) p := by
  rw [Finset.sum_eq_single o]
  · simp [oneVelocity]
  · intro v _ hv
    simp [oneVelocity, hv, dot]
  · simp

theorem first_center_x_ne (x : Root.Variables) (hx : x ∈ Root.box) :
    (rootNodes x (centerNode 0)).1 ≠ 0 := by
  have hh : |x 2 - Root.midpoint 2| ≤ Root.halfWidth := hx 2
  have hsmall : Root.midpoint 2 + Root.halfWidth < 1 := by
    norm_num [Root.midpoint, Root.halfWidth]
  have positive : 0 < 1-x 2 := by linarith [(abs_le.mp hh).2]
  change (positions (anchorsAt x) (centersAt x) (innerAt x) (centerNode 0)).1 ≠ 0
  rw [positions_center]
  change Real.sqrt (1-x 2) ≠ 0
  exact (Real.sqrt_pos.2 positive).ne'

/-- The 51 rotation-fixed center variations of the KKT equations imply
    exact free-node balance and radial force at every boundary anchor. -/
theorem equilibrium_of_center_variations (x : Root.Variables) (faceWeights : Fin 36 → ℝ)
    (hbox : x ∈ Root.box) (hu : ∀ j, sqNorm (anchorsAt x j) = 1)
    (hp : ∀ j, PairTransverse x j) (ht : ∀ j, TripleNondegenerate x j)
    (hK : ∀ u : Center → Point, (u 0).2 = 0 → centerVariation x faceWeights u = 0) :
    (∀ v ∉ anchors, nodeForce (rodWeight x faceWeights) (rootNodes x) v = (0,0)) ∧
    (∀ j, cross (rootNodes x (anchorNode j))
      (nodeForce (rodWeight x faceWeights) (rootNodes x) (anchorNode j)) = 0) := by
  let F := nodeForce (rodWeight x faceWeights) (rootNodes x)
  have hin (j : Anchor) : anchorNode j ∈ anchors :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  have hc0 : centerNode 0 ∉ anchors := by decide
  have test (o : Node) (p : Point)
      (ha : ∀ j, anchorNode j = o → dot (anchorsAt x j) p = 0)
      (hc : centerNode 0 = o → p.2 = 0) : dot (F o) p = 0 := by
    let V := oneVelocity o p
    have hvel (j : Anchor) : dot (anchorsAt x j) (V (anchorNode j)) = 0 := by
      by_cases h : anchorNode j = o
      · simpa [V, oneVelocity, h] using ha j h
      · simp [V, oneVelocity, h, dot]
    have hg : (V (centerNode 0)).2 = 0 := by
      by_cases h : centerNode 0 = o
      · simpa [V, oneVelocity, h] using hc h
      · simp [V, oneVelocity, h]
    exact (single_work F o p).symm.trans
      ((virtual_work x faceWeights V hu hp ht hvel).trans (hK _ hg))
  have radial (j : Anchor) : cross (rootNodes x (anchorNode j)) (F (anchorNode j)) = 0 := by
    let q := anchorsAt x j
    have h := test (anchorNode j) (Energy.Graph.Stationarity.tangent q) (by
      intro k he
      have hk : k = j := Fin.ext (congrArg (fun v : Node => v.val) he)
      subst k
      dsimp [q, Energy.Graph.Stationarity.tangent, dot]
      ring) (by
      intro he
      exact (hc0 (he.symm ▸ hin j)).elim)
    change cross (positions _ _ _ (anchorNode j)) _ = _
    rw [positions_anchor]
    dsimp [Energy.Graph.Stationarity.tangent, dot, q] at h
    dsimp [cross]
    linarith
  have other (v : Node) (hv : v ∉ anchors) (ho : v ≠ centerNode 0) : F v = (0,0) := by
    have freeTest (p : Point) : dot (F v) p = 0 := test v p
      (fun j hj => (hv (hj ▸ hin j)).elim) (fun hc => (ho hc.symm).elim)
    exact Prod.ext (by simpa [dot] using freeTest (1,0))
      (by simpa [dot] using freeTest (0,1))
  have first := test (centerNode 0) (1,0) (fun j hj => (hc0 (hj ▸ hin j)).elim)
    (by intros; rfl)
  have hx : (F (centerNode 0)).1 = 0 := by simpa [dot] using first
  have omitted := recover_omitted (rodWeight x faceWeights) (rootNodes x) (first_center_x_ne x hbox) hx (by
    intro v hv
    by_cases ha : v ∈ anchors
    · obtain ⟨j,rfl⟩ := (anchor_iff v).mp ha
      exact radial j
    · change cross _ (F v) = 0
      rw [other v ha hv]
      simp [cross])
  refine ⟨?_,radial⟩
  intro v hv
  by_cases h : v = centerNode 0
  · subst v
    exact omitted
  · exact other v hv h

end
end DiskCovering.N26.Lower.Candidate
