module

public import DiskCovering.N13.Root.LocalGeometry

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix
open Geometry.Basic (sqNorm sqNorm_nonneg)

open scoped BigOperators

noncomputable def rodWeight (e : Rod) : ℝ := exactRoot (multiplierIndex (rodIndex e))

noncomputable def circleWeight (i : Anchor) : ℝ := exactRoot (multiplierIndex (circleIndex i))

private theorem sum_split (f : Constraint → ℝ) :
    (∑ e, f e) = (∑ e : Rod, f (rodIndex e)) + ∑ i : Anchor, f (circleIndex i) :=
  Fin.sum_univ_add (a := 47) (b := 9) f

private theorem diagonal_rod (e : Rod) : diagonal (rodIndex e) = (rodWeight e)^2 := by
  simp [diagonal, rodIndex, rodWeight, e.isLt]

private theorem diagonal_circle (i : Anchor) : diagonal (circleIndex i) = (49/2500 : ℝ)^2 := by
  simp [diagonal, circleIndex, Fin.natAdd]

theorem displacement_zero (d : Coordinate → ℝ)
    (hrod : ∀ e, sqDist (nodeAt (exactRoot+extension d) (rod e).1)
      (nodeAt (exactRoot+extension d) (rod e).2) ≤ radius^2)
    (hcircle : ∀ i, sqNorm (nodeAt (exactRoot+extension d) (anchor i)) = 1)
    (hball : (∑ i, Energy.Graph.AnchorIsolation.anchorVariation anchor sourceNode
      (nodeAt (exactRoot+extension d)) i) ≤ 1/64) : d = 0 := by
  by_contra hd
  let v (e : Rod) := curvature (rodIndex e) d
  let s (e : Rod) := -rowEval (row (eqIndex (rodIndex e))) (exactRoot + extension d)
  let u (i : Anchor) := curvature (circleIndex i) d
  have hrad : (exactRoot+extension d) 62 = radius^2 := by
    rw [radius_sq]
    change exactRoot 62 + 0 = _
    simp
  have hv (e : Rod) : 0 ≤ v e := by
    dsimp only [v]
    rw [curvature_rod]
    dsimp [Energy.Graph.AnchorIsolation.rodVariation, sqDist]
    positivity
  have hs (e : Rod) : 0 ≤ s e := by
    dsimp only [s]
    rw [eval_rod, hrad]
    linarith [hrod e]
  have hu (i : Anchor) : 0 ≤ u i := by
    dsimp only [u]
    rw [curvature_anchor]
    exact sqNorm_nonneg _
  have hrodAct (e : Rod) : action (rodIndex e) d = -(v e+s e) := by
    dsimp only [v,s]
    rw [evaluation_displaced]
    ring
  have hunitAct (i : Anchor) : action (circleIndex i) d = -u i := by
    have hi := evaluation_displaced (circleIndex i) d
    rw [eval_anchor, hcircle, sub_self] at hi
    dsimp only [u]
    linarith
  have hstat := virtual_work d
  rw [sum_split] at hstat
  change (∑ e, rodWeight e * action (rodIndex e) d) +
      (∑ i, circleWeight i * action (circleIndex i) d) = 0 at hstat
  simp only [hrodAct,hunitAct,mul_neg,Finset.sum_neg_distrib] at hstat
  have hstat' : (∑ e, rodWeight e*(v e+s e)) = ∑ i, -circleWeight i*u i := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    linarith only [hstat]
  have hvp := positive d hd
  rw [energy, sum_split (fun e => exactRoot (multiplierIndex e) * curvature e d),
    sum_split (fun e => diagonal e*(action e d)^2)] at hvp
  simp only [diagonal_rod, diagonal_circle, hrodAct, hunitAct, neg_sq,
    ← mul_pow] at hvp
  change 0 < (∑ e, rodWeight e * v e) + (∑ i, circleWeight i * u i) +
    148 * ((∑ e, (rodWeight e * (v e + s e)) ^ 2) +
      ∑ i, ((49/2500 : ℝ) * u i) ^ 2) - (19/10000 : ℝ) * ∑ i, u i at hvp
  have hsum : (∑ i, ((49/2500 : ℝ) * u i) ^ 2) =
      (49/2500 : ℝ) ^ 2 * ∑ i, u i ^ 2 := by
    simp only [mul_pow, Finset.mul_sum]
  rw [hsum] at hvp
  have hmu (i : Anchor) : -(49/2500 : ℝ) ≤ circleWeight i := by
    have he : multiplierIndex (circleIndex i) = ⟨110+i.val, by omega⟩ := by
      apply Fin.ext
      simp [multiplierIndex, circleIndex, ← Nat.add_assoc]
    simpa only [circleWeight, he] using multiplier_lower i
  apply Energy.Graph.AnchorIsolation.exclusion rodWeight v s circleWeight u
    148 (49/2500) (19/10000) (1/64) (fun e => (weight_pos e).le)
    hv hs hu hmu (by norm_num) (by norm_num) hstat'
  · simpa only [u, curvature_anchor] using hball
  · norm_num
  · exact hvp

noncomputable def displacement (q : Fin 32 → Point) (j : Coordinate) : ℝ :=
  let v : Fin 32 := ⟨j.val/2+1, by omega⟩
  (if j.val%2 = 0 then (q v).1 else (q v).2) - exactRoot (geomIndex j)

private theorem reconstruct (q : Fin 32 → Point) (hzero : q 0 = (1,0)) :
    nodeAt (exactRoot + extension (displacement q)) = q := by
  funext v
  fin_cases v
  · change (1,0) = q 0
    exact hzero.symm
  · apply Prod.ext
    · change exactRoot 0 + ((q 1).1-exactRoot 0) = (q 1).1
      ring
    · change exactRoot 1 + ((q 1).2-exactRoot 1) = (q 1).2
      ring
  · apply Prod.ext
    · change exactRoot 2 + ((q 2).1-exactRoot 2) = (q 2).1
      ring
    · change exactRoot 3 + ((q 2).2-exactRoot 3) = (q 2).2
      ring
  · apply Prod.ext
    · change exactRoot 4 + ((q 3).1-exactRoot 4) = (q 3).1
      ring
    · change exactRoot 5 + ((q 3).2-exactRoot 5) = (q 3).2
      ring
  · apply Prod.ext
    · change exactRoot 6 + ((q 4).1-exactRoot 6) = (q 4).1
      ring
    · change exactRoot 7 + ((q 4).2-exactRoot 7) = (q 4).2
      ring
  · apply Prod.ext
    · change exactRoot 8 + ((q 5).1-exactRoot 8) = (q 5).1
      ring
    · change exactRoot 9 + ((q 5).2-exactRoot 9) = (q 5).2
      ring
  · apply Prod.ext
    · change exactRoot 10 + ((q 6).1-exactRoot 10) = (q 6).1
      ring
    · change exactRoot 11 + ((q 6).2-exactRoot 11) = (q 6).2
      ring
  · apply Prod.ext
    · change exactRoot 12 + ((q 7).1-exactRoot 12) = (q 7).1
      ring
    · change exactRoot 13 + ((q 7).2-exactRoot 13) = (q 7).2
      ring
  · apply Prod.ext
    · change exactRoot 14 + ((q 8).1-exactRoot 14) = (q 8).1
      ring
    · change exactRoot 15 + ((q 8).2-exactRoot 15) = (q 8).2
      ring
  · apply Prod.ext
    · change exactRoot 16 + ((q 9).1-exactRoot 16) = (q 9).1
      ring
    · change exactRoot 17 + ((q 9).2-exactRoot 17) = (q 9).2
      ring
  · apply Prod.ext
    · change exactRoot 18 + ((q 10).1-exactRoot 18) = (q 10).1
      ring
    · change exactRoot 19 + ((q 10).2-exactRoot 19) = (q 10).2
      ring
  · apply Prod.ext
    · change exactRoot 20 + ((q 11).1-exactRoot 20) = (q 11).1
      ring
    · change exactRoot 21 + ((q 11).2-exactRoot 21) = (q 11).2
      ring
  · apply Prod.ext
    · change exactRoot 22 + ((q 12).1-exactRoot 22) = (q 12).1
      ring
    · change exactRoot 23 + ((q 12).2-exactRoot 23) = (q 12).2
      ring
  · apply Prod.ext
    · change exactRoot 24 + ((q 13).1-exactRoot 24) = (q 13).1
      ring
    · change exactRoot 25 + ((q 13).2-exactRoot 25) = (q 13).2
      ring
  · apply Prod.ext
    · change exactRoot 26 + ((q 14).1-exactRoot 26) = (q 14).1
      ring
    · change exactRoot 27 + ((q 14).2-exactRoot 27) = (q 14).2
      ring
  · apply Prod.ext
    · change exactRoot 28 + ((q 15).1-exactRoot 28) = (q 15).1
      ring
    · change exactRoot 29 + ((q 15).2-exactRoot 29) = (q 15).2
      ring
  · apply Prod.ext
    · change exactRoot 30 + ((q 16).1-exactRoot 30) = (q 16).1
      ring
    · change exactRoot 31 + ((q 16).2-exactRoot 31) = (q 16).2
      ring
  · apply Prod.ext
    · change exactRoot 32 + ((q 17).1-exactRoot 32) = (q 17).1
      ring
    · change exactRoot 33 + ((q 17).2-exactRoot 33) = (q 17).2
      ring
  · apply Prod.ext
    · change exactRoot 34 + ((q 18).1-exactRoot 34) = (q 18).1
      ring
    · change exactRoot 35 + ((q 18).2-exactRoot 35) = (q 18).2
      ring
  · apply Prod.ext
    · change exactRoot 36 + ((q 19).1-exactRoot 36) = (q 19).1
      ring
    · change exactRoot 37 + ((q 19).2-exactRoot 37) = (q 19).2
      ring
  · apply Prod.ext
    · change exactRoot 38 + ((q 20).1-exactRoot 38) = (q 20).1
      ring
    · change exactRoot 39 + ((q 20).2-exactRoot 39) = (q 20).2
      ring
  · apply Prod.ext
    · change exactRoot 40 + ((q 21).1-exactRoot 40) = (q 21).1
      ring
    · change exactRoot 41 + ((q 21).2-exactRoot 41) = (q 21).2
      ring
  · apply Prod.ext
    · change exactRoot 42 + ((q 22).1-exactRoot 42) = (q 22).1
      ring
    · change exactRoot 43 + ((q 22).2-exactRoot 43) = (q 22).2
      ring
  · apply Prod.ext
    · change exactRoot 44 + ((q 23).1-exactRoot 44) = (q 23).1
      ring
    · change exactRoot 45 + ((q 23).2-exactRoot 45) = (q 23).2
      ring
  · apply Prod.ext
    · change exactRoot 46 + ((q 24).1-exactRoot 46) = (q 24).1
      ring
    · change exactRoot 47 + ((q 24).2-exactRoot 47) = (q 24).2
      ring
  · apply Prod.ext
    · change exactRoot 48 + ((q 25).1-exactRoot 48) = (q 25).1
      ring
    · change exactRoot 49 + ((q 25).2-exactRoot 49) = (q 25).2
      ring
  · apply Prod.ext
    · change exactRoot 50 + ((q 26).1-exactRoot 50) = (q 26).1
      ring
    · change exactRoot 51 + ((q 26).2-exactRoot 51) = (q 26).2
      ring
  · apply Prod.ext
    · change exactRoot 52 + ((q 27).1-exactRoot 52) = (q 27).1
      ring
    · change exactRoot 53 + ((q 27).2-exactRoot 53) = (q 27).2
      ring
  · apply Prod.ext
    · change exactRoot 54 + ((q 28).1-exactRoot 54) = (q 28).1
      ring
    · change exactRoot 55 + ((q 28).2-exactRoot 55) = (q 28).2
      ring
  · apply Prod.ext
    · change exactRoot 56 + ((q 29).1-exactRoot 56) = (q 29).1
      ring
    · change exactRoot 57 + ((q 29).2-exactRoot 57) = (q 29).2
      ring
  · apply Prod.ext
    · change exactRoot 58 + ((q 30).1-exactRoot 58) = (q 30).1
      ring
    · change exactRoot 59 + ((q 30).2-exactRoot 59) = (q 30).2
      ring
  · apply Prod.ext
    · change exactRoot 60 + ((q 31).1-exactRoot 60) = (q 31).1
      ring
    · change exactRoot 61 + ((q 31).2-exactRoot 61) = (q 31).2
      ring

/-- The candidate's entire rooted 47-rod realization is forced by its
anchor ball. Arbitrary free-node positions are included. -/
theorem realization_eq (q : Fin 32 → Point) (hzero : q 0 = (1,0))
    (hrod : ∀ e, sqDist (q (rod e).1) (q (rod e).2) ≤ radius^2)
    (hcircle : ∀ i, sqNorm (q (anchor i)) = 1)
    (hball : (∑ i, Energy.Graph.AnchorIsolation.anchorVariation anchor sourceNode q i) ≤ 1/64) :
    q = sourceNode := by
  have he := reconstruct q hzero
  have hd := displacement_zero (displacement q)
    (by simpa only [he] using hrod) (by simpa only [he] using hcircle)
    (by simpa only [he] using hball)
  have hzeroExt : extension (displacement q) = 0 := by
    rw [hd]
    funext j
    refine Fin.addCases (m := 62) (n := 57)
      (motive := fun i => extension (0 : Coordinate → ℝ) i = (0 : ℝ)) ?_ ?_ j
    · intro i
      simp [extension]
    · intro i
      simp [extension]
  rw [hzeroExt, add_zero] at he
  exact he.symm

end DiskCovering.N13.Root.AnchorMatrix
