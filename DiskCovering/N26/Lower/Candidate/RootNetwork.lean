module

public import DiskCovering.N26.Configuration
public import DiskCovering.N26.Lower.Candidate.FirstVariation
public import DiskCovering.Geometry.Basic.GeneralPosition

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (PerturbationCurve circumcenter cross sqNorm vsub)
noncomputable section

def tripleCenters (x : Root.Variables) (j : Interior) (k : Fin 3) : Point :=
  centersAt x (ownersOfTriple j k)

def innerAt (x : Root.Variables) (j : Interior) : Point :=
  circumcenter (tripleCenters x j 0) (tripleCenters x j 1) (tripleCenters x j 2)

def rootNodes (x : Root.Variables) : Node → Point :=
  positions (anchorsAt x) (centersAt x) (innerAt x)

def pairShares (x : Root.Variables) (j : Fin 16) : Fin 2 → ℝ :=
  let q := anchorsAt x (anchorOfPair j)
  let a := cross q (centersAt x (ownersOfPair j 0))
  let b := cross q (centersAt x (ownersOfPair j 1))
  let s := -b/(a-b)
  ![s,1-s]

def tripleShares (x : Root.Variables) (j : Interior) : Fin 3 → ℝ :=
  let a := tripleCenters x j 0
  let u := vsub (tripleCenters x j 1) a
  let v := vsub (tripleCenters x j 2) a
  let z := vsub (innerAt x j) a
  let b := cross z v / cross u v
  let c := cross u z / cross u v
  ![1-b-c,b,c]

def rodWeight (x : Root.Variables) (faceWeights : Fin 36 → ℝ) (e : Rod) : ℝ :=
  if h : e.val < 32 then
    let j := pairRow e h
    faceWeights (Fin.castAdd 20 j) * pairShares x j (pairSlot e)
  else
    let j := tripleRow e
    faceWeights (Fin.natAdd 16 j) * tripleShares x j (tripleSlot e)

theorem shares_sum_pair (x : Root.Variables) (j : Fin 16) : ∑ k, pairShares x j k = 1 := by
  simp [pairShares, Fin.sum_univ_succ]

theorem shares_sum_triple (x : Root.Variables) (j : Interior) : ∑ k, tripleShares x j k = 1 := by
  simp [tripleShares, Fin.sum_univ_succ]

theorem weight_sum (x : Root.Variables) (faceWeights : Fin 36 → ℝ) :
    (∑ e, rodWeight x faceWeights e) = ∑ j, faceWeights j := by
  let p := fun (j : Fin 16) (k : Fin 2) => faceWeights (Fin.castAdd 20 j) * pairShares x j k
  let t := fun (j : Interior) (k : Fin 3) => faceWeights (Fin.natAdd 16 j) * tripleShares x j k
  have he (e : Rod) : rodWeight x faceWeights e =
      Sum.elim (fun i => p i.1 i.2) (fun i => t i.1 i.2) (slot e) := by
    by_cases h : e.val < 32 <;> simp [rodWeight, slot, h, p, t]
  simp_rw [he]
  rw [sum_slots p t, Fin.sum_univ_add (a := 16) (b := 20) faceWeights]
  simp only [p, t, ← Finset.mul_sum, shares_sum_pair, shares_sum_triple, mul_one]

theorem weight_pos (x : Root.Variables) (faceWeights : Fin 36 → ℝ)
    (hWeights : ∀ j, 0 < faceWeights j) (hp : ∀ j k, 0 < pairShares x j k)
    (ht : ∀ j k, 0 < tripleShares x j k) (e : Rod) : 0 < rodWeight x faceWeights e := by
  unfold rodWeight
  split <;> exact mul_pos (hWeights _) (by first | apply hp | apply ht)

theorem circum_radius (a b c : Point) (hn : cross (vsub b a) (vsub c a) ≠ 0) :
    sqDist (circumcenter a b c) a = Root.circumSquared a b c := by
  dsimp [Root.circumSquared, circumcenter, sqDist, sqNorm, cross, vsub] at hn ⊢
  field_simp [hn]
  ring

/-- The central residual of the three-real-variable system is exactly positive
    internal contact number 2, through centers 3, 4 and 18. -/
theorem residual_contact (x : Root.Variables) (hx : Root.IsRoot x)
    (hn : cross (vsub (tripleCenters x 2 1) (tripleCenters x 2 0))
      (vsub (tripleCenters x 2 2) (tripleCenters x 2 0)) ≠ 0) :
    sqDist (innerAt x 2) (tripleCenters x 2 0) = x 2 := by
  rw [innerAt, circum_radius _ _ _ hn]
  exact sub_eq_zero.mp (Root.residual_eq_zero hx)

theorem triple_contact (x : Root.Variables) (j : Interior)
    (hn : cross (vsub (tripleCenters x j 1) (tripleCenters x j 0))
      (vsub (tripleCenters x j 2) (tripleCenters x j 0)) ≠ 0)
    (hf : Root.circumSquared (tripleCenters x j 0) (tripleCenters x j 1)
      (tripleCenters x j 2) = x 2) (k : Fin 3) :
    sqDist (innerAt x j) (tripleCenters x j k) = x 2 := by
  have h0 := (circum_radius _ _ _ hn).trans hf
  have eqs := Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ hn
  fin_cases k
  · exact h0
  · exact eqs.1.symm.trans h0
  · exact eqs.2.symm.trans h0

theorem root_contacts (x : Root.Variables)
    (hp : ∀ j k, sqDist (centersAt x (ownersOfPair j k)) (anchorsAt x (anchorOfPair j)) = x 2)
    (hn : ∀ j, cross (vsub (tripleCenters x j 1) (tripleCenters x j 0))
      (vsub (tripleCenters x j 2) (tripleCenters x j 0)) ≠ 0)
    (ht : ∀ j, Root.circumSquared (tripleCenters x j 0) (tripleCenters x j 1)
      (tripleCenters x j 2) = x 2)
    (e : Rod) : sqDist (rootNodes x (edge e).1) (rootNodes x (edge e).2) = x 2 := by
  by_cases h : e.val < 32
  · simpa [rootNodes, edge, h] using hp (pairRow e h) (pairSlot e)
  · have hh := triple_contact x (tripleRow e) (hn _) (ht _) (tripleSlot e)
    have hs (a b : Point) : sqDist a b = sqDist b a := by unfold sqDist; ring
    rw [hs] at hh
    simpa [rootNodes, edge, h, tripleCenters] using hh

end
end DiskCovering.N26.Lower.Candidate
