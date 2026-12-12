module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftOrbits

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.StationaryLift
open DiskCovering.N26.Root (reflectX reflectY antipode centersAt anchorsAt)
open Geometry.Basic (PerturbationCurve cross dot vsub)
open scoped BigOperators Matrix
noncomputable section

def parity : Fin 4 → ℝ := ![1,-1,-1,1]

theorem act_sub (g : Fin 4) (a b : Point) :
    vsub (Upper.act g a) (Upper.act g b) = Upper.act g (vsub a b) := by
  fin_cases g <;> apply Prod.ext <;> simp [Upper.act,reflectX,reflectY,antipode,vsub] <;> ring

theorem act_cross (g : Fin 4) (a b : Point) :
    cross (Upper.act g a) (Upper.act g b) = parity g * cross a b := by
  fin_cases g <;> simp [Upper.act,parity,reflectX,reflectY,antipode,cross] <;> ring

theorem act_dot (g : Fin 4) (a b : Point) : dot (Upper.act g a) b = dot a (Upper.act g b) := by
  fin_cases g <;> simp [Upper.act,reflectX,reflectY,antipode,dot]

theorem pair_centers (z : Root.Variables) (j : Fin 16) (k : Fin 2) :
    centersAt z (ownersOfPair j k) = Upper.act (movePair j)
      (centersAt z (ownersOfPair (basePair (seedPair j)) (slotPair j k))) := by
  rw [p_sites,Upper.perm_center]

theorem pair_anchors (z : Root.Variables) (j : Fin 16) :
    anchorsAt z (anchorOfPair j) = Upper.act (movePair j)
      (anchorsAt z (anchorOfPair (basePair (seedPair j)))) := by rw [p_anchor,Upper.perm_anchor]

theorem tri_centers (z : Root.Variables) (j : Interior) (k : Fin 3) :
    tripleCenters z j k = Upper.act (moveTri j)
      (tripleCenters z (baseTriple (seedTri j)) (slotTri j k)) := by
  unfold tripleCenters; rw [t_sites,Upper.perm_center]

theorem tri_witness (z : Root.Variables) (hz : z ∈ Root.box) (j : Interior) :
    innerAt z j = Upper.act (moveTri j) (innerAt z (baseTriple (seedTri j))) := by
  let t := baseTriple (seedTri j)
  have h := Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ (triple_nondegenerate z hz t)
  have same (k : Fin 3) : sqDist (innerAt z t) (tripleCenters z t k) =
      sqDist (innerAt z t) (tripleCenters z t 0) := by
    fin_cases k
    · rfl
    · exact h.1.symm
    · exact h.2.symm
  have allk (k : Fin 3) : sqDist (Upper.act (moveTri j) (innerAt z t)) (tripleCenters z j k) =
      sqDist (innerAt z t) (tripleCenters z t 0) := by
    rw [tri_centers,Upper.act_dist]
    exact same _
  have hd := triple_nondegenerate z hz j
  exact Geometry.Basic.PerturbationCurve.equidistant_center_unique hd (Geometry.Basic.PerturbationCurve.circum_equidistant _ _ _ hd)
    ⟨(allk 0).trans (allk 1).symm,(allk 0).trans (allk 2).symm⟩

def pFraction (P : Fin 2 → Point) (q : Point) : Fin 2 → ℝ :=
  let a := cross q (P 0)
  let b := cross q (P 1)
  let s := -b/(a-b)
  ![s,1-s]

def bary (P : Fin 3 → Point) (q : Point) : Fin 3 → ℝ :=
  let u := vsub (P 1) (P 0)
  let v := vsub (P 2) (P 0)
  let z := vsub q (P 0)
  let b := cross z v / cross u v
  let c := cross u z / cross u v
  ![1-b-c,b,c]

private theorem neg_ratio (p a b : ℝ) (hp : p ≠ 0) :
    -(p*b)/(p*a-p*b) = -b/(a-b) := by
  rw [←mul_sub,←mul_neg,mul_div_mul_left _ _ hp]

private theorem p_act (g : Fin 4) (P : Fin 2 → Point) (q : Point) :
    pFraction (fun k => Upper.act g (P k)) (Upper.act g q) = pFraction P q := by
  have hp : parity g ≠ 0 := by fin_cases g <;> norm_num [parity]
  simp only [pFraction,act_cross,neg_ratio _ _ _ hp]

private theorem bary_act (g : Fin 4) (P : Fin 3 → Point) (q : Point) :
    bary (fun k => Upper.act g (P k)) (Upper.act g q) = bary P q := by
  have hp : parity g ≠ 0 := by fin_cases g <;> norm_num [parity]
  simp only [bary,act_sub,act_cross,mul_div_mul_left _ _ hp]

private theorem p_reorder (P : Fin 2 → Point) (q : Point) (k : Fin 2) (v : Fin 2 → Fin 2)
    (hv : v = ![0,1] ∨ v = ![1,0]) (hd : cross q (P 0)-cross q (P 1) ≠ 0) :
    pFraction (fun j => P (v j)) q k = pFraction P q (v k) := by
  rcases hv with rfl|rfl
  · fin_cases k <;> rfl
  · have hn : cross q (P 1)-cross q (P 0) ≠ 0 := by intro h; apply hd; linarith
    fin_cases k <;> simp [pFraction] <;> field_simp [hd,hn] <;> ring

private theorem bary_reorder (P : Fin 3 → Point) (q : Point) (k : Fin 3) (v : Fin 3 → Fin 3)
    (hv : v = ![0,1,2] ∨ v = ![1,0,2] ∨ v = ![0,2,1])
    (hd : cross (vsub (P 1) (P 0)) (vsub (P 2) (P 0)) ≠ 0) :
    bary (fun j => P (v j)) q k = bary P q (v k) := by
  have hn1 : cross (vsub (P 0) (P 1)) (vsub (P 2) (P 1)) =
      -cross (vsub (P 1) (P 0)) (vsub (P 2) (P 0)) := by dsimp [vsub,cross]; ring
  have hn2 : cross (vsub (P 2) (P 0)) (vsub (P 1) (P 0)) =
      -cross (vsub (P 1) (P 0)) (vsub (P 2) (P 0)) := by dsimp [vsub,cross]; ring
  rcases hv with rfl|rfl|rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> simp [bary,hn1] <;> field_simp [hd] <;> dsimp [vsub,cross] <;> ring
  · fin_cases k <;> simp [bary,hn2] <;> field_simp [hd] <;> dsimp [vsub,cross] <;> ring

theorem pair_share_transport (z : Root.Variables) (hz : z ∈ Root.box) (j : Fin 16) (k : Fin 2) :
    pairShares z j k = pairShares z (basePair (seedPair j)) (slotPair j k) := by
  let t := basePair (seedPair j)
  let P : Fin 2 → Point := fun k => centersAt z (ownersOfPair t k)
  let q := anchorsAt z (anchorOfPair t)
  change pFraction (fun a => centersAt z (ownersOfPair j a)) (anchorsAt z (anchorOfPair j)) k =
    pFraction P q (slotPair j k)
  have he : (fun a => centersAt z (ownersOfPair j a)) = fun a => Upper.act (movePair j) (P (slotPair j a)) :=
    funext (pair_centers z j)
  rw [he,pair_anchors,p_act]
  apply p_reorder
  · fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact pair_transverse_actual z hz t

theorem tri_share_transport (z : Root.Variables) (hz : z ∈ Root.box) (j : Interior) (k : Fin 3) :
    tripleShares z j k = tripleShares z (baseTriple (seedTri j)) (slotTri j k) := by
  let t := baseTriple (seedTri j)
  let P := tripleCenters z t
  change bary (tripleCenters z j) (innerAt z j) k = bary P (innerAt z t) (slotTri j k)
  have he : tripleCenters z j = fun a => Upper.act (moveTri j) (P (slotTri j a)) :=
    funext (tri_centers z j)
  rw [he,tri_witness z hz j,bary_act]
  apply bary_reorder
  · fin_cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  · exact triple_nondegenerate z hz t

end
end DiskCovering.N26.Lower.Candidate.StationaryLift
