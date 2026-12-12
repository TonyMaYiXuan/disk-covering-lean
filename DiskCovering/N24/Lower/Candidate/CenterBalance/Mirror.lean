module

public import DiskCovering.N24.Lower.Candidate.CenterBalance.WorkTable

/-! Reflection identities for the port coordinates. -/

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate.CenterBalance
open Geometry.Basic (cross sqNorm vsmul vsub)
open Geometry.Rod (orient)
open DiskCovering.N24.Lower.Candidate.VirtualWork
open scoped BigOperators
noncomputable section

private def reflect (p : Point) : Point := (p.1, -p.2)

private theorem reflect_sub (a b : Point) :
    vsub (reflect a) (reflect b) = reflect (vsub a b) := by
  apply Prod.ext
  · rfl
  · dsimp [vsub, reflect]
    ring

private theorem reflect_smul (w : ℝ) (a : Point) :
    vsmul w (reflect a) = reflect (vsmul w a) := by
  apply Prod.ext
  · rfl
  · dsimp [vsmul, reflect]
    ring

private theorem reflect_cross (a b : Point) :
    cross (reflect a) (reflect b) = -cross a b := by
  dsimp [cross, reflect]
  ring

private theorem reflect_sqNorm (a : Point) : sqNorm (reflect a) = sqNorm a := by
  dsimp [sqNorm, reflect]
  ring

private theorem reflect_orient (a b c : Point) :
    orient (reflect a) (reflect b) (reflect c) = -orient a b c := by
  simp only [orient, reflect_sub, reflect_cross]

private theorem sub_mul_neg (a b x y : ℝ) :
    a * -x - b * -y = -(a * x - b * y) := by ring

private theorem reflect_face (a b c : Point) :
    Upper.faceWitness (reflect a) (reflect b) (reflect c) =
      reflect (Upper.faceWitness a b c) := by
  simp only [Upper.faceWitness, reflect_sub, reflect_sqNorm, reflect_orient]
  apply Prod.ext
  · dsimp only [reflect]
    rw [sub_mul_neg, mul_neg, neg_div_neg_eq]
  · dsimp only [reflect]
    rw [mul_neg, div_neg]
    ring

private theorem reflect_anchor (a b : Point) (t : ℝ) :
    Upper.contactAnchor (reflect a) (reflect b) t =
      reflect (Upper.contactAnchor a b t) := by
  simp only [Upper.contactAnchor, reflect_sqNorm, reflect_cross]
  apply Prod.ext
  · dsimp only [reflect]
    rw [sub_mul_neg, mul_neg, neg_div_neg_eq]
  · dsimp only [reflect]
    rw [mul_neg, div_neg]

private theorem anchor_swap (a b : Point) (t : ℝ) :
    Upper.contactAnchor b a t = Upper.contactAnchor a b t := by
  have hc : cross b a = -cross a b := by dsimp [cross]; ring
  simp only [Upper.contactAnchor, hc, mul_neg]
  apply Prod.ext
  · change (_ - _) / -(2 * cross a b) = (_ - _) / (2 * cross a b)
    rw [←neg_sub, neg_div_neg_eq]
  · change (_ - _) / -(2 * cross a b) = (_ - _) / (2 * cross a b)
    rw [←neg_sub, neg_div_neg_eq]

private def triValue (a b c : Point) (i : Fin 3) : Point :=
  let q := Upper.faceWitness a b c
  let s := cross (vsub q a) (vsub c a) / orient a b c
  let t := cross (vsub b a) (vsub q a) / orient a b c
  let w := if i = 0 then 1-s-t else if i = 1 then s else t
  let x := if i = 0 then a else if i = 1 then b else c
  vsmul w (vsub x q)

private theorem triValue_reflect (a b c : Point) (i : Fin 3) :
    triValue (reflect a) (reflect b) (reflect c) i = reflect (triValue a b c i) := by
  simp only [triValue, reflect_face, reflect_sub, reflect_cross, reflect_orient, neg_div_neg_eq]
  split_ifs <;> rw [reflect_sub, reflect_smul]

private theorem triValue_eq (a b c : Fin 24) (i : Fin 3) :
    triValue (centers a) (centers b) (centers c) i =
      vsmul (share (Contact.triangle a b c) i)
        (vsub (if i = 0 then centers a else if i = 1 then centers b else centers c)
          (Contact.triangle a b c).witness) := by
  unfold triValue share
  rw [(triangle_share a b c).1, (triangle_share a b c).2]
  rfl

private def pairValue (a b : Point) (t : ℝ) (first : Bool) : Point :=
  let q := Upper.contactAnchor a b t
  let s := -cross q b / (cross q a - cross q b)
  vsmul (if first then s else 1-s) (vsub (if first then a else b) q)

private theorem weight_reflect (x y : ℝ) :
    -(-y) / (-x - -y) = -y / (x - y) := by
  have d : -x - -y = -(x - y) := by ring
  rw [d, neg_div_neg_eq]

private theorem pairValue_reflect (a b : Point) (t : ℝ) (first : Bool) :
    pairValue (reflect a) (reflect b) t first = reflect (pairValue a b t first) := by
  simp only [pairValue, reflect_anchor, reflect_cross, weight_reflect]
  cases first <;> simp only [Bool.false_eq_true, ite_false, ite_true, reflect_sub, reflect_smul]

private theorem pairValue_flip (a b : Point) (t : ℝ)
    (h : cross (Upper.contactAnchor a b t) a - cross (Upper.contactAnchor a b t) b ≠ 0) :
    pairValue b a t true = pairValue a b t false := by
  unfold pairValue
  simp only [anchor_swap a b, ite_true, Bool.false_eq_true, ite_false]
  congr 1
  rw [←neg_sub (cross (Upper.contactAnchor a b t) a) (cross (Upper.contactAnchor a b t) b),
    neg_div_neg_eq]
  field_simp [h]
  ring

private theorem pairValue_eq (a b : Fin 24) (first : Bool) :
    pairValue (centers a) (centers b) (Root.exactRoot 23) first =
      vsmul (share (Contact.boundary a b) (if first then 0 else 1))
        (vsub (if first then centers a else centers b) (Contact.boundary a b).witness) := by
  unfold pairValue share
  rw [boundary_share]
  cases first <;> rfl

private theorem reflect_center_0 : reflect (centers 0) = centers 0 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_1 : reflect (centers 1) = centers 3 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_4 : reflect (centers 4) = centers 5 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_7 : reflect (centers 7) = centers 7 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_8 : reflect (centers 8) = centers 6 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_9 : reflect (centers 9) = centers 10 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_10 : reflect (centers 10) = centers 9 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_11 : reflect (centers 11) = centers 12 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_12 : reflect (centers 12) = centers 11 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

private theorem reflect_center_19 : reflect (centers 19) = centers 19 := by
  simp [reflect, DiskCovering.N24.Root.centers, DiskCovering.N24.Root.centersAt, Root.centerExpr, Root.Expr.eval]

theorem mirror_0_3_1 : (port 0).2 = -(port 3).2 := by
  have h := triValue_reflect (centers 0) (centers 1) (centers 8) 0
  rw [reflect_center_0, reflect_center_1, reflect_center_8, triValue_eq, triValue_eq] at h
  change port 3 = reflect (port 0) at h
  have y := congrArg Prod.snd h
  change (port 3).2 = -(port 0).2 at y
  linarith only [y]

theorem mirror_6_15_1 : (port 6).2 = -(port 15).2 := by
  have h := triValue_reflect (centers 0) (centers 4) (centers 7) 0
  rw [reflect_center_0, reflect_center_4, reflect_center_7, triValue_eq, triValue_eq] at h
  change port 15 = reflect (port 6) at h
  have y := congrArg Prod.snd h
  change (port 15).2 = -(port 6).2 at y
  linarith only [y]

theorem mirror_8_17_1 : (port 8).2 = -(port 17).2 := by
  have h := triValue_reflect (centers 0) (centers 4) (centers 7) 2
  rw [reflect_center_0, reflect_center_4, reflect_center_7, triValue_eq, triValue_eq] at h
  change port 17 = reflect (port 8) at h
  have y := congrArg Prod.snd h
  change (port 17).2 = -(port 8).2 at y
  linarith only [y]

theorem mirror_9_12_1 : (port 9).2 = -(port 12).2 := by
  have h := triValue_reflect (centers 0) (centers 4) (centers 8) 0
  rw [reflect_center_0, reflect_center_4, reflect_center_8, triValue_eq, triValue_eq] at h
  change port 12 = reflect (port 9) at h
  have y := congrArg Prod.snd h
  change (port 12).2 = -(port 9).2 at y
  linarith only [y]

theorem mirror_31_43_1 : (port 31).2 = -(port 43).2 := by
  have h := triValue_reflect (centers 4) (centers 7) (centers 10) 1
  rw [reflect_center_4, reflect_center_7, reflect_center_10, triValue_eq, triValue_eq] at h
  change port 43 = reflect (port 31) at h
  have y := congrArg Prod.snd h
  change (port 43).2 = -(port 31).2 at y
  linarith only [y]

theorem mirror_51_54_1 : (port 51).2 = -(port 54).2 := by
  have h := triValue_reflect (centers 7) (centers 9) (centers 19) 0
  rw [reflect_center_7, reflect_center_9, reflect_center_19, triValue_eq, triValue_eq] at h
  change port 54 = reflect (port 51) at h
  have y := congrArg Prod.snd h
  change (port 54).2 = -(port 51).2 at y
  linarith only [y]

theorem mirror_53_56_1 : (port 53).2 = -(port 56).2 := by
  have h := triValue_reflect (centers 7) (centers 9) (centers 19) 2
  rw [reflect_center_7, reflect_center_9, reflect_center_19, triValue_eq, triValue_eq] at h
  change port 56 = reflect (port 53) at h
  have y := congrArg Prod.snd h
  change (port 56).2 = -(port 53).2 at y
  linarith only [y]

theorem mirror_63_67_1 : (port 63).2 = -(port 67).2 := by
  have h := pairValue_reflect (centers 9) (centers 19) (Root.exactRoot 23) false
  rw [reflect_center_9, reflect_center_19, pairValue_eq, pairValue_eq] at h
  change port 67 = reflect (port 63) at h
  have y := congrArg Prod.snd h
  change (port 67).2 = -(port 63).2 at y
  linarith only [y]

private theorem mirror_68_69 : port 69 = reflect (port 68) := by
  have h := pairValue_reflect (centers 11) (centers 12) (Root.exactRoot 23) true
  rw [reflect_center_11, reflect_center_12, pairValue_flip (centers 11) (centers 12) _
    (clamp_ne 4 (by rfl)), pairValue_eq, pairValue_eq] at h
  exact h

theorem mirror_68_69_0 : (port 68).1 = (port 69).1 :=
  (congrArg Prod.fst mirror_68_69).symm

theorem mirror_68_69_1 : (port 68).2 = -(port 69).2 := by
  have y := congrArg Prod.snd mirror_68_69
  change (port 69).2 = -(port 68).2 at y
  linarith only [y]

end
end DiskCovering.N24.Lower.Candidate.CenterBalance
