module

public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

namespace DiskCovering.Geometry.Rod
open DiskCovering.Geometry.Basic (InTriangle blend cross vsub)
noncomputable section

def orient (a b c : Point) : ℝ := cross (vsub b a) (vsub c a)

theorem orient_cyclic (a b c : Point) : orient a b c = orient b c a := by
  unfold orient cross vsub
  ring

theorem orient_reverse (a b c : Point) : orient b a c = -orient a b c := by
  unfold orient cross vsub
  ring

@[simp] theorem orient_first (a b : Point) : orient a b a = 0 := by
  simp [orient,cross,vsub]
@[simp] theorem orient_second (a b : Point) : orient a b b = 0 := by
  unfold orient cross vsub
  ring

theorem orient_sum (a b c p : Point) :
    orient b c p+orient c a p+orient a b p = orient a b c := by
  unfold orient cross vsub
  ring

theorem InTriangle.orient_nonneg {a b c p u v : Point} (hp : InTriangle a b c p)
    (ha : 0 ≤ orient u v a) (hb : 0 ≤ orient u v b) (hc : 0 ≤ orient u v c) :
    0 ≤ orient u v p := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  simp [Fin.sum_univ_succ] at hs hx hy
  have he : orient u v p = w 0*orient u v a+w 1*orient u v b+w 2*orient u v c := by
    dsimp [orient,cross,vsub]
    linear_combination -(v.1-u.1)*hy+(v.2-u.2)*hx-
      ((v.2-u.2)*u.1-(v.1-u.1)*u.2)*hs
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (hw 0) ha) (mul_nonneg (hw 1) hb))
    (mul_nonneg (hw 2) hc)

theorem triangle_of_halfplanes {a b c p : Point} (harea : 0 < orient a b c)
    (hab : 0 ≤ orient a b p) (hbc : 0 ≤ orient b c p) (hca : 0 ≤ orient c a p) :
    InTriangle a b c p := by
  let A := orient a b c
  let w : Fin 3 → ℝ := ![orient b c p/A,orient c a p/A,orient a b p/A]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp [w]
    · exact div_nonneg hbc harea.le
    · exact div_nonneg hca harea.le
    · exact div_nonneg hab harea.le
  · simp [w,Fin.sum_univ_succ]
    rw [← add_div,← add_div,← add_assoc,orient_sum]
    exact div_self harea.ne'
  · simp [w,Fin.sum_univ_succ]
    have hn : A ≠ 0 := harea.ne'
    field_simp [hn]
    dsimp [A,orient,cross,vsub]
    ring
  · simp [w,Fin.sum_univ_succ]
    have hn : A ≠ 0 := harea.ne'
    field_simp [hn]
    dsimp [A,orient,cross,vsub]
    ring

theorem InTriangle.halfplanes {a b c p : Point} (harea : 0 < orient a b c)
    (hp : InTriangle a b c p) :
    0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p := by
  have hbc : 0 ≤ orient b c a := by rw [← orient_cyclic]; exact harea.le
  have hca : 0 ≤ orient c a b := by rw [orient_cyclic]; exact harea.le
  exact ⟨(InTriangle.orient_nonneg hp) (by simp) (by simp) harea.le,
    (InTriangle.orient_nonneg hp) hbc (by simp) (by simp),
    (InTriangle.orient_nonneg hp) (by simp) hca (by simp)⟩

/-- The union survives a diagonal flip in a strictly convex quadrilateral.
This is a pointwise proof and does not invoke a winding-number premise. -/
theorem triangle_flip {a b c d p : Point}
    (habc : 0 < orient a b c) (hacd : 0 < orient a c d)
    (habd : 0 < orient a b d) (hbcd : 0 < orient b c d)
    (hp : InTriangle a b c p ∨ InTriangle a c d p) :
    InTriangle a b d p ∨ InTriangle b c d p := by
  have hBCA : 0 ≤ orient b c a := by rw [← orient_cyclic]; exact habc.le
  have hCDA : 0 ≤ orient c d a := by rw [← orient_cyclic]; exact hacd.le
  have hCDB : 0 ≤ orient c d b := by rw [← orient_cyclic]; exact hbcd.le
  have hDAB : 0 ≤ orient d a b := by rw [orient_cyclic]; exact habd.le
  have hDAC : 0 ≤ orient d a c := by rw [orient_cyclic]; exact hacd.le
  have hedge : 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧
      0 ≤ orient c d p ∧ 0 ≤ orient d a p := by
    rcases hp with hp | hp
    · exact ⟨(InTriangle.orient_nonneg hp) (by simp) (by simp) habc.le,
        (InTriangle.orient_nonneg hp) hBCA (by simp) (by simp),
        (InTriangle.orient_nonneg hp) hCDA hCDB (by simp),
        (InTriangle.orient_nonneg hp) (by simp) hDAB hDAC⟩
    · exact ⟨(InTriangle.orient_nonneg hp) (by simp) habc.le habd.le,
        (InTriangle.orient_nonneg hp) hBCA (by simp) hbcd.le,
        (InTriangle.orient_nonneg hp) hCDA (by simp) (by simp),
        (InTriangle.orient_nonneg hp) (by simp) hDAC (by simp)⟩
  by_cases h : 0 ≤ orient b d p
  · exact Or.inl (triangle_of_halfplanes habd hedge.1 h hedge.2.2.2)
  · have hn : 0 ≤ orient d b p := by rw [orient_reverse]; linarith
    exact Or.inr (triangle_of_halfplanes hbcd hedge.2.1 hedge.2.2.1 hn)

/-- Insert a strict interior vertex into a triangle. -/
theorem triangle_insert {a b c u p : Point} (habc : 0 < orient a b c)
    (habu : 0 < orient a b u) (hbcu : 0 < orient b c u) (hcau : 0 < orient c a u)
    (hp : InTriangle a b c p) :
    InTriangle u a b p ∨ InTriangle u b c p ∨ InTriangle u c a p := by
  have hplanes := (InTriangle.halfplanes (hp := hp)) habc
  have hA : 0 < orient u a b := by rw [orient_cyclic]; exact habu
  have hB : 0 < orient u b c := by rw [orient_cyclic]; exact hbcu
  have hC : 0 < orient u c a := by rw [orient_cyclic]; exact hcau
  have he : orient b c u*orient u a p+orient c a u*orient u b p+
      orient a b u*orient u c p = 0 := by
    unfold orient cross vsub
    ring
  have ab (ha : 0 ≤ orient u a p) (hb : orient u b p ≤ 0) : InTriangle u a b p :=
    triangle_of_halfplanes hA ha hplanes.1 (by rw [orient_reverse]; linarith)
  have bc (hb : 0 ≤ orient u b p) (hc : orient u c p ≤ 0) : InTriangle u b c p :=
    triangle_of_halfplanes hB hb hplanes.2.1 (by rw [orient_reverse]; linarith)
  have ca (hc : 0 ≤ orient u c p) (ha : orient u a p ≤ 0) : InTriangle u c a p :=
    triangle_of_halfplanes hC hc hplanes.2.2 (by rw [orient_reverse]; linarith)
  by_cases ha : 0 ≤ orient u a p
  · by_cases hb : orient u b p ≤ 0
    · exact Or.inl (ab ha hb)
    · by_cases hc : orient u c p ≤ 0
      · exact Or.inr (Or.inl (bc (le_of_not_ge hb) hc))
      · have h1 := mul_nonneg hbcu.le ha
        have h2 := mul_pos hcau (lt_of_not_ge hb)
        have h3 := mul_pos habu (lt_of_not_ge hc)
        linarith only [he,h1,h2,h3]
  · by_cases hc : 0 ≤ orient u c p
    · exact Or.inr (Or.inr (ca hc (le_of_not_ge ha)))
    · by_cases hb : 0 ≤ orient u b p
      · exact Or.inr (Or.inl (bc hb (le_of_not_ge hc)))
      · have h1 := mul_neg_of_pos_of_neg hbcu (lt_of_not_ge ha)
        have h2 := mul_neg_of_pos_of_neg hcau (lt_of_not_ge hb)
        have h3 := mul_neg_of_pos_of_neg habu (lt_of_not_ge hc)
        linarith only [he,h1,h2,h3]

theorem triangle_split_edge {a b c u p : Point} {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : u = blend t a b)
    (habc : 0 < orient a b c) (hauc : 0 < orient a u c) (hubc : 0 < orient u b c)
    (hp : InTriangle a b c p) : InTriangle a u c p ∨ InTriangle u b c p := by
  have hplanes := (InTriangle.halfplanes (hp := hp)) habc
  have h1 : orient a u p = (1-t)*orient a b p := by rw [hu]; unfold orient cross vsub blend; ring
  have h2 : orient u b p = t*orient a b p := by rw [hu]; unfold orient cross vsub blend; ring
  have h1n : 0 ≤ orient a u p := by rw [h1]; exact mul_nonneg (sub_nonneg.mpr ht1) hplanes.1
  have h2n : 0 ≤ orient u b p := by rw [h2]; exact mul_nonneg ht hplanes.1
  by_cases h : 0 ≤ orient u c p
  · exact Or.inl (triangle_of_halfplanes hauc h1n h hplanes.2.2)
  · exact Or.inr (triangle_of_halfplanes hubc h2n hplanes.2.1 (by rw [orient_reverse]; linarith))


/-- An exact determinant test for an edge split. Its hypotheses are finite
polynomial equalities/inequalities, suitable for a rational interval verifier. -/
theorem triangle_split_collinear {a b c u p : Point}
    (habc : 0 < orient a b c) (hauc : 0 < orient a u c)
    (hubc : 0 < orient u b c) (habu : orient a b u = 0)
    (hp : InTriangle a b c p) : InTriangle a u c p ∨ InTriangle u b c p := by
  have hplanes := (InTriangle.halfplanes (hp := hp)) habc
  have hi : orient a b c*orient a u p =
      orient a u c*orient a b p+orient a b u*orient a c p := by
    unfold orient cross vsub
    ring
  have hj : orient a b c*orient u b p =
      orient u b c*orient a b p-orient a b u*orient b c p := by
    unfold orient cross vsub
    ring
  simp only [habu,zero_mul,add_zero,sub_zero] at hi hj
  have ha : 0 ≤ orient a u p := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg habc hn
    have hpos := mul_nonneg hauc.le hplanes.1
    linarith only [hi,hneg,hpos]
  have hb : 0 ≤ orient u b p := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg habc hn
    have hpos := mul_nonneg hubc.le hplanes.1
    linarith only [hj,hneg,hpos]
  by_cases h : 0 ≤ orient u c p
  · exact Or.inl (triangle_of_halfplanes hauc ha h hplanes.2.2)
  · exact Or.inr (triangle_of_halfplanes hubc hb hplanes.2.1
      (by rw [orient_reverse]; linarith))


theorem triangle_merge_collinear {a b c u p : Point}
    (habc : 0 < orient a b c) (hauc : 0 < orient a u c)
    (hubc : 0 < orient u b c) (habu : orient a b u = 0)
    (hp : InTriangle a u c p ∨ InTriangle u b c p) : InTriangle a b c p := by
  have hbcA : 0 ≤ orient b c a := by rw [← orient_cyclic]; exact habc.le
  have hbcU : 0 ≤ orient b c u := by rw [← orient_cyclic]; exact hubc.le
  have hcaB : 0 ≤ orient c a b := by rw [orient_cyclic]; exact habc.le
  have hcaU : 0 ≤ orient c a u := by rw [orient_cyclic]; exact hauc.le
  apply triangle_of_halfplanes habc
  · rcases hp with hp | hp
    · exact (InTriangle.orient_nonneg hp) (by simp) (by rw [habu]) habc.le
    · exact (InTriangle.orient_nonneg hp) (by rw [habu]) (by simp) habc.le
  · rcases hp with hp | hp
    · exact (InTriangle.orient_nonneg hp) hbcA hbcU (by simp)
    · exact (InTriangle.orient_nonneg hp) hbcU (by simp) (by simp)
  · rcases hp with hp | hp
    · exact (InTriangle.orient_nonneg hp) (by simp) hcaU (by simp)
    · exact (InTriangle.orient_nonneg hp) hcaU hcaB (by simp)


end
end DiskCovering.Geometry.Rod
