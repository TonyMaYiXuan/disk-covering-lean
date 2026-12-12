module

public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover

@[expose] public section

/-!
The triangle of pair-owner witnesses contains every point nearest to a
site strictly inside the triangle of the three competing sites.

The proof is an explicit positive inverse, in distance-difference
coordinates.  It is independent of a planar graph embedding or a Jordan
curve theorem.  All weights are constructed from the actual points.
-/

namespace DiskCovering.Geometry.Rod.TriangleWitnessContainment
open DiskCovering.Geometry.Basic (InTriangle blend cross dot sqDist_pos sqNorm_nonneg vsub weighted_sqDist_identity)
noncomputable section

def gap (v a x : Point) : ℝ := sqDist x a-sqDist x v

def baryPoint (w : Fin 3 → ℝ) (q : Fin 3 → Point) : Point :=
  (∑ i, w i*(q i).1, ∑ i, w i*(q i).2)

theorem gap_baryPoint (v a : Point) (w : Fin 3 → ℝ) (q : Fin 3 → Point)
    (hs : (∑ i, w i) = 1) :
    gap v a (baryPoint w q) = ∑ i, w i*gap v a (q i) := by
  simp [Fin.sum_univ_succ] at hs
  simp [gap, baryPoint, sqDist, Fin.sum_univ_succ]
  linear_combination -(a.1^2+a.2^2-v.1^2-v.2^2)*hs

theorem weighted_gap_constant (v : Point) (a : Fin 3 → Point) (lam : Fin 3 → ℝ)
    (hs : (∑ i, lam i) = 1)
    (hx : (∑ i, lam i*(a i).1) = v.1)
    (hy : (∑ i, lam i*(a i).2) = v.2) (x : Point) :
    (∑ i, lam i*gap v (a i) x) = ∑ i, lam i*sqDist v (a i) := by
  have hid := weighted_sqDist_identity Finset.univ lam a x v hs hx hy
  have hsym : sqDist v x = sqDist x v := by dsimp [sqDist]; ring
  simp only [gap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  rw [hsym] at hid
  linarith only [hid]

/-- Two independent distance-difference coordinates determine the point. -/
theorem gap_injective {v a b x y : Point}
    (hcross : cross (vsub a v) (vsub b v) ≠ 0)
    (ha : gap v a x = gap v a y) (hb : gap v b x = gap v b y) : x = y := by
  have hda : dot (vsub x y) (vsub a v) = 0 := by
    dsimp [gap, sqDist, dot, vsub] at ha ⊢
    nlinarith only [ha]
  have hdb : dot (vsub x y) (vsub b v) = 0 := by
    dsimp [gap, sqDist, dot, vsub] at hb ⊢
    nlinarith only [hb]
  have hx : cross (vsub a v) (vsub b v)*(x.1-y.1) = 0 := by
    calc
      _ = (b.2-v.2)*dot (vsub x y) (vsub a v)-
          (a.2-v.2)*dot (vsub x y) (vsub b v) := by
        dsimp [cross, dot, vsub]
        ring
      _ = 0 := by rw [hda, hdb]; ring
  have hy : cross (vsub a v) (vsub b v)*(x.2-y.2) = 0 := by
    calc
      _ = (a.1-v.1)*dot (vsub x y) (vsub b v)-
          (b.1-v.1)*dot (vsub x y) (vsub a v) := by
        dsimp [cross, dot, vsub]
        ring
      _ = 0 := by rw [hda, hdb]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hcross))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hcross))

/-- Positive distance-difference coordinates give an explicit convex
combination of the three opposite-edge witnesses.  At witness q i, the
other two sites are equally near and at least as near as v. -/
theorem nearest_mem_witness_triangle
    (v : Point) (a q : Fin 3 → Point) (lam s : Fin 3 → ℝ)
    (hlam : ∀ i, 0 < lam i) (hsum : (∑ i, lam i) = 1)
    (hvx : (∑ i, lam i*(a i).1) = v.1)
    (hvy : (∑ i, lam i*(a i).2) = v.2)
    (hcross : cross (vsub (a 0) v) (vsub (a 1) v) ≠ 0)
    (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i j, j ≠ i → gap v (a j) (q i) = -s i)
    {x : Point} (hx : ∀ i, 0 ≤ gap v (a i) x) :
    InTriangle (q 0) (q 1) (q 2) x := by
  let E : ℝ := ∑ i, lam i*sqDist v (a i)
  have hva : v ≠ a 0 := by
    intro he
    have hz : cross (vsub (a 0) v) (vsub (a 1) v) = 0 := by
      rw [he]
      simp [cross, vsub]
    exact hcross hz
  have hE : 0 < E := by
    have h0 := mul_pos (hlam 0) (sqDist_pos hva)
    have h1 : 0 ≤ lam 1 * sqDist v (a 1) :=
      mul_nonneg (hlam 1).le (sqNorm_nonneg (vsub v (a 1)))
    have h2 : 0 ≤ lam 2 * sqDist v (a 2) :=
      mul_nonneg (hlam 2).le (sqNorm_nonneg (vsub v (a 2)))
    dsimp [E]
    simp [Fin.sum_univ_succ]
    linarith only [h0, h1, h2]
  have hconstant (p : Point) : (∑ i, lam i*gap v (a i) p) = E :=
    weighted_gap_constant v a lam hsum hvx hvy p
  have hdiag (i : Fin 3) :
      lam i*gap v (a i) (q i) = E+(1-lam i)*s i := by
    have hparts : (∑ j, lam j*gap v (a j) (q i)) =
        lam i*(gap v (a i) (q i)+s i)-s i := by
      calc
        _ = ∑ j, ((if j = i then lam i*(gap v (a i) (q i)+s i) else 0)-
            lam j*s i) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j
            simp only [ite_true]
            ring
          · rw [hq i j hji]
            simp only [hji, ite_false]
            ring
        _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    rw [hconstant] at hparts
    nlinarith only [hparts]
  have hentry (i j : Fin 3) :
      lam j*gap v (a j) (q i) =
        (if i = j then E+s i else 0)-lam j*s i := by
    by_cases hij : i = j
    · subst j
      rw [hdiag]
      simp only [ite_true]
      ring
    · rw [hq i j (Ne.symm hij)]
      simp only [hij, ite_false]
      ring
  let k : Fin 3 → ℝ := fun i => lam i/(E+s i)
  have hden (i : Fin 3) : 0 < E+s i := add_pos_of_pos_of_nonneg hE (hs i)
  have hk (i : Fin 3) : 0 < k i := div_pos (hlam i) (hden i)
  have hkE (i : Fin 3) : k i*(E+s i) = lam i :=
    div_mul_cancel₀ _ (hden i).ne'
  let A : ℝ := ∑ i, k i*gap v (a i) x
  let B : ℝ := ∑ i, k i
  have hB : 0 < B := by
    dsimp [B]
    simp [Fin.sum_univ_succ]
    linarith [hk 0, hk 1, hk 2]
  have hA : A ≤ 1 := by
    have hsum : E*A+(∑ i, s i*k i*gap v (a i) x) = E := by
      calc
        _ = ∑ i, (k i*(E+s i))*gap v (a i) x := by
          simp [A, Fin.sum_univ_succ]
          ring
        _ = E := by simp_rw [hkE]; exact hconstant x
    have hnonneg : 0 ≤ ∑ i, s i*k i*gap v (a i) x :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hs i) (hk i).le) (hx i))
    have hscaled : E*A ≤ E*1 := by nlinarith only [hsum, hnonneg]
    exact le_of_mul_le_mul_left hscaled hE
  let t : ℝ := (1-A)/B
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hA) hB.le
  have htB : t*B = 1-A := div_mul_cancel₀ _ hB.ne'
  let w : Fin 3 → ℝ := fun i => k i*(gap v (a i) x+t)
  have hw (i : Fin 3) : 0 ≤ w i := mul_nonneg (hk i).le (add_nonneg (hx i) ht)
  have hwsum : (∑ i, w i) = 1 := by
    have hid : (∑ i, w i) = A+t*B := by
      simp [w, A, B, Fin.sum_univ_succ]
      ring
    rw [hid, htB]
    ring
  have hwE (i : Fin 3) : w i*(E+s i) = lam i*(gap v (a i) x+t) := by
    calc
      _ = (k i*(E+s i))*(gap v (a i) x+t) := by dsimp [w]; ring
      _ = _ := by rw [hkE]
  let S : ℝ := ∑ i, w i*s i
  have hS : S = t := by
    have hid : E+S = E+t := by
      calc
        _ = ∑ i, w i*(E+s i) := by
          change E+(∑ i, w i*s i) = _
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hwsum, one_mul]
        _ = ∑ i, lam i*(gap v (a i) x+t) := by simp_rw [hwE]
        _ = E+t := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
            hconstant]
    linarith only [hid]
  let z : Point := baryPoint w q
  have hgap (j : Fin 3) : gap v (a j) z = gap v (a j) x := by
    have hscaled : lam j*gap v (a j) z = w j*(E+s j)-lam j*S := by
      calc
        _ = ∑ i, w i*(lam j*gap v (a j) (q i)) := by
          rw [show gap v (a j) z = ∑ i, w i*gap v (a j) (q i) from
            gap_baryPoint v (a j) w q hwsum]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ∑ i, w i*((if i = j then E+s i else 0)-lam j*s i) := by
          simp_rw [hentry]
        _ = _ := by
          fin_cases j <;> simp [S, Fin.sum_univ_succ] <;> ring
    rw [hwE, hS] at hscaled
    apply mul_left_cancel₀ (hlam j).ne'
    nlinarith only [hscaled]
  have hzx : z = x := gap_injective hcross (hgap 0) (hgap 1)
  refine ⟨w, hw, hwsum, ?_, ?_⟩
  · have hz := congrArg Prod.fst hzx
    simpa [z, baryPoint, Fin.sum_univ_succ] using hz
  · have hz := congrArg Prod.snd hzx
    simpa [z, baryPoint, Fin.sum_univ_succ] using hz

/-- The actual opposite-edge witnesses form a positively oriented,
nondegenerate triangle.  The determinant is a sum of positive/nonnegative
terms, using the same distance-difference coordinates as containment. -/
theorem witness_orientation_positive
    (v : Point) (a q : Fin 3 → Point) (lam s : Fin 3 → ℝ) (E : ℝ)
    (hlam : ∀ i, 0 < lam i) (hsum : (∑ i, lam i) = 1) (hE : 0 < E)
    (hcross : 0 < cross (vsub (a 0) v) (vsub (a 1) v))
    (hs : ∀ i, 0 ≤ s i)
    (hq : ∀ i j, j ≠ i → gap v (a j) (q i) = -s i)
    (hconstant : ∀ p, (∑ i, lam i*gap v (a i) p) = E) :
    0 < orient (q 0) (q 1) (q 2) := by
  have hsum' : lam 0+lam 1+lam 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have hdiag0 : lam 0*gap v (a 0) (q 0) = E+(lam 1+lam 2)*s 0 := by
    have hh := hconstant (q 0)
    simp [Fin.sum_univ_succ] at hh
    rw [hq 0 1 (by decide), hq 0 2 (by decide)] at hh
    nlinarith only [hh]
  have hdiag1 : lam 1*gap v (a 1) (q 1) = E+(lam 0+lam 2)*s 1 := by
    have hh := hconstant (q 1)
    simp [Fin.sum_univ_succ] at hh
    rw [hq 1 0 (by decide), hq 1 2 (by decide)] at hh
    nlinarith only [hh]
  have hdet : 4*cross (vsub (a 0) v) (vsub (a 1) v)*orient (q 0) (q 1) (q 2) =
      (gap v (a 0) (q 1)-gap v (a 0) (q 0))*
        (gap v (a 1) (q 2)-gap v (a 1) (q 0))-
      (gap v (a 0) (q 2)-gap v (a 0) (q 0))*
        (gap v (a 1) (q 1)-gap v (a 1) (q 0)) := by
    dsimp [gap, sqDist, cross, vsub, orient]
    ring
  rw [hq 1 0 (by decide), hq 2 1 (by decide), hq 0 1 (by decide),
    hq 2 0 (by decide)] at hdet
  let P : ℝ := E^2+E*((lam 1+lam 2)*s 0+(lam 0+lam 2)*s 1+
    (lam 0+lam 1)*s 2)+lam 2*s 0*s 1+lam 1*s 0*s 2+lam 0*s 1*s 2
  have hpoly : (4*lam 0*lam 1*cross (vsub (a 0) v) (vsub (a 1) v))*
      orient (q 0) (q 1) (q 2) = P := by
    calc
      _ = (lam 0*gap v (a 0) (q 0))*(lam 1*gap v (a 1) (q 1))+
          lam 1*(lam 0*gap v (a 0) (q 0))*s 2+
          lam 0*(lam 1*gap v (a 1) (q 1))*s 2+
          lam 0*lam 1*(s 1*s 2+s 0*s 2-s 0*s 1) := by
        linear_combination lam 0*lam 1*hdet
      _ = P := by
        rw [hdiag0, hdiag1]
        dsimp [P]
        linear_combination
          (lam 2*s 0*s 1+lam 1*s 0*s 2+lam 0*s 1*s 2)*hsum'
  have hl0 := hlam 0
  have hl1 := hlam 1
  have hl2 := hlam 2
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  have hP : 0 < P := by dsimp [P]; positivity
  have hcoef : 0 < 4*lam 0*lam 1*cross (vsub (a 0) v) (vsub (a 1) v) := by
    positivity
  by_contra hnot
  have hn := mul_nonpos_of_nonneg_of_nonpos hcoef.le (le_of_not_gt hnot)
  rw [hpoly] at hn
  exact not_le_of_gt hP hn

/-- Positive barycentric coordinates supplied by the actual three positive
edge determinants. -/
theorem positive_barycentric_of_cross {a b c v : Point}
    (hab : 0 < cross (vsub a v) (vsub b v))
    (hbc : 0 < cross (vsub b v) (vsub c v))
    (hca : 0 < cross (vsub c v) (vsub a v)) :
    ∃ lam : Fin 3 → ℝ, (∀ i, 0 < lam i) ∧ (∑ i, lam i) = 1 ∧
      (∑ i, lam i*(![a,b,c] i).1) = v.1 ∧
      (∑ i, lam i*(![a,b,c] i).2) = v.2 := by
  have harea : 0 < orient a b c := by
    have hid : orient a b c = cross (vsub a v) (vsub b v)+
        cross (vsub b v) (vsub c v)+cross (vsub c v) (vsub a v) := by
      dsimp [orient, cross, vsub]
      ring
    rw [hid]
    linarith
  let lam : Fin 3 → ℝ :=
    ![orient b c v/orient a b c, orient c a v/orient a b c, orient a b v/orient a b c]
  have hcyc (p q : Point) : orient p q v = cross (vsub p v) (vsub q v) := by
    dsimp [orient, cross, vsub]
    ring
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [lam, hcyc] using div_pos hbc harea
    · simpa [lam, hcyc] using div_pos hca harea
    · simpa [lam, hcyc] using div_pos hab harea
  · simp [lam, Fin.sum_univ_succ]
    rw [← add_div, ← add_div, ← add_assoc, orient_sum]
    exact div_self harea.ne'
  · simp [lam, Fin.sum_univ_succ]
    field_simp [harea.ne']
    dsimp [orient, cross, vsub]
    ring
  · simp [lam, Fin.sum_univ_succ]
    field_simp [harea.ne']
    dsimp [orient, cross, vsub]
    ring

/-- Compactness of the actual closed barycentric triangle. -/
theorem triangle_isCompact (a b c : Point) : IsCompact {p : Point | InTriangle a b c p} := by
  let T : Set Point := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
    {z : Point | z.1+z.2 ≤ 1}
  let f : Point → Point := fun z =>
    (z.1*a.1+z.2*b.1+(1-z.1-z.2)*c.1,
      z.1*a.2+z.2*b.2+(1-z.1-z.2)*c.2)
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have he : f '' T = {p : Point | InTriangle a b c p} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨![z.1,z.2,1-z.1-z.2], ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp
        · exact hz.1.1.1
        · exact hz.1.2.1
        · have hzsum : z.1 + z.2 ≤ 1 := hz.2
          linarith
      · simp [Fin.sum_univ_succ]
      · simp [f, Fin.sum_univ_succ]; ring
      · simp [f, Fin.sum_univ_succ]; ring
    · rintro ⟨w, hw, hs, hx, hy⟩
      have h0 := hw 0
      have h1 := hw 1
      have h2 := hw 2
      simp [Fin.sum_univ_succ] at hs hx hy
      refine ⟨(w 0,w 1), ?_, ?_⟩
      · refine ⟨⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩, ?_⟩
        change w 0 + w 1 ≤ 1
        linarith
      · apply Prod.ext <;> dsimp [f]
        · linear_combination hx-c.1*hs
        · linear_combination hy-c.2*hs
  rw [← he]
  exact hT.image hf

/-- A frontier point of a positively oriented triangle belongs to one of
its three actual closed segments. -/
theorem triangle_frontier_edge {a b c p : Point}
    (harea : 0 < orient a b c) (hp : p ∈ frontier {x : Point | InTriangle a b c x}) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t a b) ∨
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t b c) ∨
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t c a) := by
  have hpK : InTriangle a b c p := by
    have hc := hp.1
    rwa [(triangle_isCompact a b c).isClosed.closure_eq] at hc
  have hplanes := (DiskCovering.Geometry.Rod.InTriangle.halfplanes (hp := hpK)) harea
  have hzero : orient a b p = 0 ∨ orient b c p = 0 ∨ orient c a p = 0 := by
    by_contra hz
    have h1 : 0 < orient a b p := lt_of_le_of_ne hplanes.1
      (fun he => hz (Or.inl he.symm))
    have h2 : 0 < orient b c p := lt_of_le_of_ne hplanes.2.1
      (fun he => hz (Or.inr (Or.inl he.symm)))
    have h3 : 0 < orient c a p := lt_of_le_of_ne hplanes.2.2
      (fun he => hz (Or.inr (Or.inr he.symm)))
    let U : Set Point := {x | 0 < orient a b x} ∩
      {x | 0 < orient b c x} ∩ {x | 0 < orient c a x}
    have hU : IsOpen U := by
      exact ((isOpen_lt continuous_const (by fun_prop [orient, cross, vsub])).inter
        (isOpen_lt continuous_const (by fun_prop [orient, cross, vsub]))).inter
        (isOpen_lt continuous_const (by fun_prop [orient, cross, vsub]))
    have hpU : p ∈ U := ⟨⟨h1,h2⟩,h3⟩
    have hsub : U ⊆ {x : Point | InTriangle a b c x} := by
      intro x hx
      exact triangle_of_halfplanes harea hx.1.1.le hx.1.2.le hx.2.le
    exact hp.2 (mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (hU.mem_nhds hpU) hsub))
  obtain ⟨w, hw, hs, hx, hy⟩ := hpK
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp [Fin.sum_univ_succ] at hs hx hy
  have hAB : orient a b p = w 2*orient a b c := by
    dsimp [orient, cross, vsub]
    linear_combination -(b.1-a.1)*hy+(b.2-a.2)*hx-
      ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*hs
  have hBC : orient b c p = w 0*orient a b c := by
    dsimp [orient, cross, vsub]
    linear_combination -(c.1-b.1)*hy+(c.2-b.2)*hx-
      ((c.2-b.2)*b.1-(c.1-b.1)*b.2)*hs
  have hCA : orient c a p = w 1*orient a b c := by
    dsimp [orient, cross, vsub]
    linear_combination -(a.1-c.1)*hy+(a.2-c.2)*hx-
      ((a.2-c.2)*c.1-(a.1-c.1)*c.2)*hs
  rcases hzero with hzero | hzero | hzero
  · have hw2 : w 2 = 0 := (mul_eq_zero.mp (hAB.symm.trans hzero)).resolve_right harea.ne'
    left
    refine ⟨w 0, h0, by linarith, ?_⟩
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx+b.1*hs+(c.1-b.1)*hw2
    · linear_combination -hy+b.2*hs+(c.2-b.2)*hw2
  · have hw0 : w 0 = 0 := (mul_eq_zero.mp (hBC.symm.trans hzero)).resolve_right harea.ne'
    right
    left
    refine ⟨w 1, h1, by linarith, ?_⟩
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx+c.1*hs+(a.1-c.1)*hw0
    · linear_combination -hy+c.2*hs+(a.2-c.2)*hw0
  · have hw1 : w 1 = 0 := (mul_eq_zero.mp (hCA.symm.trans hzero)).resolve_right harea.ne'
    right
    right
    refine ⟨w 2, h2, by linarith, ?_⟩
    apply Prod.ext <;> dsimp [blend]
    · linear_combination -hx+a.1*hs+(b.1-a.1)*hw1
    · linear_combination -hy+a.2*hs+(b.2-a.2)*hw1

/-- Pairwise edge witnesses and a real common disk point cover the entire
actual witness triangle. -/
theorem witness_triangle_covered {a b c qBC qCA qAB u : Point} {r : ℝ}
    (harea : 0 < orient qBC qCA qAB)
    (huA : sqDist u a ≤ r^2) (huB : sqDist u b ≤ r^2) (huC : sqDist u c ≤ r^2)
    (hBCb : sqDist qBC b ≤ r^2) (hBCc : sqDist qBC c ≤ r^2)
    (hCAc : sqDist qCA c ≤ r^2) (hCAa : sqDist qCA a ≤ r^2)
    (hABa : sqDist qAB a ≤ r^2) (hABb : sqDist qAB b ≤ r^2)
    {x : Point} (hx : InTriangle qBC qCA qAB x) :
    sqDist x a ≤ r^2 ∨ sqDist x b ≤ r^2 ∨ sqDist x c ≤ r^2 := by
  have hcover := CentralPatch.StarBoundaryCover.disks_cover_compact (triangle_isCompact qBC qCA qAB)
    (![a,b,c] : Fin 3 → Point) (fun _ => r) u (fun i => by
      fin_cases i <;> assumption)
  have hfrontier : ∀ y ∈ frontier {p : Point | InTriangle qBC qCA qAB p},
      ∃ i : Fin 3, sqDist y (![a,b,c] i) ≤ r^2 := by
    intro y hy
    rcases triangle_frontier_edge harea hy with ⟨t, ht, ht1, rfl⟩ |
        ⟨t, ht, ht1, rfl⟩ | ⟨t, ht, ht1, rfl⟩
    · exact ⟨2, CentralPatch.StarBoundaryCover.disk_blend ht ht1 hBCc hCAc⟩
    · exact ⟨0, CentralPatch.StarBoundaryCover.disk_blend ht ht1 hCAa hABa⟩
    · exact ⟨1, CentralPatch.StarBoundaryCover.disk_blend ht ht1 hABb hBCb⟩
  obtain ⟨i, hi⟩ := hcover hfrontier x hx
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

end
end DiskCovering.Geometry.Rod.TriangleWitnessContainment
