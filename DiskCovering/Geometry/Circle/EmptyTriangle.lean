module

public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.UnitDiskVoronoi.Voronoi

@[expose] public section

/-!
# A polynomial three-cap theorem for actual empty-circle edges

No angle, inverse trigonometric function, winding number or abstract
triangulation is assumed. All three edge witnesses belong to the SAME
finite family of centers. A strict interior site forces the original
triangle's circumradius below the common radius bound.

The proof uses the orthocenter `a+b+c-2*o`. Under the contrary radius
inequality it belongs strictly to all three actual empty witness disks.
An orthocenter fan then contradicts the presence of the actual inner site.
-/
namespace DiskCovering.Geometry.Circle.EmptyTriangle
open DiskCovering.Geometry.Rod (orient orient_cyclic triangle_insert triangle_of_halfplanes)
open DiskCovering.Geometry.Basic (InTriangle PerturbationCurve circumcenter common_witness_covers cross dot vsub weighted_sqDist_identity)

open scoped BigOperators
noncomputable section

/-- A common, genuinely empty nearest-site witness, with the original
radius bound. This is a geometric hypothesis, NOT a discrete certificate. -/
structure PairWitness {n : ℕ} (c : Fin n → Point) (i j : Fin n) (r : ℝ) where
  point : Point
  equal : sqDist point (c i) = sqDist point (c j)
  nearest : ∀ k, sqDist point (c i) ≤ sqDist point (c k)
  bound : sqDist point (c i) ≤ r ^ 2

/-- The orthocenter written solely in terms of the supplied circumcenter. -/
def orthocenter (a b c o : Point) : Point :=
  (a.1 + b.1 + c.1 - 2 * o.1, a.2 + b.2 + c.2 - 2 * o.2)

@[simp] theorem orthocenter_cycle (a b c o : Point) :
    orthocenter b c a o = orthocenter a b c o := by
  ext <;> dsimp [orthocenter] <;> ring

/-- Radius comparison on a perpendicular bisector, without square roots. -/
theorem radius_identity {a b o w : Point}
    (ho : sqDist o a = sqDist o b) (hw : sqDist w a = sqDist w b) :
    sqDist a b * (sqDist w a - sqDist o a) =
      (orient a b w) ^ 2 - (orient a b o) ^ 2 := by
  have h :
      4 * (sqDist a b * (sqDist w a - sqDist o a) -
        (orient a b w) ^ 2 + (orient a b o) ^ 2) =
      ((sqDist w a - sqDist w b) - (sqDist o a - sqDist o b)) *
      (2 * sqDist a b + (sqDist w a - sqDist w b) +
        (sqDist o a - sqDist o b)) := by
    dsimp [sqDist, orient, cross, vsub]
    ring
  rw [ho, hw] at h ⊢
  nlinarith only [h]

/-- The distance gap to the third vertex is affine along the bisector. -/
theorem third_gap_identity {a b c o w : Point}
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c)
    (hw : sqDist w a = sqDist w b) :
    sqDist a b * (sqDist w c - sqDist w a) =
      2 * orient a b c * (orient a b o - orient a b w) := by
  have h :
      sqDist a b * (sqDist w c - sqDist w a) -
        2 * orient a b c * (orient a b o - orient a b w) =
      ((sqDist o a - sqDist o b) - (sqDist w a - sqDist w b)) *
        dot (vsub b a) (vsub c a) -
      sqDist a b * (sqDist o a - sqDist o c) := by
    dsimp [sqDist, orient, cross, vsub, dot]
    ring
  rw [← hoab, ← hoac, ← hw] at h
  nlinarith only [h]

/-- Positivity of a circumcenter side is equivalent to the corresponding
opposite angle being acute; the statement itself is polynomial. -/
theorem side_dot_identity {a b c o : Point}
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c) :
    2 * orient a b c * orient a b o =
      sqDist a b * dot (vsub a c) (vsub b c) := by
  have h :
      2 * orient a b c * orient a b o -
        sqDist a b * dot (vsub a c) (vsub b c) =
      sqDist a b * (sqDist o a - sqDist o c) -
        dot (vsub b a) (vsub c a) * (sqDist o a - sqDist o b) := by
    dsimp [sqDist, orient, cross, vsub, dot]
    ring
  rw [← hoab, ← hoac] at h
  nlinarith only [h]

/-- The two adjacent angle dot products locate the orthocenter on this side. -/
theorem orthocenter_side_identity {a b c o : Point}
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c) :
    orient a b c * orient a b (orthocenter a b c o) =
      dot (vsub b a) (vsub c a) * dot (vsub a b) (vsub c b) := by
  have h :
      orient a b c * orient a b (orthocenter a b c o) -
        dot (vsub b a) (vsub c a) * dot (vsub a b) (vsub c b) =
      -sqDist a b * (sqDist o a - sqDist o c) +
        dot (vsub b a) (vsub c a) * (sqDist o a - sqDist o b) := by
    dsimp [sqDist, orient, cross, vsub, dot, orthocenter]
    ring
  rw [← hoab, ← hoac] at h
  nlinarith only [h]

/-- Reflecting the circumcenter in the side sends its circle through the
orthocenter. The following identity is its radius-free form. -/
theorem orthocenter_gap_identity {a b c o w : Point}
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c)
    (hw : sqDist w a = sqDist w b) :
    sqDist a b * (sqDist w (orthocenter a b c o) - sqDist w a) =
      -2 * orient a b (orthocenter a b c o) *
        (orient a b o + orient a b w) := by
  have h :
      sqDist a b * (sqDist w (orthocenter a b c o) - sqDist w a) +
        2 * orient a b (orthocenter a b c o) *
          (orient a b o + orient a b w) =
      sqDist a b * ((sqDist o a - sqDist o b) -
        (sqDist o a - sqDist o c)) -
      ((sqDist w a - sqDist w b) + (sqDist o a - sqDist o b)) *
        dot (vsub b a) (vsub (orthocenter a b c o) a) := by
    dsimp [sqDist, orient, cross, vsub, dot, orthocenter]
    ring
  rw [← hoab, ← hoac, ← hw] at h
  nlinarith only [h]

private theorem positive_right {x y : ℝ} (hx : 0 < x) (hxy : 0 < x*y) : 0 < y := by
  by_contra hy
  have hn := mul_nonpos_of_nonneg_of_nonpos hx.le (le_of_not_gt hy)
  linarith

private theorem negative_right {x y : ℝ} (hx : 0 < x) (hxy : x*y < 0) : y < 0 := by
  by_contra hy
  have hn := mul_nonneg hx.le (le_of_not_gt hy)
  linarith

private theorem sqDist_pos_of_orientation {a b c : Point}
    (h : 0 < orient a b c) : 0 < sqDist a b := by
  have hn : 0 ≤ sqDist a b := by dsimp [sqDist]; positivity
  by_contra hn'
  have hz : sqDist a b = 0 := le_antisymm (le_of_not_gt hn') hn
  have hx : a.1 = b.1 := by
    dsimp [sqDist] at hz
    nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  have hy : a.2 = b.2 := by
    dsimp [sqDist] at hz
    nlinarith [sq_nonneg (a.1-b.1),sq_nonneg (a.2-b.2)]
  have he : a = b := Prod.ext hx hy
  subst b
  simp [orient,cross,vsub] at h

/-- A short actual witness forces the circumcenter strictly onto the
third-vertex side if the circumradius were too large. -/
theorem side_positive_of_short {a b c o w : Point} {r : ℝ}
    (ha : 0 < orient a b c)
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c)
    (hw : sqDist w a = sqDist w b)
    (hthird : sqDist w a ≤ sqDist w c)
    (hshort : sqDist w a ≤ r ^ 2) (hlarge : r ^ 2 < sqDist o a) :
    0 < orient a b o ∧ 0 < orient a b o + orient a b w := by
  have hL := sqDist_pos_of_orientation ha
  have hid := radius_identity hoab hw
  have hneg := mul_neg_of_pos_of_neg hL (sub_neg.mpr (hshort.trans_lt hlarge))
  have hsq : (orient a b w)^2 < (orient a b o)^2 := by
    nlinarith only [hid,hneg]
  have hgap := third_gap_identity hoab hoac hw
  have hnon := mul_nonneg hL.le (sub_nonneg.mpr hthird)
  have hd : 0 ≤ orient a b o - orient a b w := by
    by_contra hh
    have ht := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) ha)
      (lt_of_not_ge hh)
    linarith only [hgap,hnon,ht]
  have ho : 0 < orient a b o := by
    by_contra hh
    have ho0 : orient a b o ≤ 0 := le_of_not_gt hh
    have hp := mul_nonneg (show 0 ≤ orient a b o-orient a b w by exact hd)
      (show 0 ≤ -(orient a b o+orient a b w) by linarith)
    nlinarith only [hsq,hp]
  have hs : 0 < orient a b o + orient a b w := by
    by_contra hh
    have hp := mul_nonneg (show 0 ≤ -(orient a b o+orient a b w) by linarith)
      (show 0 ≤ orient a b o-orient a b w by exact hd)
    nlinarith only [hsq,hp]
  exact ⟨ho,hs⟩

private theorem strict_disk_of_triangle {a b h z w : Point} {s : ℝ}
    (_harea : 0 < orient a b h) (hzarea : 0 < orient a b z)
    (hz : InTriangle h a b z)
    (hH : sqDist w h < s) (ha : sqDist w a = s) (hb : sqDist w b = s) :
    sqDist w z < s := by
  obtain ⟨u,hu,hs,hx,hy⟩ := hz
  have hmass : u 0+(u 1+u 2)=1 := by simpa [Fin.sum_univ_succ] using hs
  have hzx : u 0*h.1+(u 1*a.1+u 2*b.1)=z.1 := by
    simpa [Fin.sum_univ_succ] using hx
  have hzy : u 0*h.2+(u 1*a.2+u 2*b.2)=z.2 := by
    simpa [Fin.sum_univ_succ] using hy
  have hside : orient a b z = u 0 * orient a b h := by
    dsimp [orient,cross,vsub]
    linear_combination -(b.1-a.1)*hzy+(b.2-a.2)*hzx-
      ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*hmass
  have hu0 : 0 < u 0 := by
    by_contra hh
    have he : u 0=0 := le_antisymm (le_of_not_gt hh) (hu 0)
    rw [he,zero_mul] at hside
    linarith
  have hnon : 0 ≤ ∑ i, u i*sqDist z (![h,a,b] i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hu i) (by dsimp [sqDist]; positivity)
  have hstrict := mul_lt_mul_of_pos_left hH hu0
  have hweight : u 0*sqDist w h+(u 1*sqDist w a+u 2*sqDist w b) < s := by
    rw [ha,hb]
    nlinarith only [hstrict,congrArg (fun x : ℝ => x*s) hmass]
  -- Keeping the finite sum here avoids assigning independent locations to
  -- repeated site labels.
  have hweight' : (∑ i, u i*sqDist w (![h,a,b] i)) < s := by
    simpa [Fin.sum_univ_succ] using hweight
  have hid' := weighted_sqDist_identity Finset.univ u ![h,a,b] w z hs hx hy
  have hzw : sqDist z w=sqDist w z := by dsimp [sqDist]; ring
  rw [hzw] at hid'
  linarith only [hid',hnon,hweight']

/-- The polynomial three-cap theorem. The interior site and every empty
edge are taken from the same center family. -/
theorem circumradius_le {n : ℕ} {v : Fin n → Point} {i j k z : Fin n} {r : ℝ}
    (habc : 0 < orient (v i) (v j) (v k))
    (hzab : 0 < orient (v i) (v j) (v z))
    (hzbc : 0 < orient (v j) (v k) (v z))
    (hzca : 0 < orient (v k) (v i) (v z))
    (Wab : PairWitness v i j r) (Wbc : PairWitness v j k r)
    (Wca : PairWitness v k i r) :
    sqDist (circumcenter (v i) (v j) (v k)) (v i) ≤ r ^ 2 := by
  let a := v i
  let b := v j
  let c := v k
  let o := circumcenter a b c
  let H := orthocenter a b c o
  have hnon : cross (vsub b a) (vsub c a) ≠ 0 := habc.ne'
  have he := Basic.PerturbationCurve.circum_equidistant a b c hnon
  have eab : sqDist o a = sqDist o b := he.1
  have eac : sqDist o a = sqDist o c := he.2
  have ebc : sqDist o b = sqDist o c := eab.symm.trans eac
  have cyc1 : orient b c a=orient a b c := (orient_cyclic a b c).symm
  have cyc2 : orient c a b=orient a b c :=
    (orient_cyclic b c a).symm.trans cyc1
  have hbc : 0 < orient b c a := by rw [cyc1]; exact habc
  have hca : 0 < orient c a b := by rw [cyc2]; exact habc
  by_contra hn
  have hlarge : r^2 < sqDist o a := lt_of_not_ge hn
  have sab := side_positive_of_short habc eab eac Wab.equal
    (Wab.nearest k) Wab.bound hlarge
  have sbc := side_positive_of_short hbc ebc eab.symm Wbc.equal
    (Wbc.nearest i) Wbc.bound (by simpa only [eab] using hlarge)
  have sca := side_positive_of_short hca eac.symm ebc.symm Wca.equal
    (Wca.nearest j) Wca.bound (by simpa only [eac] using hlarge)
  have dotC : 0 < dot (vsub a c) (vsub b c) := by
    have hh := side_dot_identity eab eac
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) habc) sab.1
    rw [hh] at hp
    exact positive_right (sqDist_pos_of_orientation habc) hp
  have dotA : 0 < dot (vsub b a) (vsub c a) := by
    have hh := side_dot_identity ebc eab.symm
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hbc) sbc.1
    rw [hh] at hp
    exact positive_right (sqDist_pos_of_orientation hbc) hp
  have dotB : 0 < dot (vsub c b) (vsub a b) := by
    have hh := side_dot_identity eac.symm ebc.symm
    have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hca) sca.1
    rw [hh] at hp
    exact positive_right (sqDist_pos_of_orientation hca) hp
  have dot_symm (x y : Point) : dot x y = dot y x := by dsimp [dot]; ring
  have hHab : 0 < orient a b H := by
    have hh := orthocenter_side_identity eab eac
    have hp := mul_pos dotA (by simpa only [dot_symm] using dotB)
    rw [← hh] at hp
    exact positive_right habc hp
  have hHbc : 0 < orient b c H := by
    have hh := orthocenter_side_identity ebc eab.symm
    have hp := mul_pos dotB ((dot_symm (vsub a c) (vsub b c)) ▸ dotC)
    rw [← hh] at hp
    have hh' : 0 < orient b c (orthocenter b c a o) :=
      positive_right hbc hp
    simpa only [orthocenter_cycle] using hh'
  have hHca : 0 < orient c a H := by
    have hh := orthocenter_side_identity eac.symm ebc.symm
    have hp := mul_pos dotC ((dot_symm (vsub b a) (vsub c a)) ▸ dotA)
    rw [← hh] at hp
    have hh' : 0 < orient c a (orthocenter c a b o) :=
      positive_right hca hp
    have heH : orthocenter c a b o=H := by
      dsimp [H,orthocenter]; ext <;> dsimp <;> ring
    simpa only [heH] using hh'
  have inside_ab : sqDist Wab.point H < sqDist Wab.point a := by
    have hh := orthocenter_gap_identity eab eac Wab.equal
    have hp : -2 * orient a b H * (orient a b o+orient a b Wab.point) < 0 := by
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hHab) sab.2
    have hprod : sqDist a b * (sqDist Wab.point H-sqDist Wab.point a) < 0 := by
      rw [hh]
      exact hp
    exact sub_neg.mp (negative_right (sqDist_pos_of_orientation habc) hprod)
  have inside_bc : sqDist Wbc.point H < sqDist Wbc.point b := by
    have hh := orthocenter_gap_identity ebc eab.symm Wbc.equal
    simp only [orthocenter_cycle] at hh
    have hp : -2 * orient b c H * (orient b c o+orient b c Wbc.point) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hHbc) sbc.2
    have hprod : sqDist b c * (sqDist Wbc.point H-sqDist Wbc.point b) < 0 := by
      rw [hh]
      exact hp
    exact sub_neg.mp (negative_right (sqDist_pos_of_orientation hbc) hprod)
  have inside_ca : sqDist Wca.point H < sqDist Wca.point c := by
    have hh := orthocenter_gap_identity eac.symm ebc.symm Wca.equal
    have heH : orthocenter c a b o=H := by dsimp [H,orthocenter]; ext <;> dsimp <;> ring
    rw [heH] at hh
    have hp : -2 * orient c a H * (orient c a o+orient c a Wca.point) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hHca) sca.2
    have hprod : sqDist c a * (sqDist Wca.point H-sqDist Wca.point c) < 0 := by
      simpa only [hh] using hp
    exact sub_neg.mp (negative_right (sqDist_pos_of_orientation hca) hprod)
  have hzT : InTriangle a b c (v z) := triangle_of_halfplanes habc hzab.le hzbc.le hzca.le
  rcases triangle_insert habc hHab hHbc hHca hzT with hz | hz | hz
  · exact (not_lt_of_ge (Wab.nearest z))
      (strict_disk_of_triangle hHab hzab hz inside_ab rfl Wab.equal.symm)
  · exact (not_lt_of_ge (Wbc.nearest z))
      (strict_disk_of_triangle hHbc hzbc hz inside_bc rfl Wbc.equal.symm)
  · exact (not_lt_of_ge (Wca.nearest z))
      (strict_disk_of_triangle hHca hzca hz inside_ca rfl Wca.equal.symm)

/-- A triangle with small circumradius is covered by its ORIGINAL three
vertex disks. The witness selected below is an actual original vertex. -/
theorem covered_of_circumradius {a b c o p : Point} {r : ℝ}
    (eab : sqDist o a = sqDist o b) (eac : sqDist o a = sqDist o c)
    (hR : sqDist o a ≤ r^2) (hp : InTriangle a b c p) :
    sqDist p a ≤ r^2 ∨ sqDist p b ≤ r^2 ∨ sqDist p c ≤ r^2 := by
  obtain ⟨u,hu,hs,hx,hy⟩ := hp
  obtain ⟨i,_,hi⟩ := common_witness_covers Finset.univ u ![a,b,c] o p r
    (fun i _ => hu i) hs hx hy (by
      intro i _
      fin_cases i
      · exact hR
      · change sqDist o b ≤ r^2
        exact eab ▸ hR
      · change sqDist o c ≤ r^2
        exact eac ▸ hR)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)





end
end DiskCovering.Geometry.Circle.EmptyTriangle
