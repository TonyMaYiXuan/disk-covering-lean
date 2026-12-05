module

public import DiskCovering.Geometry.Circle.EmptyQuadrilateral
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-!
A genuine embedded four-cycle has an internal diagonal.  This is a small
algebraic statement, including concave quadrilaterals.  There is no convexity
assumption and no winding-number oracle.  Alternating orientation signs would
make one pair of disjoint actual edges cross in their strict interiors.
-/
namespace DiskCovering.QuadrilateralOrientation
noncomputable section

private theorem straddle_parameter {u v : ℝ} (h : u*v<0) :
    u-v≠0 ∧ 0< -v/(u-v) ∧ -v/(u-v)<1 := by
  have hu : u≠0 := by intro he; rw [he,zero_mul] at h; exact (lt_irrefl 0 h)
  have hv : v≠0 := by intro he; rw [he,mul_zero] at h; exact (lt_irrefl 0 h)
  by_cases hp : 0<u
  · have hn : v<0 := by
      by_contra hn
      have hm := mul_nonneg hp.le (le_of_not_gt hn)
      linarith
    have hd : 0<u-v := by linarith
    refine ⟨ne_of_gt hd,div_pos (neg_pos.mpr hn) hd,?_⟩
    apply (div_lt_iff₀ hd).mpr
    linarith
  · have hn : u<0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hvp : 0<v := by
      by_contra hh
      have hm := mul_nonneg_of_nonpos_of_nonpos hn.le (le_of_not_gt hh)
      linarith
    have hd : 0<v-u := by linarith
    have hd' : u-v≠0 := by linarith
    have he : -v/(u-v)=v/(v-u) := by field_simp; ring
    refine ⟨hd',?_,?_⟩ <;> rw [he]
    · exact div_pos hvp hd
    · apply (div_lt_iff₀ hd).mpr
      linarith

/-- Strict opposite-side tests produce one common point in both open segments.
The parameters use the repository convention `blend t a b = t*a+(1-t)*b`. -/
theorem proper_crossing {a b c d : Point}
    (hab : orient a b c*orient a b d<0)
    (hcd : orient c d a*orient c d b<0) :
    ∃ s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s a b=blend t c d := by
  have hs := straddle_parameter hcd
  have ht := straddle_parameter hab
  refine ⟨-orient c d b/(orient c d a-orient c d b),
    -orient a b d/(orient a b c-orient a b d),hs.2.1,hs.2.2,ht.2.1,ht.2.2,?_⟩
  apply Prod.ext <;> dsimp [blend,vadd,vsmul]
  · field_simp [hs.1,ht.1]
    dsimp [orient,cross,vsub]
    ring
  · field_simp [hs.1,ht.1]
    dsimp [orient,cross,vsub]
    ring

/-- Four possibilities, retaining actual labels.  The first two use diagonal
ac; the last two use diagonal bd.  Every branch orients both triangles
positively, so the existing fill-and-screen theorem applies verbatim. -/
def PositiveFrame (a b c d : Point) : Prop :=
  (0<orient a b c ∧ 0<orient a c d) ∨
  (0<orient a d c ∧ 0<orient a c b) ∨
  (0<orient b c d ∧ 0<orient b d a) ∨
  (0<orient b a d ∧ 0<orient b d c)

theorem positiveFrame_of_noncrossing {a b c d : Point}
    (ha : orient a b c≠0) (hb : orient b c d≠0)
    (hc : orient c d a≠0) (hd : orient d a b≠0)
    (habcd : ¬∃s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s a b=blend t c d)
    (hbcda : ¬∃s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s b c=blend t d a) :
    PositiveFrame a b c d := by
  have hca : orient a c d=orient c d a := orient_cyclic a c d
  have hdb : orient b d a=orient d a b := orient_cyclic b d a
  have hadc : orient a d c= -orient c d a := by dsimp [orient,cross,vsub]; ring
  have hacb : orient a c b= -orient a b c := by dsimp [orient,cross,vsub]; ring
  have hbad : orient b a d= -orient d a b := by dsimp [orient,cross,vsub]; ring
  have hbdc : orient b d c= -orient b c d := by dsimp [orient,cross,vsub]; ring
  have habd : orient a b d=orient d a b := (orient_cyclic a b d).trans hdb
  have hcdb : orient c d b=orient b c d := (orient_cyclic b c d).symm
  have hbca : orient b c a=orient a b c := by rw [← orient_cyclic]
  have hdac : orient d a c=orient c d a := (orient_cyclic d a c).trans hca
  unfold PositiveFrame
  rw [hca,hdb,hadc,hacb,hbad,hbdc]
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc <;>
    rcases lt_or_gt_of_ne hd with hd | hd
  all_goals first
    | exact Or.inl ⟨ha,hc⟩
    | exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hb,hd⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
    | exact False.elim (habcd (proper_crossing
        (by rw [habd]; exact mul_neg_of_neg_of_pos ha hd)
        (by rw [hcdb]; exact mul_neg_of_pos_of_neg hc hb)))
    | exact False.elim (habcd (proper_crossing
        (by rw [habd]; exact mul_neg_of_pos_of_neg ha hd)
        (by rw [hcdb]; exact mul_neg_of_neg_of_pos hc hb)))
    | exact False.elim (hbcda (proper_crossing
        (by rw [hbca]; exact mul_neg_of_neg_of_pos hb ha)
        (by rw [hdac]; exact mul_neg_of_pos_of_neg hd hc)))
    | exact False.elim (hbcda (proper_crossing
        (by rw [hbca]; exact mul_neg_of_pos_of_neg hb ha)
        (by rw [hdac]; exact mul_neg_of_neg_of_pos hd hc)))


end
end DiskCovering.QuadrilateralOrientation
