module

public import DiskCovering.N22.Lower.Classification.FaceSides
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking

@[expose] public section

/-!
Angular packing at one actual site, for arbitrary distinct incident faces.
The difference of two actual Voronoi witnesses separates the two open
cones.  If a direction belonged to both, all nearest-site inequalities used
in its two positive combinations would be equalities.  Trivalence would
then identify the faces.  Thus no abstract embedding or angle-budget
assumption is needed.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (dot vadd vsmul vsub)

open Geometry.UnitDiskVoronoi Geometry.Basic.VectorAngle Geometry.FiniteComplex.FiniteSectorPacking
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem actual_triangle_distinct (f : D.Face) {x a b : Fin D.m}
    (hf : f.val={x,a,b}) : x≠a ∧ x≠b ∧ a≠b := by
  have hc := f.card
  rw [hf] at hc
  by_cases hxa : x=a
  · subst a
    by_cases hxb : x=b <;> simp [hxb] at hc
  by_cases hxb : x=b
  · subst b
    simp [hxa,Ne.symm hxa] at hc
  by_cases hab : a=b
  · subst b
    simp [hxa] at hc
  exact ⟨hxa,hxb,hab⟩

private theorem witness_gap_identity (f g : D.Face) (x j : Fin D.m) :
    2*dot (vsub (D.witness g) (D.witness f)) (vsub (D.center j) (D.center x)) =
      (sqDist (D.witness f) (D.center j)-sqDist (D.witness f) (D.center x))-
      (sqDist (D.witness g) (D.center j)-sqDist (D.witness g) (D.center x)) := by
  dsimp [dot,vsub,sqDist]
  ring

theorem actual_face_cones_disjoint (f g : D.Face) (hfg : f≠g)
    (x a b c d : Fin D.m)
    (hf : f.val={x,a,b}) (hg : g.val={x,c,d}) (w : Point)
    (hwf : PositiveCone (vsub (D.center a) (D.center x))
      (vsub (D.center b) (D.center x)) w)
    (hwg : PositiveCone (vsub (D.center c) (D.center x))
      (vsub (D.center d) (D.center x)) w) : False := by
  obtain ⟨s,t,hs,ht,hwf⟩ := hwf
  obtain ⟨u,v,hu,hv,hwg⟩ := hwg
  let δ := vsub (D.witness g) (D.witness f)
  have hfx : x∈f.val := by rw [hf]; simp
  have hfa : a∈f.val := by rw [hf]; simp
  have hfb : b∈f.val := by rw [hf]; simp
  have hgx : x∈g.val := by rw [hg]; simp
  have hgc : c∈g.val := by rw [hg]; simp
  have hgd : d∈g.val := by rw [hg]; simp
  have hfside (j : Fin D.m) (hj : j∈f.val) :
      dot δ (vsub (D.center j) (D.center x)) ≤ 0 := by
    have hid := D.witness_gap_identity f g x j
    have hsame := D.witness_equal_distance f hj hfx
    have hnear := D.witness_empty_circle g hgx j
    change 2*dot δ (vsub (D.center j) (D.center x))=_ at hid
    linarith
  have hgside (j : Fin D.m) (hj : j∈g.val) :
      0 ≤ dot δ (vsub (D.center j) (D.center x)) := by
    have hid := D.witness_gap_identity f g x j
    have hsame := D.witness_equal_distance g hj hgx
    have hnear := D.witness_empty_circle f hfx j
    change 2*dot δ (vsub (D.center j) (D.center x))=_ at hid
    linarith
  have hflinear : dot δ w =
      s*dot δ (vsub (D.center a) (D.center x))+
      t*dot δ (vsub (D.center b) (D.center x)) := by
    rw [hwf]
    dsimp [dot,vadd,vsmul]
    ring
  have hglinear : dot δ w =
      u*dot δ (vsub (D.center c) (D.center x))+
      v*dot δ (vsub (D.center d) (D.center x)) := by
    rw [hwg]
    dsimp [dot,vadd,vsmul]
    ring
  have hlow : 0 ≤ dot δ w := by
    rw [hglinear]
    exact add_nonneg (mul_nonneg hu.le (hgside c hgc))
      (mul_nonneg hv.le (hgside d hgd))
  have ha0 : dot δ (vsub (D.center a) (D.center x))=0 := by
    have ha := hfside a hfa
    have hb := mul_nonpos_of_nonneg_of_nonpos ht.le (hfside b hfb)
    nlinarith
  have hb0 : dot δ (vsub (D.center b) (D.center x))=0 := by
    have hb := hfside b hfb
    have ha := mul_nonpos_of_nonneg_of_nonpos hs.le (hfside a hfa)
    nlinarith
  have htransport (j : Fin D.m) (hj : j∈f.val)
      (hj0 : dot δ (vsub (D.center j) (D.center x))=0) : j∈g.val := by
    have hid := D.witness_gap_identity f g x j
    have hsame := D.witness_equal_distance f hj hfx
    have heq : sqDist (D.witness g) (D.center x)=
        sqDist (D.witness g) (D.center j) := by
      change 2*dot δ (vsub (D.center j) (D.center x))=_ at hid
      rw [hj0] at hid
      linarith
    exact (D.witness_owners_iff g j).mp
      (voronoi_owner_of_equal_distance (D.witness_nearest g hgx) heq)
  have hdist := D.actual_triangle_distinct f hf
  have hgeq := g.eq_three_members hdist.1 hdist.2.1 hdist.2.2
    hgx (htransport a hfa ha0) (htransport b hfb hb0)
  exact hfg (Subtype.ext (hf.trans hgeq.symm))

/-- Any injective family of actual incident faces has total central angle
at most one turn.  The two opposite labels may be supplied in either order.
-/
theorem actual_face_angles_sum_le_two_pi {q : ℕ} (hq : 0<q)
    (x : Fin D.m) (face : Fin q → D.Face) (a b : Fin q → Fin D.m)
    (hface : ∀ i, (face i).val={x,a i,b i})
    (hinj : Function.Injective face) :
    (∑ i : Fin q, angle (vsub (D.center (a i)) (D.center x))
      (vsub (D.center (b i)) (D.center x))) ≤ 2*Real.pi := by
  apply angle_sum_le_two_pi hq
  · intro i
    have hd := D.actual_triangle_distinct (face i) (hface i)
    exact D.prepared.general_position.no_three x (a i) (b i)
      hd.1 hd.2.2 hd.2.1
  · intro i j hij w hi hj
    exact D.actual_face_cones_disjoint (face i) (face j) (hinj.ne hij)
      x (a i) (b i) (a j) (b j) (hface i) (hface j) w hi hj

end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
