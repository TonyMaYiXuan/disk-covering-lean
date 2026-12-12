module

public import DiskCovering.Geometry.Radial.RadialBoundaryVertices

@[expose] public section

/-!
Real second incidence of an interior Voronoi face edge.

A genuine three-owner point can be
moved along each pair bisector away from the third owner. The strict margins
to every other center persist in an open neighborhood. The existing compact
shared-edge extrema then supply a different endpoint, on the unit circle or
at a second actual face. No abstract triangulation or face-incidence premise
is inserted.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiFace face_exists_third_label pairNormal pair_tie_normal_projection_injective shared_pair_cell_projection_extrema shared_pair_max_projection_has_boundary_or_third_owner shared_pair_min_projection_has_boundary_or_third_owner triple_voronoi_tie_is_trivalent_interior triple_voronoi_tie_mem_faces)
open DiskCovering.Geometry.Basic (PerturbationCurve cross dot sqNorm sqNorm_pos unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open scoped Topology

noncomputable section

private def ray (p d : Point) (t : ℝ) : Point := vadd p (vsmul t d)

private theorem ray_distance_difference (a b p d : Point) (t : ℝ) :
    sqDist (ray p d t) a-sqDist (ray p d t) b =
      sqDist p a-sqDist p b+2*t*dot (vsub b a) d := by
  unfold ray vadd vsmul sqDist dot vsub
  ring

private theorem ray_enters_open (U : Set Point) (hU : IsOpen U)
    (p d : Point) (hp : p∈U) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t, |t|<δ → ray p d t∈U := by
  have hcont : Continuous (fun t : ℝ => ray p d t) := by
    fun_prop [ray,vadd,vsmul]
  have hzero : ray p d 0=p := by simp [ray,vadd,vsmul]
  have hpre : (fun t : ℝ => ray p d t) ⁻¹' U∈𝓝 (0 : ℝ) := by
    apply (hU.preimage hcont).mem_nhds
    change ray p d 0 ∈ U
    simpa only [hzero] using hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨δ,hδ,?_⟩
  intro t ht
  apply hball
  simpa [Metric.mem_ball,Real.dist_eq] using ht

private theorem triple_pair_step_in_direction
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i j k : Fin n}
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) {p d : Point}
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p)
    (hperp : dot (vsub (centers j) (centers i)) d=0)
    (hthird : dot (vsub (centers k) (centers i)) d<0) :
    ∃ q, q≠p ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  classical
  have hvertex := triple_voronoi_tie_is_trivalent_interior centers h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter hij hjk hik hi hj hk
  have hstrict : ∀ l, l≠i → l≠j → l≠k →
      sqDist p (centers i)<sqDist p (centers l) := by
    intro l hli hlj hlk
    apply lt_of_le_of_ne (hi.2 l)
    intro heq
    have hl : VoronoiCell centers l p := by
      refine ⟨hi.1,?_⟩
      intro a
      rw [← heq]
      exact hi.2 a
    rcases hvertex.2.2 l hl with hli' | hlj' | hlk'
    · exact hli hli'
    · exact hlj hlj'
    · exact hlk hlk'
  let U : Set Point := {x | sqNorm x<1} ∩
    ⋂ l : Fin n, {x | l=i ∨ l=j ∨ l=k ∨ sqDist x (centers i)<sqDist x (centers l)}
  have hU : IsOpen U := by
    have hnorm : Continuous (fun x : Point => sqNorm x) := by fun_prop [sqNorm]
    have hdist (l : Fin n) : Continuous (fun x : Point => sqDist x (centers l)) := by
      fun_prop [sqDist,vsub,sqNorm]
    apply IsOpen.inter (isOpen_Iio.preimage hnorm)
    apply isOpen_iInter_of_finite
    intro l
    by_cases hli : l=i
    · simp [hli]
    by_cases hlj : l=j
    · simp [hlj]
    by_cases hlk : l=k
    · simp [hlk]
    · simpa [hli,hlj,hlk] using isOpen_lt (hdist i) (hdist l)
  have hpU : p∈U := by
    refine ⟨hvertex.1,Set.mem_iInter.mpr ?_⟩
    intro l
    by_cases hli : l=i
    · exact Or.inl hli
    by_cases hlj : l=j
    · exact Or.inr (Or.inl hlj)
    by_cases hlk : l=k
    · exact Or.inr (Or.inr (Or.inl hlk))
    · exact Or.inr (Or.inr (Or.inr (hstrict l hli hlj hlk)))
  obtain ⟨δ,hδ,hnear⟩ := ray_enters_open U hU p d hpU
  let t := δ/2
  have ht : 0<t := by dsimp [t]; linarith
  have htδ : |t|<δ := by rw [abs_of_pos ht]; dsimp [t]; linarith
  let q := ray p d t
  have hqU : q∈U := hnear t htδ
  have htieij := le_antisymm (hi.2 j) (hj.2 i)
  have htieik := le_antisymm (hi.2 k) (hk.2 i)
  have hqij : sqDist q (centers i)=sqDist q (centers j) := by
    have hid := ray_distance_difference (centers i) (centers j) p d t
    rw [htieij,hperp] at hid
    change sqDist q (centers i)-sqDist q (centers j)=_ at hid
    linarith
  have hqik : sqDist q (centers i)<sqDist q (centers k) := by
    have hid := ray_distance_difference (centers i) (centers k) p d t
    rw [htieik] at hid
    change sqDist q (centers i)-sqDist q (centers k)=_ at hid
    have hnegative := mul_neg_of_pos_of_neg (show 0<2*t by linarith) hthird
    linarith
  have hqi : VoronoiCell centers i q := by
    refine ⟨(unitDisk_iff q).mpr hqU.1.le,?_⟩
    intro l
    rcases Set.mem_iInter.mp hqU.2 l with hli | hlj | hlk | hfar
    · simp [hli]
    · simpa only [hlj] using hqij.le
    · simpa only [hlk] using hqik.le
    · exact hfar.le
  have hqj : VoronoiCell centers j q := by
    refine ⟨hqi.1,?_⟩
    intro l
    rw [← hqij]
    exact hqi.2 l
  have hd : d≠(0,0) := by
    intro hz
    simp [hz,dot] at hthird
  have hmove : dot d q-dot d p=t*sqNorm d := by
    dsimp [q,ray,vadd,vsmul,dot,sqNorm]
    ring
  have hpositive := mul_pos ht (sqNorm_pos d hd)
  have hqp : q≠p := by intro heq; rw [heq] at hmove; linarith
  exact ⟨q,hqp,hqi,hqj⟩

/-- Every pair of the three actual owners has a nontrivial shared edge. -/
theorem triple_pair_has_second_shared_point
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) {i j k : Fin n}
    (hij : i≠j) (hjk : j≠k) (hik : i≠k) {p : Point}
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    ∃ q, q≠p ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  let d := pairNormal (centers i) (centers j)
  have hperp : dot (vsub (centers j) (centers i)) d=0 := by
    dsimp [d,pairNormal,dot,vsub]
    ring
  have hcross : dot (vsub (centers k) (centers i)) d≠0 := by
    have hgp := h.no_three_collinear i j k hij hjk hik
    have hid : dot (vsub (centers k) (centers i)) d=
        Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) := by
      dsimp [d,pairNormal,dot,vsub,Basic.PerturbationCurve.orientation,cross]
      ring
    rwa [hid]
  rcases lt_or_gt_of_ne hcross with hnegative | hpositive
  · exact triple_pair_step_in_direction h hij hjk hik hi hj hk hperp hnegative
  · have hperp' : dot (vsub (centers j) (centers i)) (vsmul (-1) d)=0 := by
      have hid : dot (vsub (centers j) (centers i)) (vsmul (-1) d)=
          -dot (vsub (centers j) (centers i)) d := by unfold dot vsmul; ring
      rw [hid,hperp,neg_zero]
    have hthird : dot (vsub (centers k) (centers i)) (vsmul (-1) d)<0 := by
      have hid : dot (vsub (centers k) (centers i)) (vsmul (-1) d)=
          -dot (vsub (centers k) (centers i)) d := by unfold dot vsmul; ring
      rw [hid]
      linarith
    exact triple_pair_step_in_direction h hij hjk hik hi hj hk hperp' hthird

/-- A real face edge has another real endpoint, which is a clipping-circle
switch or the witness of a different face from the complete face set. -/
theorem face_pair_other_endpoint
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (f : VoronoiFace centers)
    {i j : Fin n} (hi : i∈f.val) (hj : j∈f.val) (hij : i≠j) :
    ∃ q, q≠f.witness ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      (sqNorm q=1 ∨ ∃ g : VoronoiFace centers,
        g≠f ∧ i∈g.val ∧ j∈g.val ∧ g.witness=q) := by
  obtain ⟨k,hk,hki,hkj⟩ := face_exists_third_label f i j
  have hfi := f.witness_mem h.no_three_collinear i hi
  have hfj := f.witness_mem h.no_three_collinear j hj
  have hfk := f.witness_mem h.no_three_collinear k hk
  obtain ⟨q0,hq0ne,hq0i,hq0j⟩ := triple_pair_has_second_shared_point h
    hij (Ne.symm hkj) (Ne.symm hki) hfi hfj hfk
  obtain ⟨pmin,pmax,hmini,hminj,hmaxi,hmaxj,hext⟩ :=
    shared_pair_cell_projection_extrema centers ⟨f.witness,hfi,hfj⟩
  have hminType := shared_pair_min_projection_has_boundary_or_third_owner
    centers h.distinct hij hmini hminj (fun x hxi hxj => (hext x hxi hxj).1)
  have hmaxType := shared_pair_max_projection_has_boundary_or_third_owner
    centers h.distinct hij hmaxi hmaxj (fun x hxi hxj => (hext x hxi hxj).2)
  have finish {q : Point} (hne : q≠f.witness)
      (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q)
      (htype : sqNorm q=1 ∨ ∃ l, l≠i ∧ l≠j ∧ VoronoiCell centers l q) :
      ∃ q, q≠f.witness ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
        (sqNorm q=1 ∨ ∃ g : VoronoiFace centers,
          g≠f ∧ i∈g.val ∧ j∈g.val ∧ g.witness=q) := by
    refine ⟨q,hne,hqi,hqj,?_⟩
    rcases htype with hboundary | ⟨l,hli,hlj,hl⟩
    · exact Or.inl hboundary
    · obtain ⟨g,hrow,hpoint⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
        hij (Ne.symm hlj) (Ne.symm hli) hqi hqj hl
      right
      refine ⟨g,?_,by rw [hrow]; simp,by rw [hrow]; simp,hpoint⟩
      intro heq
      apply hne
      exact hpoint.symm.trans (congrArg DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness heq)
  by_cases hmin : pmin=f.witness
  · have hmax : pmax≠f.witness := by
      intro heq
      have hbounds := hext q0 hq0i hq0j
      rw [hmin,heq] at hbounds
      exact hq0ne (pair_tie_normal_projection_injective hij h.distinct
        hq0i hq0j hfi hfj (le_antisymm hbounds.2 hbounds.1))
    exact finish hmax hmaxi hmaxj hmaxType
  · exact finish hmin hmini hminj hminType

theorem face_pair_boundary_or_second
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (h : NormalizedCover centers R) (f : VoronoiFace centers)
    {i j : Fin n} (hi : i∈f.val) (hj : j∈f.val) (hij : i≠j) :
    (∃ q, sqNorm q=1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q) ∨
      ∃ g : VoronoiFace centers, g≠f ∧ i∈g.val ∧ j∈g.val := by
  obtain ⟨q,_,hqi,hqj,hcase⟩ := face_pair_other_endpoint h f hi hj hij
  rcases hcase with hq | ⟨g,hgf,hig,hjg,_⟩
  · exact Or.inl ⟨q,hq,hqi,hqj⟩
  · exact Or.inr ⟨g,hgf,hig,hjg⟩

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
