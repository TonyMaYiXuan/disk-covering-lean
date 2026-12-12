module

public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink

@[expose] public section

/-! A loop of retained edges screens the cells of sites on its winding side.
The strict pair witnesses let us compare the turns at a deleted center and
at a point in its cell that misses the retained disks. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
open DiskCovering.Geometry.Basic (blend dot sqNorm vsub)

open Basic.SignedAngle Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

/-- A true neighbor edge incident to an interior site has a common cell point
at which exactly its two endpoint centers are nearest. -/
theorem exists_strict_edge_witness {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {i j : Fin n}
    (hi : i ∉ unitBoundaryCells c) (hij : (siteGraph c).Adj i j) :
    ∃ w, VoronoiCell c i w ∧ VoronoiCell c j w ∧
      ∀ k, k ≠ i → k ≠ j → sqDist w (c i) < sqDist w (c k) := by
  obtain ⟨f, hfi, hfj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face h hi
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hij)
  obtain ⟨g, hgf, hgi, hgj⟩ := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face h hi
    f hfi hfj hij.1
  have hfg : f.witness ≠ g.witness := fun he =>
    hgf ((DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective h.no_three_collinear h.no_four_cocircular
      h.no_boundary_circumcenter he).symm)
  obtain ⟨hwi, hwj, htwo⟩ := pair_shared_edge_strict_interior_has_exactly_two_owners
    c h.no_three_collinear hij.1 hfg (f.witness_mem h.no_three_collinear i hfi) (f.witness_mem h.no_three_collinear j hfj)
    (g.witness_mem h.no_three_collinear i hgi) (g.witness_mem h.no_three_collinear j hgj) (a := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, hwi, hwj, fun k hki hkj => ?_⟩
  apply lt_of_le_of_ne (hwi.2 k)
  intro he
  have hwk : VoronoiCell c k _ := ⟨hwi.1, by
    intro l
    rw [← he]
    exact hwi.2 l⟩
  exact (htwo k hwk).elim hki hkj

def edgeTurn (x a b : Point) : ℝ := turn (vsub a x) (vsub b x)

def cycleTurn {n : ℕ} (a : Fin n → Point) (next : Equiv.Perm (Fin n)) (x : Point) : ℝ :=
  ∑ i, edgeTurn x (a i) (a (next i))

private theorem distance_nonneg (a b : Point) : 0 ≤ sqDist a b :=
  Radial.RadialCapCore.sqDist_nonneg a b

private theorem distance_self (a : Point) : sqDist a a = 0 :=
  (Radial.RadialCapCore.sqDist_eq_zero_iff a a).mpr rfl

private theorem disk_halfPlane {q x v : Point} (h : sqDist q v < sqDist x q) :
    0 < dot (vsub q x) (vsub v x) := by
  have he : 2 * dot (vsub q x) (vsub v x) =
      sqDist x q + sqDist x v - sqDist q v := by
    unfold dot vsub sqDist
    ring
  linarith only [he, h, distance_nonneg x v]

private theorem closer_halfPlane {a z x v : Point}
    (hx : sqDist x z ≤ sqDist x a) (hv : sqDist v a < sqDist v z) :
    0 < dot (vsub a z) (vsub v x) := by
  have he : 2 * dot (vsub a z) (vsub v x) =
      (sqDist v z - sqDist v a) - (sqDist x z - sqDist x a) := by
    unfold dot vsub sqDist
    ring
  linarith only [he, hx, hv]

private theorem sqDist_symm (a b : Point) : sqDist a b = sqDist b a := by
  unfold sqDist
  ring

private theorem insert_witness_at_center {a b w z : Point}
    (ha : sqDist w a < sqDist w z) (hb : sqDist w b < sqDist w z) :
    edgeTurn z a w + edgeTurn z w b = edgeTurn z a b := by
  have hzw : sqDist z w = sqDist w z := sqDist_symm z w
  have hww : sqDist w w < sqDist z w := by
    rw [distance_self, hzw]
    exact (distance_nonneg w a).trans_lt ha
  apply turn_add_of_halfPlane
  · apply disk_halfPlane
    rwa [hzw]
  · exact disk_halfPlane hww
  · apply disk_halfPlane
    rwa [hzw]

private theorem insert_witness_at_uncovered {a b w x : Point} {r : ℝ}
    (hwa : sqDist w a ≤ r ^ 2) (hwb : sqDist w b ≤ r ^ 2)
    (hxa : r ^ 2 < sqDist x a) (hxb : r ^ 2 < sqDist x b) :
    edgeTurn x a w + edgeTurn x w b = edgeTurn x a b := by
  let m := blend (1 / 2) a b
  have hmid : sqDist w a + sqDist w b = 2 * sqDist w m + 2 * sqDist a m := by
    dsimp [m, blend, sqDist]
    ring
  have ham : sqDist a m ≤ r ^ 2 := by
    linarith only [hmid, distance_nonneg w m, hwa, hwb]
  have hbam : sqDist b m = sqDist a m := by
    dsimp [m, blend, sqDist]
    ring
  have hbm : sqDist b m ≤ r ^ 2 := by rwa [hbam]
  have haa := disk_halfPlane (q := a) (v := a)
    (show sqDist a a < sqDist x a by
      rw [distance_self]
      exact (sq_nonneg r).trans_lt hxa)
  have hbb := disk_halfPlane (q := b) (v := b)
    (show sqDist b b < sqDist x b by
      rw [distance_self]
      exact (sq_nonneg r).trans_lt hxb)
  have hamDot := disk_halfPlane (ham.trans_lt hxa)
  have haw := disk_halfPlane (q := a) (v := w)
    ((sqDist_symm a w).trans_le hwa |>.trans_lt hxa)
  have hbmDot := disk_halfPlane (hbm.trans_lt hxb)
  have hbw := disk_halfPlane (q := b) (v := w)
    ((sqDist_symm b w).trans_le hwb |>.trans_lt hxb)
  have midpoint_normal {v : Point} (hv : sqDist v m < sqDist x v) :
      0 < dot (vsub m x) (vsub v x) := by
    have he : 2 * dot (vsub m x) (vsub v x) =
        sqDist x m + sqDist x v - sqDist v m := by
      unfold dot vsub sqDist
      ring
    linarith only [he, hv, distance_nonneg x m]
  have hma := midpoint_normal (ham.trans_lt hxa)
  have hmb := midpoint_normal (hbm.trans_lt hxb)
  have hmm : 0 < dot (vsub m x) (vsub m x) := by
    simpa only [dot, sqNorm, pow_two] using norm_pos_of_dot_pos hma
  unfold edgeTurn
  linarith only [turn_add_of_halfPlane haa hamDot haw,
    turn_add_of_halfPlane hbw hbmDot hbb, turn_antisymm_of_halfPlane hamDot haw,
    turn_add_of_halfPlane hma hmm hmb]

private theorem cycle_insert {n : ℕ} (a w : Fin n → Point)
    (next : Equiv.Perm (Fin n)) (x : Point)
    (hinsert : ∀ i, edgeTurn x (a i) (w i) + edgeTurn x (w i) (a (next i)) =
      edgeTurn x (a i) (a (next i)))
    (hremove : ∀ i, edgeTurn x (w i) (a (next i)) + edgeTurn x (a (next i)) (w (next i)) =
      edgeTurn x (w i) (w (next i))) :
    cycleTurn a next x = cycleTurn w next x := by
  unfold cycleTurn
  calc
    _ = ∑ i, (edgeTurn x (a i) (w i) + edgeTurn x (w i) (a (next i))) := by
      simp only [hinsert]
    _ = ∑ i, (edgeTurn x (w i) (a (next i)) + edgeTurn x (a (next i)) (w (next i))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp next (fun i => edgeTurn x (a i) (w i)), add_comm]
    _ = _ := by simp only [hremove]

/-- If a point in the deleted site's cell misses all the retained loop
disks, the loop has the same signed turn at the point and the deleted site.
The loop need not be convex. -/
theorem cycleTurn_eq_of_uncovered {n : ℕ} {a w : Fin n → Point}
    (next : Equiv.Perm (Fin n)) {p z : Point} {r : ℝ}
    (hw : ∀ i, sqDist (w i) (a i) = sqDist (w i) (a (next i)))
    (hr : ∀ i, sqDist (w i) (a i) ≤ r ^ 2)
    (hstrict : ∀ i, sqDist (w i) (a i) < sqDist (w i) z)
    (hcell : ∀ i, sqDist p z ≤ sqDist p (a i))
    (hmiss : ∀ i, r ^ 2 < sqDist p (a i)) :
    cycleTurn a next p = cycleTurn a next z := by
  have hsite (i : Fin n) : sqDist (a i) (a i) < sqDist (a i) z := by
    rw [distance_self]
    apply lt_of_le_of_ne (distance_nonneg (a i) z)
    intro he
    have heq := (Radial.RadialCapCore.sqDist_eq_zero_iff _ _).mp he.symm
    exact (ne_of_lt (hstrict i)) (congrArg (sqDist (w i)) heq)
  have hz (i : Fin n) : sqDist z z ≤ sqDist z (a i) := by
    rw [distance_self]
    exact distance_nonneg z (a i)
  have hremove (x : Point) (hx : ∀ i, sqDist x z ≤ sqDist x (a i)) (i : Fin n) :
      edgeTurn x (w i) (a (next i)) + edgeTurn x (a (next i)) (w (next i)) =
        edgeTurn x (w i) (w (next i)) := by
    apply turn_add_of_halfPlane
    · exact closer_halfPlane (hx (next i)) (by rw [← hw i]; exact hstrict i)
    · exact closer_halfPlane (hx (next i)) (hsite (next i))
    · exact closer_halfPlane (hx (next i)) (hstrict (next i))
  have hpw : cycleTurn a next p = cycleTurn w next p :=
    cycle_insert a w next p
      (fun i => insert_witness_at_uncovered (hr i) (by rw [← hw i]; exact hr i)
        (hmiss i) (hmiss (next i))) (hremove p hcell)
  have hzw : cycleTurn a next z = cycleTurn w next z :=
    cycle_insert a w next z
      (fun i => insert_witness_at_center (hstrict i) (by rw [← hw i]; exact hstrict i))
      (hremove z hz)
  rw [hpw, hzw, ← sub_eq_zero]
  unfold cycleTurn
  rw [← Finset.sum_sub_distrib]
  let offset (i : Fin n) := turn (vsub (w i) p) (vsub (w i) z)
  have hedge (i : Fin n) :
      edgeTurn p (w i) (w (next i)) - edgeTurn z (w i) (w (next i)) =
        offset i - offset (next i) := by
    have hi : sqDist (w i) (a (next i)) < sqDist (w i) z := by rw [← hw i]; exact hstrict i
    have hp₁ := closer_halfPlane (hcell (next i)) hi
    have hz₁ := closer_halfPlane (hz (next i)) hi
    have hp₂ := closer_halfPlane (hcell (next i)) (hstrict (next i))
    have hz₂ := closer_halfPlane (hz (next i)) (hstrict (next i))
    unfold edgeTurn offset
    linarith only [turn_add_of_halfPlane hp₁ hp₂ hz₂, turn_add_of_halfPlane hp₁ hz₁ hz₂]
  simp only [hedge, Finset.sum_sub_distrib, Equiv.sum_comp next offset, sub_self]

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
