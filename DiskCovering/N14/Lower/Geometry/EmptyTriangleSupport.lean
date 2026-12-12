module

public import DiskCovering.N14.Lower.Geometry.ActualPairSupport
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! Three strictly exposed center edges and an empty triangular interior
force a strictly empty circumcircle.  If one label is an inner owner, the
full-space nearest point lies inside the target disk and is a genuine
Voronoi face.  No triangulation-completeness theorem is assumed. -/

namespace DiskCovering.N14.Lower.Geometry.EmptyTriangleSupport
open DiskCovering.Geometry.Basic (PerturbationCurve PreparedCover blend blend_distance_difference circumcenter cross dot sqDist_pos sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N14.Lower.Geometry.StrictAffineSupport DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra
noncomputable section

private theorem affine_mix (p : Point) (r u v : ℝ) (a b c : Point) :
    supportValue p r (mix3 u v a b c) =
      (1 - u - v) * supportValue p r a +
        u * supportValue p r b + v * supportValue p r c := by
  dsimp [supportValue, mix3, dot]
  ring

private theorem coordinates_reconstruct (a b c x : Point)
    (harea : cross (vsub b a) (vsub c a) ≠ 0) :
    mix3 (cross (vsub x a) (vsub c a) / cross (vsub b a) (vsub c a))
      (cross (vsub b a) (vsub x a) / cross (vsub b a) (vsub c a)) a b c = x := by
  apply Prod.ext <;> dsimp only [mix3]
  · field_simp [harea]
    dsimp [cross, vsub]
    ring
  · field_simp [harea]
    dsimp [cross, vsub]
    ring

private theorem factor_pos {x κ : ℝ} (hκ : 0 < κ) (h : 0 < x * κ) : 0 < x := by
  by_contra! hx
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx hκ.le)) h

/-- S5 in affine support form. The three omitted-vertex support planes
determine the signs of all three barycentric coordinates of any site below
the circumcircle plane. Such a site would lie in the empty interior. -/
theorem strict_triangle_support {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → Point) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (harea : cross (vsub (c j) (c i)) (vsub (c k) (c i)) ≠ 0)
    (H0 : StrictSupport c {j, k})
    (H1 : StrictSupport c {i, k})
    (H2 : StrictSupport c {i, j})
    (hempty : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ u v : ℝ,
      0 < u → 0 < v → u + v < 1 → c l ≠ mix3 u v (c i) (c j) (c k)) :
    Nonempty (StrictSupport c {i, j, k}) := by
  let p := circumcenter (c i) (c j) (c k)
  let r := sqDist p (c i)
  have hcircle := DiskCovering.Geometry.Basic.PerturbationCurve.circum_equidistant (c i) (c j) (c k) harea
  have hTi : supportValue p r (c i) = sqNorm (c i) := by
    have he := norm_sub_supportValue p (c i) r
    dsimp only [r] at he
    linarith
  have hTj : supportValue p r (c j) = sqNorm (c j) := by
    have he := norm_sub_supportValue p (c j) r
    change sqDist p (c i) = sqDist p (c j) ∧ _ at hcircle
    dsimp only [r] at he
    linarith [hcircle.1]
  have hTk : supportValue p r (c k) = sqNorm (c k) := by
    have he := norm_sub_supportValue p (c k) r
    change _ ∧ sqDist p (c i) = sqDist p (c k) at hcircle
    dsimp only [r] at he
    linarith [hcircle.2]
  have h0j := (H0.equality j).2 (by simp)
  have h0k := (H0.equality k).2 (by simp)
  have h1i := (H1.equality i).2 (by simp)
  have h1k := (H1.equality k).2 (by simp)
  have h2i := (H2.equality i).2 (by simp)
  have h2j := (H2.equality j).2 (by simp)
  have hκ0 : 0 < sqNorm (c i) - supportValue H0.point H0.level (c i) := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (H0.lower i)
    intro he
    have hm := (H0.equality i).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton, hij, hik, false_or] at hm
  have hκ1 : 0 < sqNorm (c j) - supportValue H1.point H1.level (c j) := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (H1.lower j)
    intro he
    have hm := (H1.equality j).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton, hij.symm, hjk, false_or] at hm
  have hκ2 : 0 < sqNorm (c k) - supportValue H2.point H2.level (c k) := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (H2.lower k)
    intro he
    have hm := (H2.equality k).1 he
    simp only [Finset.mem_insert, Finset.mem_singleton, hik.symm, hjk.symm, false_or] at hm
  have hstrict (l : V) (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) :
      supportValue p r (c l) < sqNorm (c l) := by
    by_contra! hbelow
    let u := cross (vsub (c l) (c i)) (vsub (c k) (c i)) /
      cross (vsub (c j) (c i)) (vsub (c k) (c i))
    let v := cross (vsub (c j) (c i)) (vsub (c l) (c i)) /
      cross (vsub (c j) (c i)) (vsub (c k) (c i))
    have hx : mix3 u v (c i) (c j) (c k) = c l :=
      coordinates_reconstruct (c i) (c j) (c k) (c l) harea
    have h0 : supportValue H0.point H0.level (c l) < sqNorm (c l) := by
      apply lt_of_le_of_ne (H0.lower l)
      intro he
      have hm := (H0.equality l).1 he
      simp only [Finset.mem_insert, Finset.mem_singleton, hlj, hlk, false_or] at hm
    have h1 : supportValue H1.point H1.level (c l) < sqNorm (c l) := by
      apply lt_of_le_of_ne (H1.lower l)
      intro he
      have hm := (H1.equality l).1 he
      simp only [Finset.mem_insert, Finset.mem_singleton, hli, hlk, false_or] at hm
    have h2 : supportValue H2.point H2.level (c l) < sqNorm (c l) := by
      apply lt_of_le_of_ne (H2.lower l)
      intro he
      have hm := (H2.equality l).1 he
      simp only [Finset.mem_insert, Finset.mem_singleton, hli, hlj, false_or] at hm
    have hd0 : supportValue p r (c l) - supportValue H0.point H0.level (c l) =
        (1 - u - v) * (sqNorm (c i) - supportValue H0.point H0.level (c i)) := by
      rw [← hx, affine_mix, affine_mix, hTi, hTj, hTk, h0j, h0k]
      ring
    have hd1 : supportValue p r (c l) - supportValue H1.point H1.level (c l) =
        u * (sqNorm (c j) - supportValue H1.point H1.level (c j)) := by
      rw [← hx, affine_mix, affine_mix, hTi, hTj, hTk, h1i, h1k]
      ring
    have hd2 : supportValue p r (c l) - supportValue H2.point H2.level (c l) =
        v * (sqNorm (c k) - supportValue H2.point H2.level (c k)) := by
      rw [← hx, affine_mix, affine_mix, hTi, hTj, hTk, h2i, h2j]
      ring
    have hpos0 : 0 < 1 - u - v := factor_pos hκ0 (by linarith)
    have hu : 0 < u := factor_pos hκ1 (by linarith)
    have hv : 0 < v := factor_pos hκ2 (by linarith)
    exact hempty l hli hlj hlk u v hu hv (by linarith) hx.symm
  refine ⟨{ point := p, level := r, lower := ?_, equality := ?_ }⟩
  · intro l
    by_cases hli : l = i
    · simpa only [hli] using hTi.le
    by_cases hlj : l = j
    · simpa only [hlj] using hTj.le
    by_cases hlk : l = k
    · simpa only [hlk] using hTk.le
    exact (hstrict l hli hlj hlk).le
  · intro l
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_contra hn
      push Not at hn
      exact (ne_of_lt (hstrict l hn.1 hn.2.1 hn.2.2)) he
    · rintro (rfl | rfl | rfl)
      · exact hTi
      · exact hTj
      · exact hTk

/-- A full-space nearest cell of a genuine inner label stays inside the
open target disk. A segment from its own center to any outside point would
produce an actual boundary responsibility point by the intermediate value
theorem and the affine nearest-site inequalities. -/
theorem inner_full_cell_inside {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    {i : Fin C.m} (hi : i ∉ C.boundaryOwners) (p : Point)
    (hnear : ∀ j, sqDist p (C.center i) ≤ sqDist p (C.center j)) : sqNorm p < 1 := by
  classical
  by_contra! hp
  let path : ℝ → Point := fun t => blend t p (C.center i)
  have hcontinuous : Continuous (fun t : ℝ => sqNorm (path t)) := by
    dsimp only [path]
    fun_prop [blend, sqNorm]
  have h0 : sqNorm (path 0) ≤ 1 := by
    simpa [path, blend] using (unitDisk_iff _).mp (C.normalized i)
  have h1 : 1 ≤ sqNorm (path 1) := by simpa [path, blend] using hp
  obtain ⟨t, ht, hunit⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hcontinuous.continuousOn ⟨h0, h1⟩
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hcell : VoronoiCell C.center i (path t) := by
    refine ⟨(unitDisk_iff _).2 hunit.le, ?_⟩
    intro j
    have hid := blend_distance_difference t p (C.center i) (C.center i) (C.center j)
    have ha : t * (sqDist p (C.center i) - sqDist p (C.center j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr (hnear j))
    have hb : (1 - t) * (sqDist (C.center i) (C.center i) -
        sqDist (C.center i) (C.center j)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos ht1
      have hnonneg : 0 ≤ sqDist (C.center i) (C.center j) := by unfold sqDist; positivity
      simpa [sqDist] using neg_nonpos.mpr hnonneg
    change sqDist (blend t p (C.center i)) (C.center i) ≤
      sqDist (blend t p (C.center i)) (C.center j)
    linarith
  apply hi
  simp only [DiskCovering.Geometry.Basic.PreparedCover.boundaryOwners, unitBoundaryCells, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨path t, hunit, hcell⟩

theorem actual_empty_triangle_support {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j k : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hik : VoronoiAdjacent C.center i k)
    (hjk : VoronoiAdjacent C.center j k)
    (hempty : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ u v : ℝ,
      0 < u → 0 < v → u + v < 1 →
        C.center l ≠ mix3 u v (C.center i) (C.center j) (C.center k)) :
    Nonempty (StrictSupport C.center {i, j, k}) := by
  obtain ⟨H0, _⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.strict_pair_support C hjk
  obtain ⟨H1, _⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.strict_pair_support C hik
  obtain ⟨H2, _⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.strict_pair_support C hij
  exact strict_triangle_support C.center hij.1 hik.1 hjk.1
    (C.general_position.no_three i j k hij.1 hjk.1 hik.1) H0 H1 H2 hempty

/-- S5's first actual consumer: an empty three-edge triangle containing an
inner label is one of the original clipped Voronoi faces. -/
theorem actual_empty_triangle_of_inner {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j k : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hik : VoronoiAdjacent C.center i k)
    (hjk : VoronoiAdjacent C.center j k)
    (hi : i ∉ C.boundaryOwners)
    (hempty : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ u v : ℝ,
      0 < u → 0 < v → u + v < 1 →
        C.center l ≠ mix3 u v (C.center i) (C.center j) (C.center k)) :
    ∃ f : C.Face, f.val = {i, j, k} := by
  classical
  obtain ⟨H⟩ := actual_empty_triangle_support C hij hik hjk hempty
  have hdist (l : Fin C.m) : H.level ≤ sqDist H.point (C.center l) := by
    have he := norm_sub_supportValue H.point (C.center l) H.level
    have hl := H.lower l
    linarith
  have heq (l : Fin C.m) (hl : l ∈ ({i, j, k} : Finset (Fin C.m))) :
      sqDist H.point (C.center l) = H.level := by
    have he := norm_sub_supportValue H.point (C.center l) H.level
    have hl' := (H.equality l).2 hl
    linarith
  have hnear (l : Fin C.m) : sqDist H.point (C.center i) ≤ sqDist H.point (C.center l) := by
    rw [heq i (by simp)]
    exact hdist l
  have hp := inner_full_cell_inside C hi H.point hnear
  have hcell (l : Fin C.m) (hl : l ∈ ({i, j, k} : Finset (Fin C.m))) :
      VoronoiCell C.center l H.point := by
    refine ⟨(unitDisk_iff _).2 hp.le, ?_⟩
    intro a
    rw [heq l hl]
    exact hdist a
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces C.center C.general_position.no_three
    hij.1 hjk.1 hik.1 (hcell i (by simp)) (hcell j (by simp)) (hcell k (by simp))
  exact ⟨f, hf⟩

private theorem support_distance_eq {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → Point} {s : Finset V} (H : StrictSupport c s) {i : V} (hi : i ∈ s) :
    sqDist H.point (c i) = H.level := by
  have he := norm_sub_supportValue H.point (c i) H.level
  have hh := (H.equality i).2 hi
  linarith

private theorem support_distance_lt {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → Point} {s : Finset V} (H : StrictSupport c s) {i : V} (hi : i ∉ s) :
    H.level < sqDist H.point (c i) := by
  have hlt : supportValue H.point H.level (c i) < sqNorm (c i) :=
    lt_of_le_of_ne (H.lower i) (fun he => hi ((H.equality i).1 he))
  have he := norm_sub_supportValue H.point (c i) H.level
  linarith

private theorem distance_difference_change (p q a b : Point) :
    (sqDist q b - sqDist q a) - (sqDist p b - sqDist p a) =
      -2 * dot (vsub b a) (vsub q p) := by
  dsimp [sqDist, dot, vsub]
  ring

private theorem cross_dot_identity (e a d : Point) :
    cross e a * cross e d = sqNorm e * dot a d - dot e a * dot e d := by
  dsimp [cross, sqNorm, dot]
  ring

/-- The shared-pair opposite-side theorem also applies to a full-space
strict support. The witnesses need not be known to lie in the unit disk. -/
theorem strict_support_shared_pair_opposite {V : Type*} [Fintype V] [DecidableEq V]
    {c : V → Point} {s t : Finset V} (H : StrictSupport c s) (K : StrictSupport c t)
    {i j k l : V} (hne : c j ≠ c i)
    (his : i ∈ s) (hjs : j ∈ s) (hks : k ∈ s)
    (hit : i ∈ t) (hjt : j ∈ t) (hlt : l ∈ t)
    (hls : l ∉ s) (hkt : k ∉ t) :
    cross (vsub (c j) (c i)) (vsub (c k) (c i)) *
      cross (vsub (c j) (c i)) (vsub (c l) (c i)) < 0 := by
  let e := vsub (c j) (c i)
  let a := vsub (c k) (c i)
  let b := vsub (c l) (c i)
  let d := vsub K.point H.point
  have hpij : sqDist H.point (c i) = sqDist H.point (c j) := by
    rw [support_distance_eq H his, support_distance_eq H hjs]
  have hqij : sqDist K.point (c i) = sqDist K.point (c j) := by
    rw [support_distance_eq K hit, support_distance_eq K hjt]
  have hpik : sqDist H.point (c i) = sqDist H.point (c k) := by
    rw [support_distance_eq H his, support_distance_eq H hks]
  have hqil : sqDist K.point (c i) = sqDist K.point (c l) := by
    rw [support_distance_eq K hit, support_distance_eq K hlt]
  have hqik : sqDist K.point (c i) < sqDist K.point (c k) := by
    rw [support_distance_eq K hit]
    exact support_distance_lt K hkt
  have hpil : sqDist H.point (c i) < sqDist H.point (c l) := by
    rw [support_distance_eq H his]
    exact support_distance_lt H hls
  have hde : dot e d = 0 := by
    have h := distance_difference_change H.point K.point (c i) (c j)
    dsimp [e, d]
    linarith
  have hda : dot a d < 0 := by
    have h := distance_difference_change H.point K.point (c i) (c k)
    dsimp [a, d]
    linarith
  have hdb : 0 < dot b d := by
    have h := distance_difference_change H.point K.point (c i) (c l)
    dsimp [b, d]
    linarith
  have hepos : 0 < sqNorm e := sqDist_pos hne
  have hca : cross e a * cross e d < 0 := by
    rw [cross_dot_identity, hde, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hepos hda
  have hcb : 0 < cross e b * cross e d := by
    rw [cross_dot_identity, hde, mul_zero, sub_zero]
    exact mul_pos hepos hdb
  have hprod := mul_neg_of_neg_of_pos hca hcb
  have hab : cross e a * cross e b < 0 := by
    by_contra! hh
    have hnonneg := mul_nonneg hh (sq_nonneg (cross e d))
    have he : cross e a * cross e b * (cross e d) ^ 2 =
        (cross e a * cross e d) * (cross e b * cross e d) := by ring
    rw [he] at hnonneg
    exact (not_lt_of_ge hnonneg) hprod
  exact hab

private theorem not_three_opposite (a b c : ℝ)
    (hab : a * b < 0) (hac : a * c < 0) (hbc : b * c < 0) : False := by
  have ha : a ≠ 0 := by intro h; simp only [h, zero_mul, lt_self_iff_false] at hab
  rcases lt_or_gt_of_ne ha with han | hap
  · have hb : 0 < b := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos han.le hh)) hab
    have hc : 0 < c := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos han.le hh)) hac
    exact (not_lt_of_ge (mul_pos hb hc).le) hbc
  · have hb : b < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg hap.le hh)) hab
    have hc : c < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg hap.le hh)) hac
    exact (not_lt_of_ge (mul_pos_of_neg_of_neg hb hc).le) hbc

/-- S5's second actual consumer. A full-space empty triangle on an edge
already incident to two actual faces must equal one of them: its third
vertex cannot lie on the opposite side from both real third vertices. -/
theorem actual_empty_triangle_of_two_faces {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j k : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hik : VoronoiAdjacent C.center i k)
    (hjk : VoronoiAdjacent C.center j k)
    (f g : C.Face) (hfg : f ≠ g)
    (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val)
    (hempty : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ u v : ℝ,
      0 < u → 0 < v → u + v < 1 →
        C.center l ≠ mix3 u v (C.center i) (C.center j) (C.center k)) :
    ∃ h : C.Face, h.val = {i, j, k} := by
  classical
  by_cases hf : f.val = {i, j, k}
  · exact ⟨f, hf⟩
  by_cases hg : g.val = {i, j, k}
  · exact ⟨g, hg⟩
  obtain ⟨H⟩ := actual_empty_triangle_support C hij hik hjk hempty
  obtain ⟨l, hlf, hli, hlj⟩ := face_exists_third_label f i j
  obtain ⟨m, hmg, hmi, hmj⟩ := face_exists_third_label g i j
  have hkf : k ∉ f.val := by
    intro hk
    exact hf (f.eq_three_members hij.1 hik.1 hjk.1 hif hjf hk)
  have hkg : k ∉ g.val := by
    intro hk
    exact hg (g.eq_three_members hij.1 hik.1 hjk.1 hig hjg hk)
  have hlk : l ≠ k := by intro he; exact hkf (he ▸ hlf)
  have hmk : m ≠ k := by intro he; exact hkg (he ▸ hmg)
  have hls : l ∉ ({i, j, k} : Finset (Fin C.m)) := by simp [hli, hlj, hlk]
  have hms : m ∉ ({i, j, k} : Finset (Fin C.m)) := by simp [hmi, hmj, hmk]
  have hne : C.center j ≠ C.center i := C.centers_injective.ne hij.1.symm
  have hkl := strict_support_shared_pair_opposite H (face_support C f) hne
    (by simp) (by simp) (by simp) hif hjf hlf hls hkf
  have hkm := strict_support_shared_pair_opposite H (face_support C g) hne
    (by simp) (by simp) (by simp) hig hjg hmg hms hkg
  have hlm := f.distinct_shared_pair_opposite C.centers_injective
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
    g hfg hij.1 hli.symm hlj.symm hmi.symm hmj.symm hif hjf hlf hig hjg hmg
  exact (not_three_opposite _ _ _ hkl hkm hlm).elim

theorem actual_empty_triangle_of_no_boundary_pair {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j k : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hik : VoronoiAdjacent C.center i k)
    (hjk : VoronoiAdjacent C.center j k)
    (hboundary : ∀ p, sqNorm p = 1 →
      ¬ (VoronoiCell C.center i p ∧ VoronoiCell C.center j p))
    (hempty : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ u v : ℝ,
      0 < u → 0 < v → u + v < 1 →
        C.center l ≠ mix3 u v (C.center i) (C.center j) (C.center k)) :
    ∃ h : C.Face, h.val = {i, j, k} := by
  obtain ⟨f, g, hfg, hif, hjf, hig, hjg⟩ :=
    DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair C hij hboundary
  exact actual_empty_triangle_of_two_faces C hij hik hjk f g hfg hif hjf hig hjg hempty

end
end DiskCovering.N14.Lower.Geometry.EmptyTriangleSupport
