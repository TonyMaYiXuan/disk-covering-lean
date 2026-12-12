module

public import DiskCovering.N18.Lower.Classification.ActualDiskMaximum
public import DiskCovering.N18.Lower.Classification.SupportedCircle
public import DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

@[expose] public section

/-!
The actual central carrier, with no origin general-position assumption.

Instead of optimizing a nonsmooth lower envelope, minimize distance to the
finite compact union of the actual straight triangles.  An omitted point
would have a nearest point on a boundary edge: at an inner vertex this is
excluded by the strict maximum principle, and at an inner edge it is
excluded by the opposite-side theorem.  A real boundary switch excludes
the remaining boundary edge for every point in the central margin.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (thresholdU)
open Geometry.Basic (blend cross dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vsmul vsub weighted_sqDist_identity)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.Rod (orient)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
set_option maxHeartbeats 0

section FiniteBarycentric

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hull_compact (c : V → Point) (s : Finset V) :
    IsCompact {x | Hull c s x} := by
  let S : Set (V → ℝ) := {w | (∀ i, 0 ≤ w i) ∧
    (∀ i, i ∉ s → w i = 0) ∧ (∑ i, w i) = 1}
  let box : Set (V → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSclosed : IsClosed S := by
    have heq : S = (⋂ i, {w : V → ℝ | 0 ≤ w i}) ∩
        (⋂ i, {w : V → ℝ | i ∈ s ∨ w i = 0}) ∩
        {w : V → ℝ | (∑ i, w i) = 1} := by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hn, hs, hm⟩
        refine ⟨⟨hn, ?_⟩, hm⟩
        intro i
        by_cases hi : i ∈ s
        · exact Or.inl hi
        · exact Or.inr (hs i hi)
      · rintro ⟨⟨hn, hs⟩, hm⟩
        refine ⟨hn, ?_, hm⟩
        intro i hi
        exact (hs i).resolve_left hi
    rw [heq]
    apply IsClosed.inter
    · apply IsClosed.inter
      · exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
      · apply isClosed_iInter
        intro i
        by_cases hi : i ∈ s
        · simp [hi]
        · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hsub : S ⊆ box := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc
      w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.2
  have hS : IsCompact S := hbox.of_isClosed_subset hSclosed hsub
  let bary : (V → ℝ) → Point := fun w => (∑ i, w i * (c i).1, ∑ i, w i * (c i).2)
  have hcont : Continuous bary := by
    dsimp only [bary]
    fun_prop
  have heq : {x | Hull c s x} = bary '' S := by
    ext x
    constructor
    · rintro ⟨b⟩
      exact ⟨b.weight, ⟨b.nonneg, b.supported, b.mass⟩, Prod.ext b.first b.second⟩
    · rintro ⟨w, hw, hwx⟩
      exact ⟨⟨w, hw.1, hw.2.1, hw.2.2, congrArg Prod.fst hwx, congrArg Prod.snd hwx⟩⟩
  rw [heq]
  exact hS.image hcont

omit [DecidableEq V] in
theorem Barycentric.positive_exists {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) : ∃ i, 0 < b.weight i := by
  obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => b.nonneg i)).1
    (by rw [b.mass]; norm_num)
  exact ⟨i, hi⟩

theorem Barycentric.mem_of_positive {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) {i : V} (hi : 0 < b.weight i) : i ∈ s := by
  by_contra hn
  rw [b.supported i hn] at hi
  exact (lt_irrefl 0) hi

omit [DecidableEq V] in
theorem Barycentric.eq_site_of_single_support {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (i : V) (hzero : ∀ j, j ≠ i → b.weight j = 0) : x = c i := by
  have hsum : (∑ j, b.weight j) = b.weight i :=
    Finset.sum_eq_single i (fun j _ hji => hzero j hji) (by simp)
  have hwi : b.weight i = 1 := hsum.symm.trans b.mass
  apply Prod.ext
  · rw [← b.first, Finset.sum_eq_single i, hwi, one_mul]
    · intro j _ hji; rw [hzero j hji, zero_mul]
    · simp
  · rw [← b.second, Finset.sum_eq_single i, hwi, one_mul]
    · intro j _ hji; rw [hzero j hji, zero_mul]
    · simp

def Barycentric.toward {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (i : V) (hi : i ∈ s) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Barycentric c s (blend t (c i) x) where
  weight j := t * (if j = i then 1 else 0) + (1-t) * b.weight j
  nonneg := by
    intro j
    have ht : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hw : 0 ≤ b.weight j := b.nonneg j
    split_ifs <;> positivity
  supported := by
    intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [hji, b.supported j hj]
  mass := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, b.mass]
  first := by
    simp_rw [add_mul, mul_assoc]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, b.first, blend]
  second := by
    simp_rw [add_mul, mul_assoc]
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, b.second, blend]

theorem Barycentric.disk {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (w : Point) (r : ℝ)
    (hrod : ∀ i ∈ s, sqDist w (c i) ≤ r^2) : sqDist w x ≤ r^2 := by
  have hid := weighted_sqDist_identity Finset.univ b.weight c w x b.mass b.first b.second
  have hnonneg : 0 ≤ ∑ i, b.weight i * sqDist x (c i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (b.nonneg i) (by unfold sqDist; positivity)
  have hupper : (∑ i, b.weight i * sqDist w (c i)) ≤ r^2 := by
    calc
      _ ≤ ∑ i, b.weight i * r^2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ s
        · exact mul_le_mul_of_nonneg_left (hrod i hi) (b.nonneg i)
        · simp [b.supported i hi]
      _ = r^2 := by rw [← Finset.sum_mul, b.mass, one_mul]
  have hswap : sqDist x w = sqDist w x := by dsimp [sqDist]; ring
  rw [hswap] at hid
  linarith

omit [DecidableEq V] in
theorem Barycentric.height_balance {c : V → Point} {s : Finset V} {q : Point}
    (b : Barycentric c s q) (d : Point) :
    (∑ i, b.weight i * dot d (vsub (c i) q)) = 0 := by
  calc
    _ = d.1 * ((∑ i, b.weight i * (c i).1) - q.1 * (∑ i, b.weight i)) +
        d.2 * ((∑ i, b.weight i * (c i).2) - q.2 * (∑ i, b.weight i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [dot, vsub]
      ring
    _ = 0 := by rw [b.first, b.second, b.mass]; ring

theorem Barycentric.positive_height_zero {c : V → Point} {s : Finset V} {q : Point}
    (b : Barycentric c s q) (d : Point)
    (hn : ∀ i ∈ s, 0 ≤ dot d (vsub (c i) q)) {i : V} (hi : 0 < b.weight i) :
    dot d (vsub (c i) q) = 0 := by
  have hterms : ∀ j, 0 ≤ b.weight j * dot d (vsub (c j) q) := by
    intro j
    by_cases hj : j ∈ s
    · exact mul_nonneg (b.nonneg j) (hn j hj)
    · simp [b.supported j hj]
  have hle := Finset.single_le_sum (fun j _ => hterms j) (Finset.mem_univ i)
  rw [b.height_balance d] at hle
  have hz : b.weight i * dot d (vsub (c i) q) = 0 := le_antisymm hle (hterms i)
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi)

end FiniteBarycentric

theorem quadratic_derivative_nonneg (D N : ℝ) (hN : 0 ≤ N)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2*t*D+t^2*N) : 0 ≤ D := by
  by_contra hn
  have hD : D < 0 := lt_of_not_ge hn
  let t := min 1 (-D/(N+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htbound : t*(N+1) ≤ -D :=
    (le_div_iff₀ (by linarith : 0<N+1)).1 (min_le_right _ _)
  have hsmall : 2*D+t*N < 0 := by linarith
  have hneg := mul_neg_of_pos_of_neg ht hsmall
  have hnonneg := h t ht.le ht1
  nlinarith

/-- A nonzero normal and two different points on one of its level lines
turn side determinants into signed normal heights. -/
theorem normal_orient_identity (d a b c q : Point)
    (ha : dot d (vsub a q) = 0) (hb : dot d (vsub b q) = 0) :
    sqNorm d * orient a b c = cross (vsub b a) d * dot d (vsub c q) := by
  have h1 : dot (vsub b a) d = 0 := by
    dsimp [dot, vsub] at ha hb ⊢
    linarith
  have h2 : dot d (vsub q a) = 0 := by dsimp [dot, vsub] at ha ⊢; linarith
  have hid : sqNorm d * orient a b c =
      cross (vsub b a) d * dot d (vsub c q) +
      cross (vsub b a) d * dot d (vsub q a) +
      dot (vsub b a) d * cross d (vsub c a) := by
    dsimp [sqNorm, orient, cross, dot, vsub]
    ring
  rw [h1, h2] at hid
  simpa using hid

theorem opposite_sides_not_both_above {d a b c e q : Point}
    (hd : d ≠ (0,0)) (ha : dot d (vsub a q) = 0) (hb : dot d (vsub b q) = 0)
    (hc : 0 ≤ dot d (vsub c q)) (he : 0 ≤ dot d (vsub e q))
    (hside : orient a b c * orient a b e < 0) : False := by
  have hidc := normal_orient_identity d a b c q ha hb
  have hide := normal_orient_identity d a b e q ha hb
  have hnegative := mul_neg_of_pos_of_neg (sq_pos_of_pos (sqNorm_pos d hd)) hside
  have hnonneg := mul_nonneg (sq_nonneg (cross (vsub b a) d)) (mul_nonneg hc he)
  have heq : (sqNorm d)^2 * (orient a b c * orient a b e) =
      (cross (vsub b a) d)^2 * (dot d (vsub c q) * dot d (vsub e q)) := by
    calc
      _ = (sqNorm d * orient a b c) * (sqNorm d * orient a b e) := by ring
      _ = _ := by rw [hidc, hide]; ring
  rw [heq] at hnegative
  exact (not_lt_of_ge hnonneg) hnegative

variable {R : ℝ} (P : StrictInput R)

def carrier : Set Point := ⋃ f : Face P, {x | Hull P.diagram.center f.val x}

theorem mem_carrier (x : Point) : x ∈ carrier P ↔ ∃ f : Face P, Hull P.diagram.center f.val x := by
  simp [carrier]

theorem carrier_compact : IsCompact (carrier P) :=
  isCompact_iUnion (fun f : Face P => hull_compact P.diagram.center f.val)

theorem site_mem_carrier (i : Vertex P) : P.diagram.center i ∈ carrier P := by
  obtain ⟨f, hf⟩ := vertex_has_face P i
  exact (mem_carrier P _).2 ⟨f, (site_in_face_iff P f i).2 (by
    simpa only [vertices_eq] using hf)⟩

theorem minimum_vertex_height (x q : Point)
    (hq : ∀ z ∈ carrier P, sqDist x q ≤ sqDist x z)
    (f : Face P) (b : Barycentric P.diagram.center f.val q)
    (i : Vertex P) (hi : i ∈ f.val) : 0 ≤ dot (vsub q x) (vsub (P.diagram.center i) q) := by
  apply quadratic_derivative_nonneg _ (sqNorm (vsub (P.diagram.center i) q)) (sqNorm_nonneg _)
  intro t ht0 ht1
  have hmin := hq (blend t (P.diagram.center i) q)
    ((mem_carrier P _).2 ⟨f, ⟨b.toward i hi t ht0 ht1⟩⟩)
  have hid : sqDist x (blend t (P.diagram.center i) q) - sqDist x q =
      2*t*dot (vsub q x) (vsub (P.diagram.center i) q) +
      t^2*sqNorm (vsub (P.diagram.center i) q) := by
    dsimp [sqDist, blend, dot, vsub, sqNorm]
    ring
  linarith

/-- A nearest point omitted by the carrier can only lie on an actual
outer vertex or actual outer edge.  This is the finite local replacement
for the topological assertion that a triangulated disk has no hidden hole. -/
theorem omitted_minimum_boundary (x q : Point) (hxq : q ≠ x)
    (hqmem : q ∈ carrier P) (hq : ∀ z ∈ carrier P, sqDist x q ≤ sqDist x z) :
    (∃ i : Vertex P, i ∈ P.diagram.toPreparedCover.boundaryOwners ∧ q = P.diagram.center i) ∨
    ∃ i j : Vertex P, i ≠ j ∧ boundaryEdge P s(i,j) ∧ Hull P.diagram.center {i,j} q := by
  obtain ⟨f, ⟨b⟩⟩ := (mem_carrier P q).1 hqmem
  let d := vsub q x
  have hd : d ≠ (0,0) := by
    intro h
    apply hxq
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
      (sub_eq_zero.mp (congrArg Prod.snd h))
  have hheight : ∀ i ∈ f.val, 0 ≤ dot d (vsub (P.diagram.center i) q) :=
    minimum_vertex_height P x q hq f b
  obtain ⟨i, hi⟩ := b.positive_exists
  have him : i ∈ f.val := b.mem_of_positive hi
  have hdi := b.positive_height_zero d hheight hi
  by_cases hsecond : ∃ j, j ≠ i ∧ 0 < b.weight j
  · obtain ⟨j, hji, hj⟩ := hsecond
    have hjm : j ∈ f.val := b.mem_of_positive hj
    have hdj := b.positive_height_zero d hheight hj
    have hsupport : ∀ k, k ≠ i → k ≠ j → b.weight k = 0 := by
      intro k hki hkj
      by_contra hkn
      have hk : 0 < b.weight k := lt_of_le_of_ne (b.nonneg k) (Ne.symm hkn)
      have hdk := b.positive_height_zero d hheight hk
      have hid := normal_orient_identity d (P.diagram.center i) (P.diagram.center j)
        (P.diagram.center k) q hdi hdj
      rw [hdk, mul_zero] at hid
      have hzero := (mul_eq_zero.mp hid).resolve_left (ne_of_gt (sqNorm_pos d hd))
      exact P.diagram.general_position.no_three i j k hji.symm hkj.symm hki.symm hzero
    let bp : Barycentric P.diagram.center {i,j} q := by
      refine { b with supported := ?_ }
      intro k hk
      have hne : k ≠ i ∧ k ≠ j := by simpa using hk
      exact hsupport k hne.1 hne.2
    have hboundary : boundaryEdge P s(i,j) := by
      by_contra hnot
      obtain ⟨g, hgf, hgi, hgj⟩ : ∃ g : Face P, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
        rcases Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension.face_pair_boundary_or_second
          P.diagram.normalizedCover f him hjm hji.symm with hunit | hother
        · exact (hnot ((boundary_pair_iff P i j hji.symm).2 hunit)).elim
        · exact hother
      let bg : Barycentric P.diagram.center g.val q := by
        refine { b with supported := ?_ }
        intro k hk
        exact hsupport k (fun hki => hk (hki ▸ hgi)) (fun hkj => hk (hkj ▸ hgj))
      obtain ⟨k, hk, hki, hkj⟩ := face_exists_third_label f i j
      obtain ⟨l, hl, hli, hlj⟩ := face_exists_third_label g i j
      have hfset := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hji.symm hki.symm hkj.symm him hjm hk
      have hgset := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members g hji.symm hli.symm hlj.symm hgi hgj hl
      have hkl : k ≠ l := by
        intro hkl
        apply hgf
        apply Subtype.ext
        rw [hgset, hfset, hkl]
      have hkg : k ∉ g.val := by rw [hgset]; simp [hki, hkj, hkl]
      have hlf : l ∉ f.val := by rw [hfset]; simp [hli, hlj, hkl.symm]
      have hside := shared_edge_opposite_sides P f g hji.symm him hjm hk hkg hgi hgj hl hlf
      exact opposite_sides_not_both_above hd hdi hdj (hheight k hk)
        (minimum_vertex_height P x q hq g bg l hl) hside
    exact Or.inr ⟨i, j, hji.symm, hboundary, ⟨bp⟩⟩
  · have hzero : ∀ j, j ≠ i → b.weight j = 0 := by
      intro j hji
      have hn : ¬ 0 < b.weight j := fun h => hsecond ⟨j, hji, h⟩
      exact le_antisymm (le_of_not_gt hn) (b.nonneg j)
    have hqi := b.eq_site_of_single_support i hzero
    have hiouter : i ∈ P.diagram.toPreparedCover.boundaryOwners := by
      by_contra hiinner
      have hneg : vsmul (-1) d ≠ (0,0) := by
        intro h
        apply hd
        apply Prod.ext
        · have := congrArg Prod.fst h; dsimp [vsmul] at this ⊢; linarith
        · have := congrArg Prod.snd h; dsimp [vsmul] at this ⊢; linarith
      obtain ⟨a, hia, hinc⟩ := inner_neighbor_increasing P i hiinner (vsmul (-1) d) hneg
      obtain ⟨g, hig, hag⟩ := edge_faces_nonempty P hia
      have hig' : i ∈ g.val := by simpa only [vertices_eq] using hig
      have hag' : a ∈ g.val := by simpa only [vertices_eq] using hag
      obtain ⟨bg⟩ := (site_in_face_iff P g i).2 hig'
      have hge := minimum_vertex_height P x q hq g (by simpa only [hqi] using bg) a hag'
      dsimp only [d] at hinc hge
      rw [hqi] at hinc hge
      dsimp [dot, vsmul, vsub] at hinc hge
      nlinarith
    exact Or.inl ⟨i, hiouter, hqi⟩

/-- The entire central margin lies in the *full actual* straight carrier. -/
theorem central_mem_carrier (x : Point) (hmargin : length x + 2*P.rho < 1) :
    x ∈ carrier P := by
  have hxunit : inUnitDisk x := by
    rw [unitDisk_iff]
    have hn := length_nonneg x
    have hs := length_sq x
    have hr := P.rho_nonneg
    nlinarith
  obtain ⟨i, hi⟩ := P.diagram.cover.2 x hxunit
  have hne : (carrier P).Nonempty := ⟨P.diagram.center i, site_mem_carrier P i⟩
  obtain ⟨q, hq, hmin⟩ := (carrier_compact P).exists_isMinOn hne
    (show ContinuousOn (fun z : Point => sqDist x z) (carrier P) by fun_prop [sqDist])
  have hmin' : ∀ z ∈ carrier P, sqDist x q ≤ sqDist x z := isMinOn_iff.mp hmin
  have hqdist : sqDist x q ≤ P.rho^2 := (hmin' _ (site_mem_carrier P i)).trans hi
  have hqnear : length (vsub q x) ≤ P.rho := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg hqdist
  by_cases heq : q = x
  · simpa only [heq] using hq
  · rcases omitted_minimum_boundary P x q heq hq hmin' with
      ⟨j, hj, hqj⟩ | ⟨j, k, hjk, hb, ⟨b⟩⟩
    · have hfar := boundary_center_far P.diagram.cover hj
      have htri := length_vsub_triangle q x (0,0)
      rw [length_vsub_zero, length_vsub_zero, hqj] at htri
      rw [hqj] at hqnear
      linarith
    · obtain ⟨w, hw, hwj, hwk⟩ := (boundary_pair_iff P j k hjk).1 hb
      have hrod : ∀ a ∈ ({j,k} : Finset (Vertex P)), sqDist w (P.diagram.center a) ≤ P.rho^2 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact cell_distance_le P.diagram.cover hwj
        · exact cell_distance_le P.diagram.cover hwk
      have hwq := length_le_radius_of_sqDist_le P.rho_nonneg (b.disk w P.rho hrod)
      have htri1 := length_vsub_triangle w q x
      have htri2 := length_vsub_triangle w x (0,0)
      rw [length_vsub_zero, length_vsub_zero] at htri2
      have hwlen : length w = 1 := by nlinarith [length_sq w, length_nonneg w]
      rw [hwlen] at htri2
      linarith

/-- A face containing a sufficiently central point has three inner sites.
The common radius-rho witness is used once for the whole face. -/
theorem central_face_inner (x : Point) (hmargin : length x + 3*P.rho < 1)
    (f : Face P) (b : Barycentric P.diagram.center f.val x) :
    ∀ i ∈ f.val, i ∉ P.diagram.toPreparedCover.boundaryOwners := by
  intro i hi houter
  have hfar := boundary_center_far P.diagram.cover houter
  have hwx := length_le_radius_of_sqDist_le P.rho_nonneg
    (b.disk (P.facePoint f) P.rho (fun j hj => P.face_rods f hj))
  have hiw : length (vsub (P.diagram.center i) (P.facePoint f)) ≤ P.rho := by
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hi)
  have htri1 := length_vsub_triangle (P.diagram.center i) (P.facePoint f) x
  have htri2 := length_vsub_triangle (P.diagram.center i) x (0,0)
  rw [length_vsub_zero, length_vsub_zero] at htri2
  linarith

theorem central_actual_inner_face (x : Point) (hmargin : length x + 3*P.rho < 1) :
    ∃ f : Face P, Hull P.diagram.center f.val x ∧
      ∀ i ∈ f.val, i ∉ P.diagram.toPreparedCover.boundaryOwners := by
  have hmargin' : length x + 2*P.rho < 1 := by linarith [P.rho_nonneg]
  obtain ⟨f, ⟨b⟩⟩ := (mem_carrier P x).1 (central_mem_carrier P x hmargin')
  exact ⟨f, ⟨b⟩, central_face_inner P x hmargin f b⟩

theorem originFace_exists : Nonempty P.OriginFace := by
  have hsmall : 3*P.rho < 1 := by
    have h := P.below_threshold
    norm_num [thresholdU] at h
    linarith
  obtain ⟨f, ⟨b⟩, hf⟩ := central_actual_inner_face P (0,0) (by simpa [length, sqNorm] using hsmall)
  have hsum (g : Vertex P → ℝ) : (∑ i ∈ f.val, b.weight i * g i) = ∑ i, b.weight i * g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [b.supported i hi, zero_mul]
  refine ⟨{ face := f
            inner := ?_
            weight := b.weight
            nonnegative := fun i _ => b.nonneg i
            mass := ?_
            barycenter_x := ?_
            barycenter_y := ?_ }⟩
  · intro i hi
    simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites, hf i hi]
  · simpa using (hsum (fun _ => 1)).trans (by simpa using b.mass)
  · exact (hsum (fun i => (P.diagram.center i).1)).trans b.first
  · exact (hsum (fun i => (P.diagram.center i).2)).trans b.second

end
end DiskCovering.N18.Lower.Classification.ActualDisk
