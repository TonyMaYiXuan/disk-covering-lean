module

public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

namespace DiskCovering.N5.Lower.Geometry
open DiskCovering.Geometry.Basic (dot length sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryPartition DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryRegularity
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialFaceExtension
open scoped BigOperators

noncomputable section

private theorem short_arc {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (hc : covers n c R) (hR : R < 1) (i : Fin n) {a b : ℝ} (hab : a ≤ b)
    (hown : ∀ u ∈ Set.Icc a b, VoronoiCell c i (boundaryPoint u)) :
    b - a < 1 / 2 := by
  by_contra hnot
  have ha := hown a ⟨le_rfl, hab⟩
  have hv := hown (a + 1 / 2) ⟨by linarith, by linarith⟩
  have hsin := boundary_arc_sine_le hc i (u := a) (v := a + 1 / 2)
    (by linarith) (by linarith) ha hv
  have heq : Real.pi * (a + 1 / 2 - a) = Real.pi / 2 := by ring
  rw [heq, Real.sin_pi_div_two] at hsin
  linarith

private theorem partition_length {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (h : NormalizedCover c R) (hR : R < 1) (P : BoundaryPartition c) :
    3 ≤ P.cuts.length := by
  have htwo := P.cuts_lower
  by_contra hnot
  have hlen : P.cuts.length = 2 := by omega
  let i : Fin (P.cuts.length - 1) := ⟨0, by omega⟩
  have h0 : P.cuts.get ⟨0, by omega⟩ = 0 := P.first_cut_zero
  have h1 : P.cuts.get ⟨1, by omega⟩ = 1 := by
    have hidx : (⟨1, by omega⟩ : Fin P.cuts.length) =
        ⟨P.cuts.length - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx]
    exact P.last_cut_one
  have hown (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      VoronoiCell c (P.gapOwner i) (boundaryPoint u) := by
    apply P.closed_gap_owner i (show i.val + 1 < P.cuts.length by dsimp [i]; omega)
    simpa only [i, Fin.val_mk, zero_add, h0, h1] using hu
  have hbad := short_arc h.covering hR (P.gapOwner i) (by norm_num : (0 : ℝ) ≤ 1) hown
  norm_num at hbad

/-- Each actual owner interval is short and its half-angle is bounded by the covering radius. -/
theorem five_cycle_halfArc_le {c : Fin 5 → Point} {R : ℝ}
    (C : BoundaryCycle c) (hc : covers 5 c R) (hR : R < 1) (i : Fin C.count) :
    C.halfArc i ≤ Real.arcsin R := by
  have hspan := short_arc hc hR (C.owner i) (sub_nonneg.mp (C.arc_span_pos i).le) (C.owns_arc i)
  have hsin := boundary_arc_sine_le hc (C.owner i) (sub_nonneg.mp (C.arc_span_pos i).le)
    hspan.le (C.arc_endpoints i).1 (C.arc_endpoints i).2
  have ha := Real.arcsin_le_arcsin hsin
  have hh := mul_lt_mul_of_pos_left hspan Real.pi_pos
  rw [Real.arcsin_sin (by linarith [show 0 < Real.pi * (C.turns i.succ - C.turns i.castSucc) from C.halfArc_pos i, Real.pi_pos])
    (by linarith)] at ha
  exact ha

/-- A normalized five-disk cover with radius below the four-disk boundary threshold
has a genuine boundary cycle using every label. -/
theorem five_boundary_cycle {c : Fin 5 → Point} {R : ℝ}
    (h : NormalizedCover c R) (hR : R < Real.sin (Real.pi / 4)) :
    ∃ C : BoundaryCycle c, C.count = 5 := by
  have hR1 : R < 1 := hR.trans_le (Real.sin_le_one _)
  have hcap : Real.arcsin R < Real.pi / 4 := by
    have ha := Real.arcsin_lt_arcsin (by linarith [h.covering.1])
      hR (Real.sin_le_one _)
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ha
    exact ha
  have ha0 : 0 ≤ Real.arcsin R := Real.arcsin_nonneg.mpr h.covering.1
  let η := (Real.arcsin R / Real.pi + 1 / 4) / 2
  have hlt : Real.arcsin R / Real.pi < 1 / 4 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 / 4 := by dsimp [η]; linarith
  have hηa : Real.arcsin R < Real.pi * η := by
    have hx : Real.arcsin R / Real.pi < η := by dsimp [η]; linarith
    rw [div_lt_iff₀ Real.pi_pos] at hx
    simpa only [mul_comm] using hx
  have hηπ : Real.pi * η ≤ Real.pi / 2 := by
    have hh := mul_lt_mul_of_pos_left hη1 Real.pi_pos
    linarith [Real.pi_pos]
  have hηsin : R < Real.sin (Real.pi * η) := by
    have H := Real.strictMonoOn_sin
      (show Real.arcsin R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show Real.pi * η ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [mul_pos Real.pi_pos hη0, Real.pi_pos], hηπ⟩)
      hηa
    rwa [Real.sin_arcsin (by linarith [h.covering.1]) hR1.le] at H
  obtain ⟨P⟩ := boundaryPartition_exists_of_sin_bound h hη0 hη1 hηsin
  obtain ⟨C⟩ := boundaryCycle_of_partition h P (partition_length h hR1 P)
  have hup : C.count ≤ 5 := by
    simpa using Fintype.card_le_of_injective C.owner C.owner_injective
  have hsum : Real.pi ≤ (C.count : ℝ) * Real.arcsin R := calc
    Real.pi = ∑ i, C.halfArc i := C.halfArc_sum.symm
    _ ≤ ∑ _i : Fin C.count, Real.arcsin R :=
      Finset.sum_le_sum (fun i _ => five_cycle_halfArc_le C h.covering hR1 i)
    _ = (C.count : ℝ) * Real.arcsin R := by simp
  have hlo : 5 ≤ C.count := by
    by_contra hn
    have hnat : C.count ≤ 4 := by omega
    have hreal : (C.count : ℝ) ≤ 4 := by exact_mod_cast hnat
    linarith [mul_le_mul_of_nonneg_right hreal ha0]
  exact ⟨C, le_antisymm hup hlo⟩

private theorem shared_boundary_switch {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : 3 ≤ C.count)
    {i j : Fin C.count} (hij : i ≠ j) {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell c (C.owner i) p) (hj : VoronoiCell c (C.owner j) p) :
    ∃ k, p = C.switch k ∧ ((i = k ∧ j = C.next k) ∨ (j = k ∧ i = C.next k)) := by
  obtain ⟨k, hpk⟩ := C.shared_unit_point_is_switch h (C.owner_injective.ne hij) hp hi hj
  have hs := boundary_switch_owners h (C.neighbor_labels_ne (by omega) k)
    (C.switch_unit k) (C.switch_cells k).1 (C.switch_cells k).2
  have hn := hs (C.owner i) (by simpa only [hpk] using hi)
  have hm := hs (C.owner j) (by simpa only [hpk] using hj)
  rcases hn with hn | hn <;> rcases hm with hm | hm
  · exact (hij (C.owner_injective (hn.trans hm.symm))).elim
  · exact ⟨k, hpk, Or.inl ⟨C.owner_injective hn, C.owner_injective hm⟩⟩
  · exact ⟨k, hpk, Or.inr ⟨C.owner_injective hm, C.owner_injective hn⟩⟩
  · exact (hij (C.owner_injective (hn.trans hm.symm))).elim

private theorem consecutive_pair_boundary_unique {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : 3 ≤ C.count)
    (i : Fin C.count) {p : Point} (hp : sqNorm p = 1)
    (hi : VoronoiCell c (C.owner i) p) (hj : VoronoiCell c (C.owner (C.next i)) p) :
    p = C.switch i := by
  have hij := (C.next_ne_self (by omega) i).symm
  obtain ⟨k, hk, hs | hs⟩ := shared_boundary_switch C h hcount hij hp hi hj
  · exact hk.trans (congrArg C.switch hs.1.symm)
  · exact (C.next_next_ne_self hcount i (by rw [hs.1, ← hs.2])).elim

private theorem cycle_pair_has_inner_triple {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : 3 ≤ C.count)
    (i : Fin C.count) :
    ∃ q k, k ≠ C.owner i ∧ k ≠ C.owner (C.next i) ∧
      VoronoiCell c (C.owner i) q ∧ VoronoiCell c (C.owner (C.next i)) q ∧
      VoronoiCell c k q := by
  let j := C.next i
  let p := C.switch i
  have hij : C.owner i ≠ C.owner j := C.neighbor_labels_ne (by omega) i
  have hcentersUnit : ∀ k, inUnitDisk (c k) := by
    intro k
    apply (unitDisk_iff (c k)).mpr
    nlinarith [h.radial_wall k, sq_nonneg R]
  obtain ⟨hi, hj⟩ := C.switch_cells i
  have hp := C.switch_unit i
  have howners := boundary_switch_owners h hij hp hi hj
  obtain ⟨q, _, _, _, qMinus, qPlus, a, _, _, _, hminus, hplus,
    hminusI, hminusJ, hplusI, hplusJ, _, _, _⟩ :=
    boundary_pair_tie_lies_on_nontrivial_shared_edge c h.distinct
      hcentersUnit hij hp hi hj howners
  obtain ⟨pmin, pmax, hminI, hminJ, hmaxI, hmaxJ, hext⟩ :=
    shared_pair_cell_projection_extrema c ⟨p, hi, hj⟩
  have hstrict : dot (pairNormal (c (C.owner i)) (c (C.owner j))) pmin <
      dot (pairNormal (c (C.owner i)) (c (C.owner j))) pmax := by
    have hlow := (hext qMinus hminusI hminusJ).1
    have hhigh := (hext qPlus hplusI hplusJ).2
    linarith
  have hne : pmin ≠ pmax := fun heq => (ne_of_lt hstrict) (congrArg _ heq)
  have hminCase := shared_pair_min_projection_has_boundary_or_third_owner
    c h.distinct hij hminI hminJ (fun x hxi hxj => (hext x hxi hxj).1)
  have hmaxCase := shared_pair_max_projection_has_boundary_or_third_owner
    c h.distinct hij hmaxI hmaxJ (fun x hxi hxj => (hext x hxi hxj).2)
  rcases hminCase with hminBoundary | ⟨k, hki, hkj, hk⟩
  · rcases hmaxCase with hmaxBoundary | ⟨k, hki, hkj, hk⟩
    · have hmin := consecutive_pair_boundary_unique C h hcount i hminBoundary hminI hminJ
      have hmax := consecutive_pair_boundary_unique C h hcount i hmaxBoundary hmaxI hmaxJ
      exact (hne (hmin.trans hmax.symm)).elim
    · exact ⟨pmax, k, hki, hkj, hmaxI, hmaxJ, hk⟩
  · exact ⟨pmin, k, hki, hkj, hminI, hminJ, hk⟩

private theorem diagonal_has_second_face {n : ℕ} {c : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : 3 ≤ C.count)
    (f : VoronoiFace c) {i j : Fin C.count} (hij : i ≠ j)
    (hi : C.owner i ∈ f.val) (hj : C.owner j ∈ f.val)
    (hfor : C.next i ≠ j) (hback : C.next j ≠ i) :
    ∃ g : VoronoiFace c, g ≠ f ∧ C.owner i ∈ g.val ∧ C.owner j ∈ g.val := by
  rcases face_pair_boundary_or_second h f hi hj (C.owner_injective.ne hij) with
    ⟨p, hp, hpi, hpj⟩ | hsecond
  · obtain ⟨k, _, hpair | hpair⟩ := shared_boundary_switch C h hcount hij hp hpi hpj
    · exact (hfor (by rw [hpair.1, hpair.2])).elim
    · exact (hback (by rw [hpair.1, hpair.2])).elim
  · exact hsecond

/-- Labels of a five-owner boundary cycle with a fixed index type. -/
def cycleOwner {c : Fin 5 → Point} (C : BoundaryCycle c) (hcount : C.count = 5)
    (i : Fin 5) : Fin 5 :=
  C.owner (Fin.cast hcount.symm i)

theorem cycleOwner_bijective {c : Fin 5 → Point} (C : BoundaryCycle c) (hcount : C.count = 5) :
    Function.Bijective (cycleOwner C hcount) :=
  ⟨C.owner_injective.comp (Fin.cast_injective _),
    Finite.surjective_of_injective (C.owner_injective.comp (Fin.cast_injective _))⟩

private theorem cycle_next_cast {c : Fin 5 → Point} (C : BoundaryCycle c) (hcount : C.count = 5)
    (i : Fin 5) : C.next (Fin.cast hcount.symm i) = Fin.cast hcount.symm (i + 1) := by
  apply Fin.ext
  change (i.val + 1) % C.count = (i.val + 1) % 5
  rw [hcount]

private theorem diagonal_in_fixed_cycle {c : Fin 5 → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : C.count = 5)
    (f : VoronoiFace c) {i : Fin 5}
    (hi : cycleOwner C hcount i ∈ f.val) (hj : cycleOwner C hcount (i + 2) ∈ f.val) :
    ∃ g : VoronoiFace c, g ≠ f ∧ cycleOwner C hcount i ∈ g.val ∧
      cycleOwner C hcount (i + 2) ∈ g.val := by
  have hne : ∀ k : Fin 5, k ≠ k + 2 := by decide +kernel
  have hfor : ∀ k : Fin 5, k + 1 ≠ k + 2 := by decide +kernel
  have hback : ∀ k : Fin 5, (k + 2) + 1 ≠ k := by decide +kernel
  exact diagonal_has_second_face C h (by omega) f ((Fin.cast_injective _).ne (hne i)) hi hj
    (by rw [cycle_next_cast C hcount]; exact (Fin.cast_injective _).ne (hfor i))
    (by rw [cycle_next_cast C hcount]; exact (Fin.cast_injective _).ne (hback i))

private theorem exists_third_label {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (f : VoronoiFace c) (i j : Fin 5)
    (_hi : cycleOwner C hcount i ∈ f.val) (_hj : cycleOwner C hcount j ∈ f.val) :
    ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ cycleOwner C hcount k ∈ f.val := by
  classical
  by_contra H
  push Not at H
  have hsub : f.val ⊆ {cycleOwner C hcount i, cycleOwner C hcount j} := by
    intro x hx
    obtain ⟨k, rfl⟩ := (cycleOwner_bijective C hcount).2 x
    by_cases hki : k = i
    · subst k; simp
    by_cases hkj : k = j
    · subst k; simp
    exact (H k hki hkj hx).elim
  have hh := Finset.card_le_card hsub
  rw [f.card] at hh
  exact (by
    have hcard : ({cycleOwner C hcount i, cycleOwner C hcount j} : Finset (Fin 5)).card ≤ 2 := by
      simpa using (Finset.card_insert_le (a := cycleOwner C hcount i)
        ({cycleOwner C hcount j} : Finset (Fin 5)))
    omega : False)

private theorem face_eq_of_labels {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (f : VoronoiFace c) {i j k : Fin 5}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : cycleOwner C hcount i ∈ f.val) (hj : cycleOwner C hcount j ∈ f.val)
    (hk : cycleOwner C hcount k ∈ f.val) :
    f.val = {cycleOwner C hcount i, cycleOwner C hcount j, cycleOwner C hcount k} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.insert_subset_iff.mpr ⟨hj,
      Finset.singleton_subset_iff.mpr hk⟩⟩
  · rw [f.card]
    have H := (cycleOwner_bijective C hcount).1
    simp [H.ne hij, H.ne hjk, H.ne hik]

private theorem face_has_cyclic_triple {c : Fin 5 → Point} (C : BoundaryCycle c)
    (hcount : C.count = 5) (f : VoronoiFace c) {i j k : Fin 5}
    (hf : f.val = {cycleOwner C hcount i, cycleOwner C hcount j, cycleOwner C hcount k})
    (ha : ∃ l : Fin 5, ({i,j,k} : Finset (Fin 5)) = {l,l + 2,l + 4}) :
    ∃ l : Fin 5, ∃ p, VoronoiCell c (cycleOwner C hcount l) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 2)) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 4)) p := by
  classical
  obtain ⟨l, hl⟩ := ha
  have hfimage : f.val = ({i,j,k} : Finset (Fin 5)).image (cycleOwner C hcount) := by
    simpa using hf
  have himage : f.val =
      {cycleOwner C hcount l, cycleOwner C hcount (l+2), cycleOwner C hcount (l+4)} := by
    rw [hfimage, hl]
    simp
  obtain ⟨p, hp⟩ := ((mem_voronoiFaces_iff c f.val).1 f.prop).2
  exact ⟨l, p, hp _ (by rw [himage]; simp), hp _ (by rw [himage]; simp),
    hp _ (by rw [himage]; simp)⟩

private theorem ear_has_cyclic_triple {c : Fin 5 → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : C.count = 5)
    (f : VoronoiFace c) (i : Fin 5)
    (hf : f.val = {cycleOwner C hcount i, cycleOwner C hcount (i + 2),
      cycleOwner C hcount (i + 1)}) :
    ∃ l : Fin 5, ∃ p, VoronoiCell c (cycleOwner C hcount l) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 2)) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 4)) p := by
  classical
  obtain ⟨g, hgf, hi, hj⟩ := diagonal_in_fixed_cycle C h hcount f
    (i := i) (by rw [hf]; simp) (by rw [hf]; simp)
  obtain ⟨k, hki, hkj, hk⟩ := exists_third_label C hcount g i (i + 2) hi hj
  have hne : ∀ m : Fin 5, m ≠ m + 2 := by decide +kernel
  have hg := face_eq_of_labels C hcount g (hne i) hkj.symm hki.symm hi hj hk
  have hkm : k ≠ i + 1 := by
    intro heq
    exact hgf (Subtype.ext (by rw [hg, hf, heq]))
  have H : ∀ i k : Fin 5, k ≠ i → k ≠ i + 2 → k ≠ i + 1 →
      ∃ l : Fin 5, ({i,i + 2,k} : Finset (Fin 5)) = {l,l + 2,l + 4} := by decide +kernel
  exact face_has_cyclic_triple C hcount g hg (H i k hki hkj hkm)

/-- An actual five-owner cover has a three-cell face whose owners have cyclic
gaps 2, 2, 1. The diagonal of an ear forces a second incident face. -/
theorem five_cycle_has_middle_face {c : Fin 5 → Point} {R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hcount : C.count = 5) :
    ∃ l : Fin 5, ∃ p, VoronoiCell c (cycleOwner C hcount l) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 2)) p ∧
      VoronoiCell c (cycleOwner C hcount (l + 4)) p := by
  classical
  let i : Fin C.count := Fin.cast hcount.symm (0 : Fin 5)
  have hnext : C.next i = Fin.cast hcount.symm (1 : Fin 5) := by
    simpa only [i, zero_add] using cycle_next_cast C hcount (0 : Fin 5)
  obtain ⟨p, k, hki, hkj, hi, hj, hk⟩ := cycle_pair_has_inner_triple C h (by omega) i
  have hi0 : VoronoiCell c (cycleOwner C hcount 0) p := hi
  have hj1 : VoronoiCell c (cycleOwner C hcount 1) p := by
    simpa only [hnext, cycleOwner] using hj
  obtain ⟨m, rfl⟩ := (cycleOwner_bijective C hcount).2 k
  have hm0 : m ≠ 0 := (fun heq => hki (congrArg (cycleOwner C hcount) heq))
  have hm1 : m ≠ 1 := by
    intro heq
    apply hkj
    rw [heq, hnext]
    rfl
  have hInj := (cycleOwner_bijective C hcount).1
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces c h.no_three_collinear
    (hInj.ne (show (0 : Fin 5) ≠ 1 by decide +kernel))
    (hInj.ne hm1.symm) (hInj.ne hm0.symm) hi0 hj1 hk
  have H : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → k = 2 ∨ k = 3 ∨ k = 4 := by decide +kernel
  rcases H m hm0 hm1 with rfl | rfl | rfl
  · apply ear_has_cyclic_triple C h hcount f 0
    rw [hf]
    norm_num
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact face_has_cyclic_triple C hcount f hf (by decide +kernel)
  · apply ear_has_cyclic_triple C h hcount f 4
    rw [hf]
    change ({cycleOwner C hcount 0, cycleOwner C hcount 1, cycleOwner C hcount 4} :
      Finset (Fin 5)) = {cycleOwner C hcount 4, cycleOwner C hcount 1, cycleOwner C hcount 0}
    ext j
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

end
end DiskCovering.N5.Lower.Geometry
