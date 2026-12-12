module

public import DiskCovering.N29.Lower.Classification.CappedMinimum
public import DiskCovering.Geometry.Circle.CircleIntersection
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (blend blend_distance_difference sqDist_pos sqNorm sqNorm_scale unitDisk_iff vsmul)
open Set Filter
open scoped Topology

/-- A finite set of centers cannot cover even one diameter at radius zero. -/
theorem cover_radius_pos {n : ℕ} {d : Fin n → Point} {r : ℝ} (hc : covers n d r) : 0 < r := by
  by_contra! hn
  have hr := le_antisymm hn hc.1
  subst r
  apply (Icc_infinite (zero_lt_one : (0:ℝ) < 1))
  apply (finite_range (fun i => (d i).1)).subset
  intro t ht
  have hsq : t^2 ≤ 1 := (sq_le_one_iff₀ ht.1).mpr ht.2
  have htd : inUnitDisk (t,0) := by simpa [inUnitDisk,sqDist] using hsq
  obtain ⟨i, hi⟩ := hc.2 (t,0) htd
  change Geometry.Radial.RadialCapCore.sqDist (t,0) (d i) ≤ (0:ℝ)^2 at hi
  have he : Geometry.Radial.RadialCapCore.sqDist (t,0) (d i) = 0 := le_antisymm
    (by simpa using hi) (Geometry.Radial.RadialCapCore.sqDist_nonneg _ _)
  exact ⟨i, (congrArg Prod.fst ((Geometry.Radial.RadialCapCore.sqDist_eq_zero_iff _ _).mp he)).symm⟩

abbrev Rim := {p : Point // sqNorm p = 1}

theorem compact_rim : IsCompact {p : Point | sqNorm p = 1} := by
  apply compact_disk.of_isClosed_subset
  · apply isClosed_eq _ continuous_const
    fun_prop [sqNorm]
  · intro p hp
    exact (unitDisk_iff p).mpr (le_of_eq hp)

def WeakOwner {n : ℕ} (d : Fin n → Point) (i : Fin n) : Prop :=
  ∃ p : Rim, ∀ j, sqDist p.val (d i) ≤ sqDist p.val (d j)

def StrictOwner {n : ℕ} (d : Fin n → Point) (i : Fin n) : Prop :=
  ∃ p : Rim, ∀ j, j ≠ i → sqDist p.val (d i) < sqDist p.val (d j)

theorem StrictOwner.weak {n : ℕ} {d : Fin n → Point} {i : Fin n} :
    StrictOwner d i → WeakOwner d i := by
  rintro ⟨p, hp⟩
  refine ⟨p, fun j => ?_⟩
  by_cases h : j = i
  · simp [h]
  · exact (hp j h).le

def shrink {n : ℕ} (s : ℝ) (d : Fin n → Point) := fun i => vsmul s (d i)

/-- Draw the segment from the site to an exterior point in its full-plane
Voronoi cell. At all interior segment parameters every comparison is strict:
the affine distance difference is strict at the site itself. -/
theorem strictOwner_of_exterior {n : ℕ} {d : Fin n → Point} {i : Fin n} {v : Point}
    (inside : sqNorm (d i) < 1) (distinct : Function.Injective d) (hout : 1 < sqNorm v)
    (near : ∀ j, sqDist v (d i) ≤ sqDist v (d j)) : StrictOwner d i := by
  let line := fun t : ℝ => blend t v (d i)
  have cont : Continuous (fun t => sqNorm (line t)) := by
    dsimp only [line]
    fun_prop [sqNorm, blend]
  have h0 : sqNorm (line 0) < 1 := by simpa [line, blend] using inside
  have h1 : 1 < sqNorm (line 1) := by simpa [line, blend] using hout
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (zero_le_one : (0:ℝ) ≤ 1)
    cont.continuousOn ⟨h0,h1⟩
  refine ⟨⟨line t,he⟩, ?_⟩
  intro j hji
  have hsite : sqDist (d i) (d i) - sqDist (d i) (d j) < 0 := by
    have hpos := sqDist_pos (distinct.ne hji.symm)
    simpa [sqDist] using neg_neg_of_pos hpos
  have hs := blend_distance_difference t v (d i) (d i) (d j)
  have ha := mul_nonpos_of_nonneg_of_nonpos ht.1.le (sub_nonpos.mpr (near j))
  have hb := mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hsite
  change sqDist (blend t v (d i)) (d i) < sqDist (blend t v (d i)) (d j)
  linarith

/-- Every weak boundary winner after a common contraction was already strictly
nearest on the original circle, including configurations with multiple ties. -/
theorem weak_shrink_implies_strict {n : ℕ} {d : Fin n → Point} {i : Fin n} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hin : sqNorm (d i) < 1) (hd : Function.Injective d)
    (hw : WeakOwner (shrink s d) i) : StrictOwner d i := by
  obtain ⟨p, hp⟩ := hw
  let v := vsmul s⁻¹ p.val
  have hscale : vsmul s v = p.val := by
    ext <;> dsimp [v, vsmul] <;> field_simp [hs.ne']
  have hvinv : 1 < s⁻¹ := (one_lt_inv₀ hs).mpr hs1
  have hv : 1 < sqNorm v := by
    rw [show sqNorm v = s⁻¹^2 * sqNorm p.val from sqNorm_scale _ _, p.property, mul_one]
    nlinarith [mul_pos (sub_pos.mpr hvinv) (show 0 < s⁻¹+1 by linarith)]
  apply strictOwner_of_exterior hin hd hv
  intro j
  have h := hp j
  change sqDist p.val (vsmul s (d i)) ≤ sqDist p.val (vsmul s (d j)) at h
  rw [← hscale, sqDist_scale, sqDist_scale] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp h

private theorem weak_closed {n : ℕ} (i : Fin n) :
    IsClosed {e : Fin n → Point | WeakOwner e i} := by
  let : CompactSpace Rim := isCompact_iff_compactSpace.mp compact_rim
  let pairs : Set ((Fin n → Point) × Rim) :=
    ⋂ j, {v | sqDist v.2.val (v.1 i) ≤ sqDist v.2.val (v.1 j)}
  have hc : IsClosed pairs := by
    apply isClosed_iInter
    intro j
    apply isClosed_le <;> fun_prop [sqDist]
  have he : Prod.fst '' pairs = {e : Fin n → Point | WeakOwner e i} := by
    ext e
    constructor
    · rintro ⟨⟨d,p⟩, hp, rfl⟩
      exact ⟨p, Set.mem_iInter.mp hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨(e,p), Set.mem_iInter.mpr hp, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace _ hc

private theorem strict_open {n : ℕ} (i : Fin n) :
    IsOpen {e : Fin n → Point | StrictOwner e i} := by
  let patch (p : Rim) : Set (Fin n → Point) :=
    ⋂ j : {j : Fin n // j ≠ i}, {e | sqDist p.val (e i) < sqDist p.val (e j.val)}
  have ho : IsOpen (⋃ p, patch p) := by
    apply isOpen_iUnion
    intro p
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_lt <;> fun_prop [sqDist]
  have he : (⋃ p, patch p) = {e : Fin n → Point | StrictOwner e i} := by
    ext e
    simp [patch,StrictOwner]
  rwa [← he]

def StableOwners {n : ℕ} (d : Fin n → Point) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 1, 0 < s → s < 1 →
    ∀ᶠ e in 𝓝 (shrink s d), ∀ i, (WeakOwner e i ↔ StrictOwner d i) ∧
      (StrictOwner e i ↔ StrictOwner d i)

/-- Compactness of the circle gives an open perturbation neighborhood for each
fixed contraction. Positive witnesses and all excluded labels persist jointly. -/
theorem stable_of_capped {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (h : CappedMinimum M n r d) : StableOwners d := by
  classical
  have hr := cover_radius_pos h.covering
  have interior (i : Fin n) : sqNorm (d i) < 1 := by
    linarith [h.radial_wall i, sq_pos_of_pos hr]
  have hsh : Continuous (fun s : ℝ => shrink s d) := by fun_prop [shrink,vsmul]
  have one : shrink 1 d = d := by funext i; simp [shrink,vsmul]
  have pos : ∀ᶠ s : ℝ in 𝓝 1, ∀ i, StrictOwner d i → StrictOwner (shrink s d) i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : StrictOwner d i
    · have hm : shrink 1 d ∈ {e | StrictOwner e i} := by simpa only [one, Set.mem_ofPred_eq] using hi
      have ev : ∀ᶠ s : ℝ in 𝓝 1, StrictOwner (shrink s d) i :=
        hsh.continuousAt (x := 1) ((strict_open i).mem_nhds hm)
      exact ev.mono (fun s hs _ => hs)
    · exact Filter.Eventually.of_forall (fun _ hp => False.elim (hi hp))
  filter_upwards [pos] with s hs
  intro hs0 hs1
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : StrictOwner d i
  · have ev := (strict_open i).eventually_mem (hs i hi)
    filter_upwards [ev] with e he
    exact ⟨⟨fun _ => hi, fun _ => StrictOwner.weak he⟩, ⟨fun _ => hi, fun _ => he⟩⟩
  · have hn : ¬WeakOwner (shrink s d) i := fun hw =>
      hi (weak_shrink_implies_strict hs0 hs1 (interior i) h.distinct hw)
    have ev := (weak_closed i).isOpen_compl.eventually_mem hn
    filter_upwards [ev] with e he
    exact ⟨iff_of_false he hi, iff_of_false (fun hp => he (StrictOwner.weak hp)) hi⟩

end DiskCovering.N29.Lower.Classification
