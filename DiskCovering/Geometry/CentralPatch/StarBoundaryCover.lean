module

public import DiskCovering.Geometry.Circle.CircleArcConvexity
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
Boundary coverage by a family of convex sets with a common point.

For a compact planar set K and x in K, a ray from an arbitrary u through x
has a last point in K before a sufficiently distant cutoff.  That point is
on the topological frontier of K.  Convexity then brings coverage back to x.
The common point u need not belong to K.  The proof does not assume that K
is convex, connected, a polygon, or the closure of its interior.

The family theorem is stronger than the finite closed-disk application:
only convexity of each family member is needed.  Closedness is proved for
the actual squared-distance disks below.  The final theorems apply this
result to genuine private points in the actual clipped Voronoi cells.
-/

namespace DiskCovering.Geometry.CentralPatch.StarBoundaryCover
open DiskCovering.Geometry.Basic (blend sqDist_pos sqNorm sqNorm_nonneg unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le closest_cell_exists private_point_cell unitBoundaryCells)

noncomputable section

/-- The ray based at u that passes through x at parameter one. -/
def ray (u x : Point) (t : ℝ) : Point := vadd u (vsmul t (vsub x u))

@[simp] theorem ray_one (u x : Point) : ray u x 1 = x := by
  apply Prod.ext <;> dsimp [ray, vadd, vsmul, vsub] <;> ring

theorem ray_continuous (u x : Point) : Continuous (ray u x) := by
  fun_prop [ray, vadd, vsmul, vsub]

theorem ray_sqDist (u x : Point) (t : ℝ) :
    sqDist (ray u x t) u = t ^ 2 * sqDist x u := by
  dsimp [ray, sqDist, vadd, vsmul, vsub]
  ring

theorem blend_ray {u x : Point} {t : ℝ} (ht : t ≠ 0) :
    blend (1/t) (ray u x t) u = x := by
  apply Prod.ext <;> dsimp [blend, ray, vadd, vsmul, vsub]
  all_goals field_simp [ht]; ring

/-- A frontier point beyond x on the ray from u through x.  This is valid
when u lies outside K, and for disconnected or lower-dimensional K. -/
theorem ray_frontier {K : Set Point} (hK : IsCompact K)
    (u x : Point) (hx : x ∈ K) (hxu : x ≠ u) :
    ∃ t : ℝ, 1 ≤ t ∧ ray u x t ∈ frontier K := by
  have hdist : Continuous (fun p : Point => sqDist p u) := by fun_prop [sqDist]
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hdist.continuousOn
  have hmax' : ∀ p ∈ K, sqDist p u ≤ sqDist y u := isMaxOn_iff.mp hmax
  let d : ℝ := sqDist x u
  let M : ℝ := sqDist y u
  let B : ℝ := M/d + 1
  have hd : 0 < d := sqDist_pos hxu
  have hdM : d ≤ M := hmax' x hx
  have hM : 0 < M := hd.trans_le hdM
  have hB1 : 1 < B := by
    dsimp [B]
    have hq := div_pos hM hd
    linarith
  have hB0 : 0 < B := by linarith
  have hBd : B*d = M+d := by
    dsimp [B]
    field_simp [ne_of_gt hd]
  have hBsq : B*d < B^2*d := by
    have h := mul_pos (sub_pos.mpr hB1) (mul_pos hB0 hd)
    nlinarith
  have hfar : M < B^2*d := by linarith [hBd, hBsq]
  have hBnot : ray u x B ∉ K := by
    intro hBK
    have hbound := hmax' (ray u x B) hBK
    rw [ray_sqDist] at hbound
    change B^2*d ≤ M at hbound
    exact not_le_of_gt hfar hbound
  let T : Set ℝ := Set.Icc 1 B ∩ (ray u x) ⁻¹' K
  have hTcompact : IsCompact T :=
    isCompact_Icc.inter_right (hK.isClosed.preimage (ray_continuous u x))
  have h1 : (1 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, hB1.le⟩, ?_⟩
    change ray u x 1 ∈ K
    simpa only [ray_one] using hx
  obtain ⟨t, ht, htmax⟩ := hTcompact.exists_isMaxOn ⟨1, h1⟩ continuousOn_id
  have htmax' : ∀ s ∈ T, s ≤ t := by simpa only [isMaxOn_iff, id_eq] using htmax
  have htB : t < B := by
    by_contra h
    have he : t = B := le_antisymm ht.1.2 (le_of_not_gt h)
    apply hBnot
    have htK : ray u x t ∈ K := ht.2
    simpa only [he] using htK
  refine ⟨t, ht.1.1, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hK.isClosed.closure_eq]
    exact ht.2
  · intro hint
    let V : Set ℝ := (ray u x) ⁻¹' interior K
    have hVopen : IsOpen V := isOpen_interior.preimage (ray_continuous u x)
    obtain ⟨s, hts, hsB, hsV⟩ :=
      Circle.CircleArcConvexity.exists_right_mem_open hVopen hint htB
    have hsInt : ray u x s ∈ interior K := hsV
    have hsK : ray u x s ∈ K := interior_subset hsInt
    have hsT : s ∈ T :=
      ⟨⟨ht.1.1.trans hts.le, hsB.le⟩, hsK⟩
    exact not_lt_of_ge (htmax' s hsT) hts

/-- Nonempty compact planar sets have a frontier point.  The explicit
auxiliary ray also handles a singleton, without any interior assumption. -/
theorem frontier_nonempty {K : Set Point} (hK : IsCompact K) (hne : K.Nonempty) :
    (frontier K).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  let u : Point := (x.1-1, x.2)
  have hxu : x ≠ u := by
    intro he
    have hx1 := congrArg Prod.fst he
    dsimp [u] at hx1
    linarith
  obtain ⟨t, _, ht⟩ := ray_frontier hK u x hx hxu
  exact ⟨ray u x t, ht⟩

/-- If convex sets have a common point and cover the entire frontier of a
compact planar set, they cover that set.  No finiteness or closedness of the
covering family is required, and u may be outside K. -/
theorem compact_covered_by_convex_family {ι : Type*} {K : Set Point}
    (hK : IsCompact K) (D : ι → Set Point)
    (hconvex : ∀ i, Convex ℝ (D i)) (u : Point) (hu : ∀ i, u ∈ D i)
    (hfrontier : ∀ y ∈ frontier K, ∃ i, y ∈ D i) :
    ∀ x ∈ K, ∃ i, x ∈ D i := by
  intro x hx
  by_cases hxu : x = u
  · obtain ⟨y, hy⟩ := frontier_nonempty hK ⟨x, hx⟩
    obtain ⟨i, _hi⟩ := hfrontier y hy
    exact ⟨i, by simpa only [hxu] using hu i⟩
  · obtain ⟨t, ht, hy⟩ := ray_frontier hK u x hx hxu
    obtain ⟨i, hi⟩ := hfrontier (ray u x t) hy
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ht
    have ha0 : 0 ≤ 1/t := by positivity
    have ha1 : 1/t ≤ 1 := (div_le_iff₀ ht0).2 (by simpa using ht)
    have hblend : (1/t) • ray u x t + (1-1/t) • u ∈ D i := by
      apply (convex_iff_add_mem.mp (hconvex i))
      · exact hi
      · exact hu i
      · exact ha0
      · exact sub_nonneg.mpr ha1
      · ring
    have heq : (1/t) • ray u x t + (1-1/t) • u = blend (1/t) (ray u x t) u := by
      apply Prod.ext <;> simp [blend]
    rw [heq, blend_ray ht0.ne'] at hblend
    exact ⟨i, hblend⟩

/-- The project uses squared Euclidean distance for its closed disks. -/
def disk (c : Point) (r : ℝ) : Set Point := {p | sqDist p c ≤ r^2}

theorem disk_isClosed (c : Point) (r : ℝ) : IsClosed (disk c r) := by
  exact isClosed_le (by fun_prop [sqDist]) continuous_const

theorem disk_blend {c p q : Point} {r a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : sqDist p c ≤ r^2) (hq : sqDist q c ≤ r^2) :
    sqDist (blend a p q) c ≤ r^2 := by
  have hid : sqDist (blend a p q) c =
      a*sqDist p c+(1-a)*sqDist q c-a*(1-a)*sqDist p q := by
    dsimp [sqDist, blend]
    ring
  have hd : 0 ≤ sqDist p q := sqNorm_nonneg (vsub p q)
  have hn := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1)) hd
  have hp' := mul_le_mul_of_nonneg_left hp ha
  have hq' := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ha1)
  nlinarith [hid]

theorem disk_convex (c : Point) (r : ℝ) : Convex ℝ (disk c r) := by
  rw [convex_iff_add_mem]
  intro p hp q hq a b ha hb hab
  have hb' : b = 1-a := by linarith
  subst b
  have ha1 : a ≤ 1 := by linarith
  have heq : a • p+(1-a) • q = blend a p q := by
    apply Prod.ext <;> simp [blend]
  rw [heq]
  exact disk_blend ha ha1 hp hq

/-- Disk-family specialization, allowing different radii. -/
theorem disks_cover_compact {ι : Type*} {K : Set Point}
    (hK : IsCompact K) (c : ι → Point) (r : ι → ℝ)
    (u : Point) (hu : ∀ i, sqDist u (c i) ≤ (r i)^2)
    (hfrontier : ∀ y ∈ frontier K, ∃ i, sqDist y (c i) ≤ (r i)^2) :
    ∀ x ∈ K, ∃ i, sqDist x (c i) ≤ (r i)^2 :=
  compact_covered_by_convex_family hK (fun i => disk (c i) (r i))
    (fun i => disk_convex (c i) (r i)) u hu hfrontier

/-- The finite-label form consumed by the covering-graph reductions. -/
theorem finite_disks_cover_compact {ι : Type*} {K : Set Point}
    (hK : IsCompact K) (s : Finset ι) (c : ι → Point) (r : ℝ)
    (u : Point) (hu : ∀ i ∈ s, sqDist u (c i) ≤ r^2)
    (hfrontier : ∀ y ∈ frontier K, ∃ i ∈ s, sqDist y (c i) ≤ r^2) :
    ∀ x ∈ K, ∃ i ∈ s, sqDist x (c i) ≤ r^2 := by
  have hcover := disks_cover_compact hK
    (fun i : {i // i ∈ s} => c i.val) (fun _ => r) u
    (fun i => hu i.val i.property) (fun y hy => by
      obtain ⟨i, hi, hd⟩ := hfrontier y hy
      exact ⟨⟨i, hi⟩, hd⟩)
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  exact ⟨i.val, i.property, hi⟩

/-- An actual point outside all the disks obstructs boundary coverage of any
compact set containing it.  This version is useful for compact cell unions. -/
theorem private_point_blocks_frontier_cover {ι : Type*} {K : Set Point}
    (hK : IsCompact K) (s : Finset ι) (c : ι → Point) (r : ℝ)
    (u : Point) (hu : ∀ i ∈ s, sqDist u (c i) ≤ r^2)
    (x : Point) (hx : x ∈ K) (hprivate : ∀ i ∈ s, r^2 < sqDist x (c i)) :
    ¬ (∀ y ∈ frontier K, ∃ i ∈ s, sqDist y (c i) ≤ r^2) := by
  intro hfrontier
  obtain ⟨i, hi, hd⟩ := finite_disks_cover_compact hK s c r u hu hfrontier x hx
  exact not_le_of_gt (hprivate i hi) hd

/-- Compactness of the real clipped Voronoi cell, with no polygonal surrogate. -/
theorem voronoiCell_isCompact {n : ℕ} (c : Fin n → Point) (i : Fin n) :
    IsCompact {p : Point | VoronoiCell c i p} := by
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset (DiskCovering.Geometry.UnitDiskVoronoi.voronoiCell_isClosed c i)
  intro p hp
  change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
  have hnorm : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp.1
  have hx : p.1^2 ≤ 1 := by
    dsimp [sqNorm] at hnorm
    nlinarith [sq_nonneg p.2]
  have hy : p.2^2 ≤ 1 := by
    dsimp [sqNorm] at hnorm
    nlinarith [sq_nonneg p.1]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Nonredundancy for the actual private cell: other disks with a common
point cannot cover its whole frontier.  Which geometric faces form that
frontier remains a separate obligation of a graph-specific application. -/
theorem private_cell_frontier_not_covered {n : ℕ}
    {c : Fin n → Point} {r : ℝ} (hprivate : PrivateWitnesses c r)
    (i : Fin n) (s : Finset (Fin n)) (his : i ∉ s)
    (u : Point) (hu : ∀ j ∈ s, sqDist u (c j) ≤ r^2) :
    ¬ (∀ y ∈ frontier {p : Point | VoronoiCell c i p},
      ∃ j ∈ s, sqDist y (c j) ≤ r^2) := by
  obtain ⟨x, hx, hxi, hother⟩ := hprivate i
  apply private_point_blocks_frontier_cover (voronoiCell_isCompact c i)
    s c r u hu x (private_point_cell hx hxi hother)
  intro j hj
  apply hother j
  intro he
  exact his (he ▸ hj)

theorem private_cell_has_uncovered_frontier {n : ℕ}
    {c : Fin n → Point} {r : ℝ} (hprivate : PrivateWitnesses c r)
    (i : Fin n) (s : Finset (Fin n)) (his : i ∉ s)
    (u : Point) (hu : ∀ j ∈ s, sqDist u (c j) ≤ r^2) :
    ∃ y ∈ frontier {p : Point | VoronoiCell c i p},
      ∀ j ∈ s, r^2 < sqDist y (c j) := by
  classical
  have h := private_cell_frontier_not_covered hprivate i s his u hu
  push Not at h
  exact h

/-- A finite union of the actual clipped Voronoi cells. -/
def cellUnion {n : ℕ} (c : Fin n → Point) (s : Finset (Fin n)) : Set Point :=
  {p | ∃ i ∈ s, VoronoiCell c i p}

@[simp] theorem mem_cellUnion {n : ℕ} {c : Fin n → Point}
    {s : Finset (Fin n)} {p : Point} :
    p ∈ cellUnion c s ↔ ∃ i ∈ s, VoronoiCell c i p := Iff.rfl

theorem cellUnion_isCompact {n : ℕ} (c : Fin n → Point) (s : Finset (Fin n)) :
    IsCompact (cellUnion c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have he : cellUnion c ∅ = ∅ := by
        ext p
        simp [cellUnion]
      rw [he]
      exact isCompact_empty
  | @insert i s his ih =>
      have he : cellUnion c (insert i s) =
          {p : Point | VoronoiCell c i p} ∪ cellUnion c s := by
        ext p
        constructor
        · rintro ⟨j, hj, hp⟩
          rcases Finset.mem_insert.mp hj with hji | hjs
          · subst j
            exact Or.inl hp
          · exact Or.inr ⟨j, hjs, hp⟩
        · rintro (hp | ⟨j, hj, hp⟩)
          · exact ⟨i, Finset.mem_insert_self i s, hp⟩
          · exact ⟨j, Finset.mem_insert_of_mem hj, hp⟩
      rw [he]
      exact (voronoiCell_isCompact c i).union ih

/-- A frontier point of an interior cell union has a nearest owner outside
the union.  Otherwise the open unit disk minus the closed outside-cell
union supplies an open neighborhood contained in the inside-cell union. -/
theorem cellUnion_frontier_has_external_neighbor {n : ℕ} {c : Fin n → Point}
    (inside : Finset (Fin n))
    (hinterior : ∀ i ∈ inside, i ∉ unitBoundaryCells c)
    {x : Point} (hx : x ∈ frontier (cellUnion c inside)) :
    ∃ i ∈ inside, ∃ j, j ∉ inside ∧
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent c i j ∧ VoronoiCell c j x := by
  classical
  have hxK : x ∈ cellUnion c inside := by
    have hxcl := hx.1
    rwa [(cellUnion_isCompact c inside).isClosed.closure_eq] at hxcl
  obtain ⟨i, hi, hxi⟩ := hxK
  have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  let : NeZero n := ⟨hn⟩
  have hxunit : sqNorm x < 1 := by
    have hle : sqNorm x ≤ 1 := (unitDisk_iff x).mp hxi.1
    by_contra! hge
    apply hinterior i hi
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, le_antisymm hle hge, hxi⟩
  have hexternal : ∃ j, j ∉ inside ∧ VoronoiCell c j x := by
    by_contra! hnone
    let outside : Finset (Fin n) := Finset.univ \ inside
    let U : Set Point := {p | sqNorm p < 1} ∩ (cellUnion c outside)ᶜ
    have hUopen : IsOpen U :=
      (isOpen_lt (by fun_prop [sqNorm]) continuous_const).inter
        (cellUnion_isCompact c outside).isClosed.isOpen_compl
    have hxU : x ∈ U := by
      refine ⟨hxunit, ?_⟩
      rintro ⟨j, hj, hxj⟩
      have hjout : j ∉ inside := (Finset.mem_sdiff.mp hj).2
      exact hnone j hjout hxj
    have hUK : U ⊆ cellUnion c inside := by
      intro p hp
      obtain ⟨j, hpj⟩ := closest_cell_exists c p ((unitDisk_iff p).mpr hp.1.le)
      have hjin : j ∈ inside := by
        by_contra hjout
        exact hp.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjout⟩, hpj⟩
      exact ⟨j, hjin, hpj⟩
    have hxInt : x ∈ interior (cellUnion c inside) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hUopen.mem_nhds hxU) hUK)
    exact hx.2 hxInt
  obtain ⟨j, hjout, hxj⟩ := hexternal
  have hij : i ≠ j := by
    intro he
    exact hjout (he ▸ hi)
  exact ⟨i, hi, j, hjout, ⟨hij, x, hxi, hxj⟩, hxj⟩

/-- A cut in the actual Voronoi adjacency graph transports to full
topological frontier coverage of the finite inside-cell union. -/
theorem cellUnion_frontier_cover_of_adjacency_cut {n : ℕ}
    {c : Fin n → Point} {r : ℝ} (hc : covers n c r)
    (inside outer : Finset (Fin n))
    (hinterior : ∀ i ∈ inside, i ∉ unitBoundaryCells c)
    (hcut : ∀ i ∈ inside, ∀ j, j ∉ inside →
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent c i j → j ∈ outer) :
    ∀ y ∈ frontier (cellUnion c inside), ∃ j ∈ outer, sqDist y (c j) ≤ r^2 := by
  intro y hy
  obtain ⟨i, hi, j, hjout, hadj, hyj⟩ :=
    cellUnion_frontier_has_external_neighbor inside hinterior hy
  exact ⟨j, hcut i hi j hjout hadj, cell_distance_le hc hyj⟩

/-- A region containing a private cell cannot have its entire frontier
covered by other disks with a common point.  No polygonal or combinatorial
description of that frontier is inserted as an implicit assumption. -/
theorem private_cellUnion_frontier_not_covered {n : ℕ}
    {c : Fin n → Point} {r : ℝ} (hprivate : PrivateWitnesses c r)
    (inside outer : Finset (Fin n)) (i : Fin n) (hi : i ∈ inside) (hio : i ∉ outer)
    (u : Point) (hu : ∀ j ∈ outer, sqDist u (c j) ≤ r^2) :
    ¬ (∀ y ∈ frontier (cellUnion c inside),
      ∃ j ∈ outer, sqDist y (c j) ≤ r^2) := by
  obtain ⟨x, hx, hxi, hother⟩ := hprivate i
  have hxK : x ∈ cellUnion c inside :=
    ⟨i, hi, private_point_cell hx hxi hother⟩
  apply private_point_blocks_frontier_cover (cellUnion_isCompact c inside)
    outer c r u hu x hxK
  intro j hj
  apply hother j
  intro hji
  exact hio (hji ▸ hj)

theorem private_cellUnion_has_uncovered_frontier {n : ℕ}
    {c : Fin n → Point} {r : ℝ} (hprivate : PrivateWitnesses c r)
    (inside outer : Finset (Fin n)) (i : Fin n) (hi : i ∈ inside) (hio : i ∉ outer)
    (u : Point) (hu : ∀ j ∈ outer, sqDist u (c j) ≤ r^2) :
    ∃ y ∈ frontier (cellUnion c inside), ∀ j ∈ outer, r^2 < sqDist y (c j) := by
  classical
  have h := private_cellUnion_frontier_not_covered hprivate inside outer i hi hio u hu
  push Not at h
  exact h

end
end DiskCovering.Geometry.CentralPatch.StarBoundaryCover
