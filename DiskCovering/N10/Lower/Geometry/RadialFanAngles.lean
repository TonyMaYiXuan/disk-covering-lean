module

public import DiskCovering.Geometry.Radial.RadialCentralCycle
public import DiskCovering.Geometry.Wheel.WheelAngleTransport

@[expose] public section

/-!
Angular packing of a genuine central Voronoi fan.

Unlike the all-boundary wheel interface, this module allows omitted outer
labels and arbitrary other Voronoi faces. It needs only an injective cyclic
list of actual noncentral labels and one actual central triple point for
each adjacent pair. Generic Voronoi trivalence makes consecutive vertices
distinct; actual supporting-edge ray uniqueness separates their open cones.
The sufficient central angle bound follows from finite sector packing.
-/

namespace DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialFanAngles
open DiskCovering.Geometry.UnitDiskVoronoi (pair_shared_edge_strict_interior_has_exactly_two_owners triple_voronoi_tie_is_trivalent_interior)
open DiskCovering.Geometry.Basic (blend cross dot length sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_blend)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCentralCycle
open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
open DiskCovering.Geometry.Wheel.WheelAngleTransport DiskCovering.Geometry.Wheel.FiniteWheelArea
open scoped BigOperators
noncomputable section

theorem next_ne_self {q : ℕ} (hq : 0 < q) (hq2 : 2 ≤ q) (i : Fin q) :
    nextIndex hq i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  change (i.val + 1) % q = i.val at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have he : i.val + 1 = q := by omega
    rw [he, Nat.mod_self] at hv
    omega

theorem next_next_ne_self {q : ℕ} (hq : 0 < q) (hq3 : 3 ≤ q) (i : Fin q) :
    nextIndex hq (nextIndex hq i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  change (((i.val + 1) % q) + 1) % q = i.val at hv
  have hi := i.isLt
  by_cases hlt : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt hlt] at hv
    by_cases hlt2 : i.val + 2 < q
    · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt hlt2] at hv
      omega
    · have he : i.val + 1 + 1 = q := by omega
      rw [he, Nat.mod_self] at hv
      omega
  · have he : i.val + 1 = q := by omega
    rw [he, Nat.mod_self] at hv
    norm_num at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
    omega

structure CentralFan {n : ℕ} (centers : Fin n → Point) (central : Fin n)
    (q : ℕ) (hq : 0 < q) where
  ring : Fin q → Fin n
  ring_injective : Function.Injective ring
  ring_ne_central : ∀ i, ring i ≠ central
  vertex : Fin q → Point
  vertex_cells : ∀ i, VoronoiCell centers central (vertex i) ∧
    VoronoiCell centers (ring i) (vertex i) ∧
    VoronoiCell centers (ring (nextIndex hq i)) (vertex i)

namespace CentralFan
open DiskCovering.Geometry.UnitDiskVoronoi (pair_shared_edge_strict_interior_has_exactly_two_owners triple_voronoi_tie_is_trivalent_interior)
open DiskCovering.Geometry.Basic (blend cross dot length sqDist_pos sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_blend)

def epsilon {n q : ℕ} {centers : Fin n → Point} {central : Fin n} {hq : 0 < q}
    (F : CentralFan centers central q hq) (i : Fin q) : ℝ :=
  angle (vsub (F.vertex i) (centers central))
    (vsub (F.vertex (nextIndex hq i)) (centers central))

theorem vertex_owners {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (h : NormalizedCover centers R) (hq3 : 3 ≤ q) (i : Fin q) :
    sqNorm (F.vertex i) < 1 ∧ ∀ j, VoronoiCell centers j (F.vertex i) →
      j = central ∨ j = F.ring i ∨ j = F.ring (nextIndex hq i) := by
  have hc := F.vertex_cells i
  have hpair : F.ring i ≠ F.ring (nextIndex hq i) :=
    F.ring_injective.ne (Ne.symm (next_ne_self hq (by omega) i))
  have hv := triple_voronoi_tie_is_trivalent_interior centers h.no_three_collinear
    h.no_four_cocircular h.no_boundary_circumcenter
    (Ne.symm (F.ring_ne_central i)) hpair
    (Ne.symm (F.ring_ne_central (nextIndex hq i))) hc.1 hc.2.1 hc.2.2
  exact ⟨hv.1, hv.2.2⟩

theorem neighboring_vertices_ne {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (h : NormalizedCover centers R) (hq3 : 3 ≤ q) (i : Fin q) :
    F.vertex i ≠ F.vertex (nextIndex hq i) := by
  intro heq
  have hextra : VoronoiCell centers (F.ring (nextIndex hq (nextIndex hq i))) (F.vertex i) := by
    rw [heq]
    exact (F.vertex_cells (nextIndex hq i)).2.2
  rcases (F.vertex_owners h hq3 i).2 _ hextra with hc | hi | hn
  · exact F.ring_ne_central _ hc
  · exact next_next_ne_self hq hq3 i (F.ring_injective hi)
  · exact next_ne_self hq (by omega) (nextIndex hq i) (F.ring_injective hn)

theorem edge_cells {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} (F : CentralFan centers central q hq) (i : Fin q) :
    (VoronoiCell centers central (F.vertex i) ∧
      VoronoiCell centers (F.ring (nextIndex hq i)) (F.vertex i)) ∧
    (VoronoiCell centers central (F.vertex (nextIndex hq i)) ∧
      VoronoiCell centers (F.ring (nextIndex hq i)) (F.vertex (nextIndex hq i))) :=
  ⟨⟨(F.vertex_cells i).1, (F.vertex_cells i).2.2⟩,
    ⟨(F.vertex_cells (nextIndex hq i)).1, (F.vertex_cells (nextIndex hq i)).2.1⟩⟩

theorem edge_equidistant {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} (F : CentralFan centers central q hq) (i : Fin q) :
    sqDist (F.vertex i) (centers central) =
      sqDist (F.vertex i) (centers (F.ring (nextIndex hq i))) ∧
    sqDist (F.vertex (nextIndex hq i)) (centers central) =
      sqDist (F.vertex (nextIndex hq i)) (centers (F.ring (nextIndex hq i))) := by
  have hc := F.edge_cells i
  exact ⟨le_antisymm (hc.1.1.2 _) (hc.1.2.2 _),
    le_antisymm (hc.2.1.2 _) (hc.2.2.2 _)⟩

theorem edge_cross_ne {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (h : NormalizedCover centers R) (hq3 : 3 ≤ q) (i : Fin q) :
    cross (vsub (F.vertex i) (centers central))
      (vsub (F.vertex (nextIndex hq i)) (centers central)) ≠ 0 := by
  have heq := F.edge_equidistant i
  have hcd := sqDist_pos (h.distinct.ne (Ne.symm (F.ring_ne_central (nextIndex hq i))))
  exact cross_ne_of_shared_equidistance hcd (F.neighboring_vertices_ne h hq3 i) heq.1 heq.2

theorem positive_cones_disjoint {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (h : NormalizedCover centers R) (hq3 : 3 ≤ q) :
    ∀ i j, i ≠ j → ∀ w,
      PositiveCone (vsub (F.vertex i) (centers central))
        (vsub (F.vertex (nextIndex hq i)) (centers central)) w →
      PositiveCone (vsub (F.vertex j) (centers central))
        (vsub (F.vertex (nextIndex hq j)) (centers central)) w → False := by
  intro i j hij
  apply positiveCones_disjoint_of_open_edge_rays
  intro a b s t ha hb hs ht hray
  have hi := F.edge_cells i
  have hj := F.edge_cells j
  have hxi := cell_blend ha.1.le ha.2.le hi.1.2 hi.2.2
  have hxc := cell_blend ha.1.le ha.2.le hi.1.1 hi.2.1
  have hyj := cell_blend hb.1.le hb.2.le hj.1.2 hj.2.2
  have hyc := cell_blend hb.1.le hb.2.le hj.1.1 hj.2.1
  have hci := Ne.symm (F.ring_ne_central (nextIndex hq i))
  have hcj := Ne.symm (F.ring_ne_central (nextIndex hq j))
  have hxy := same_positive_ray_support_points_unique h hci hcj hs ht hxc hxi hyc hyj hray
  have howners := (pair_shared_edge_strict_interior_has_exactly_two_owners centers
    h.no_three_collinear hci (F.neighboring_vertices_ne h hq3 i)
    hi.1.1 hi.1.2 hi.2.1 hi.2.2 ha.1 ha.2).2.2
  have hjAtX : VoronoiCell centers (F.ring (nextIndex hq j))
      (blend a (F.vertex i) (F.vertex (nextIndex hq i))) := by
    simpa only [hxy] using hyj
  rcases howners _ hjAtX with hcentral | hsame
  · exact F.ring_ne_central _ hcentral
  · have hji := (nextIndex_bijective hq).1 (F.ring_injective hsame)
    exact hij hji.symm

theorem epsilon_mem {n q : ℕ} {centers : Fin n → Point} {central : Fin n} {hq : 0 < q}
    (F : CentralFan centers central q hq) (i : Fin q) :
    F.epsilon i ∈ Set.Icc (0 : ℝ) Real.pi := angle_mem_Icc _ _

theorem epsilon_sum_le {n q : ℕ} {centers : Fin n → Point} {central : Fin n}
    {hq : 0 < q} {R : ℝ} (F : CentralFan centers central q hq)
    (h : NormalizedCover centers R) (hq3 : 3 ≤ q) :
    (∑ i, F.epsilon i) ≤ 2 * Real.pi :=
  angle_sum_le_two_pi hq
    (fun i => vsub (F.vertex i) (centers central))
    (fun i => vsub (F.vertex (nextIndex hq i)) (centers central))
    (F.edge_cross_ne h hq3) (F.positive_cones_disjoint h hq3)

theorem epsilon_gram {n q : ℕ} {centers : Fin n → Point} {central : Fin n} {hq : 0 < q}
    (F : CentralFan centers central q hq) (i : Fin q) :
    dot (vsub (F.vertex i) (centers central))
        (vsub (F.vertex (nextIndex hq i)) (centers central)) =
      length (vsub (F.vertex i) (centers central)) *
        length (vsub (F.vertex (nextIndex hq i)) (centers central)) *
          Real.cos (F.epsilon i) := gram _ _

end CentralFan

end
end DiskCovering.N10.Lower.Geometry.UnitDiskVoronoi.RadialFanAngles
