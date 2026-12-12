module

public import DiskCovering.Geometry.FiniteComplex.FiniteHullSeparation
public import DiskCovering.Geometry.Radial.RadialStrictVoronoiCover
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Geometry.FiniteComplex (unit_disk_compact)
open Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open Geometry.Basic (covers_radialProjection radialProjection radialProjection_inUnitDisk)

/-- No smaller cardinality admits any strict competitor, even at a different radius. -/
def LeastStrictCount (R : ℝ) (m : ℕ) : Prop :=
  ∀ k (s : ℝ), feasible k s → s < R → m ≤ k

theorem exists_least_count {n : ℕ} {R r : ℝ} {c : Fin n → Point}
    (hc : covers n c r) (hr : r < R) :
    ∃ m ≤ n, LeastStrictCount R m ∧ ∃ s < R, feasible m s := by
  classical
  let P := fun k : ℕ => ∃ s < R, feasible k s
  have hn : P n := ⟨r, hr, c, hc⟩
  have hex : ∃ k, P k := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn,
    fun k s hks hs => Nat.find_min' hex (show P k from ⟨s, hs, hks⟩), Nat.find_spec hex⟩

/-- Preparation can delete redundant disks. At the least strict cardinality its output
has exactly the original cardinality, since the prepared disks are themselves feasible. -/
theorem prepare_least_count {m : ℕ} {R r : ℝ} {c : Fin m → Point}
    (hc : covers m c r) (hr : r < R) (hR : R < 1 / 2) (hmin : LeastStrictCount R m) :
    ∃ D : RadialStrictVoronoiCover m R, r < D.rho ∧ D.m = m := by
  obtain ⟨D, hd⟩ := reduce_strict_radial_voronoi_cover hc hr hR
  exact ⟨D, hd, le_antisymm D.within_budget (hmin D.m D.rho ⟨D.center, D.covering⟩ D.rho_lt)⟩

theorem covering_sets_closed (n : ℕ) :
    IsClosed {x : ℝ × (Fin n → Point) | covers n x.2 x.1} := by
  let rows (p : {p : Point // inUnitDisk p}) (i : Fin n) : Set (ℝ × (Fin n → Point)) :=
    {x | sqDist p.val (x.2 i) ≤ x.1 ^ 2}
  have hrows (p : {p : Point // inUnitDisk p}) (i : Fin n) : IsClosed (rows p i) :=
    isClosed_le (by fun_prop [sqDist]) (by fun_prop)
  have heq : {x : ℝ × (Fin n → Point) | covers n x.2 x.1} =
      {x | (0 : ℝ) ≤ x.1} ∩ ⋂ p, ⋃ i, rows p i := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨h.1, fun p => h.2 p.val p.property⟩
    · rintro ⟨h, hf⟩
      exact ⟨h, fun p hp => hf ⟨p, hp⟩⟩
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_iInter fun p => isClosed_iUnion_of_finite (hrows p))

/-- For fixed cardinality the infimum is attained by centers in the closed unit disk.
The covering constraint is an intersection over test points of finite unions of closed sets. -/
theorem attained_radius {n : ℕ} {r : ℝ} {c : Fin n → Point} (hc : covers n c r) :
    ∃ d : Fin n → Point, (∀ i, inUnitDisk (d i)) ∧ covers n d (optimalRadius n) ∧
      optimalRadius n ≤ r := by
  let sites : Set (Fin n → Point) := {d | ∀ i, inUnitDisk (d i)}
  have hsites : IsCompact sites :=
    isCompact_pi_infinite (s := fun _ : Fin n => {p : Point | inUnitDisk p})
      (fun _ => unit_disk_compact)
  let S := (Set.Icc 0 r ×ˢ sites) ∩ {x : ℝ × (Fin n → Point) | covers n x.2 x.1}
  have hcompact : IsCompact S := (isCompact_Icc.prod hsites).inter_right (covering_sets_closed n)
  have hstart : (r, fun i => radialProjection (c i)) ∈ S :=
    ⟨⟨⟨hc.1, le_rfl⟩, fun i => radialProjection_inUnitDisk (c i)⟩, covers_radialProjection hc⟩
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn ⟨_, hstart⟩ continuous_fst.continuousOn
  have hlower (s : ℝ) (hfeas : feasible n s) : x.1 ≤ s := by
    by_cases hs : s ≤ r
    · obtain ⟨d, hd⟩ := hfeas
      exact isMinOn_iff.mp hmin (s, fun i => radialProjection (d i))
        ⟨⟨⟨hd.1, hs⟩, fun i => radialProjection_inUnitDisk (d i)⟩, covers_radialProjection hd⟩
    · exact hx.1.1.2.trans (le_of_not_ge hs)
  have he := optimalRadius_eq_of_feasible_of_lower_bound (show feasible n x.1 from ⟨x.2, hx.2⟩) hlower
  rw [he]
  exact ⟨x.2, hx.1.2, hx.2, hx.1.1.2⟩

/-- The global minimum at the least count and the general-position representative are
separate covers at ordered radii, with exactly the same cardinality. -/
theorem strict_representatives {n : ℕ} {r R : ℝ} {c : Fin n → Point}
    (hc : covers n c r) (hr : r < R) (hR : R < 1 / 2) :
    ∃ m ≤ n, LeastStrictCount R m ∧ ∃ cmin : Fin m → Point,
      (∀ i, inUnitDisk (cmin i)) ∧ covers m cmin (optimalRadius m) ∧
      ∃ D : RadialStrictVoronoiCover m R, optimalRadius m < D.rho ∧ D.m = m := by
  obtain ⟨m, hmn, hmin, s, hs, d, hd⟩ := exists_least_count hc hr
  obtain ⟨cmin, hunit, hcov, hle⟩ := attained_radius hd
  exact ⟨m, hmn, hmin, cmin, hunit, hcov, prepare_least_count hcov (hle.trans_lt hs) hR hmin⟩

end DiskCovering.N30.Lower.Classification
