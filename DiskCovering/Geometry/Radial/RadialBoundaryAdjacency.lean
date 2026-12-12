module

public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
All actual shared unit points are cycle switches.

An arbitrary unit point is lifted into the same one-period turn interval as
the actual boundary cycle. A finite ordered-cut argument locates its arc.
Transversality of a real two-center boundary tie excludes a second owner in
the open arc. Thus every shared unit point is an extracted switch, and its
two labels are consecutive in the same complete boundary cycle.
-/

namespace DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
open DiskCovering.Geometry.UnitDiskVoronoi (boundaryDistanceDifference boundaryPoint boundaryPoint_dot boundaryPoint_sqNorm exists_boundary_turn_param exists_positive_side_of_boundary_tie)
open DiskCovering.Geometry.Basic (sqDist_eq sqDist_pos sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialCycleNeighbors

noncomputable section

theorem boundaryPoint_int_shift (u : ℝ) (k : ℤ) :
    boundaryPoint (u+(k : ℝ))=boundaryPoint u := by
  have hcos : Real.cos (2*Real.pi*((u+(k : ℝ))-u))=1 :=
    (Real.cos_eq_one_iff _).2 ⟨k,by ring⟩
  have hdist : sqDist (boundaryPoint (u+(k : ℝ))) (boundaryPoint u)=0 := by
    rw [sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot,hcos]
    norm_num
  by_contra hne
  have hpos := sqDist_pos hne
  linarith

theorem exists_boundary_turn_in_period {p : Point} (hp : sqNorm p=1) (anchor : ℝ) :
    ∃ u : ℝ, anchor<u ∧ u≤anchor+1 ∧ boundaryPoint u=p := by
  obtain ⟨v,_,hv⟩ := exists_boundary_turn_param hp
  let k : ℤ := Int.floor (anchor-v)+1
  let u : ℝ := v+(k : ℝ)
  have hfloor := Int.floor_le (anchor-v)
  have hceil := Int.lt_floor_add_one (anchor-v)
  have hk : (k : ℝ)=(Int.floor (anchor-v) : ℝ)+1 := by simp [k]
  refine ⟨u,?_,?_,?_⟩
  · dsimp [u]
    rw [hk]
    linarith
  · dsimp [u]
    rw [hk]
    linarith
  · exact (boundaryPoint_int_shift v k).trans hv

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.exists_half_open_arc
    {n : ℕ} {centers : Fin n → Point} (C : BoundaryCycle centers) {u : ℝ}
    (hlo : C.turns ⟨0,by omega⟩<u) (hhi : u≤C.turns (Fin.last C.count)) :
    ∃ i : Fin C.count, C.turns i.castSucc<u ∧ u≤C.turns i.succ := by
  classical
  let S := (Finset.univ : Finset (Fin (C.count+1))).filter (fun j => u≤C.turns j)
  have hS : S.Nonempty := ⟨Fin.last C.count,by simp [S,hhi]⟩
  let j := S.min' hS
  have hjMem : j∈S := Finset.min'_mem S hS
  have hju : u≤C.turns j := (Finset.mem_filter.mp hjMem).2
  have hjpos : 0<j.val := by
    by_contra hnot
    have heq : j = ⟨0, by omega⟩ := by
      apply Fin.ext
      change j.val = 0
      omega
    rw [heq] at hju
    exact (not_le_of_gt hlo) hju
  let i : Fin C.count := ⟨j.val-1,by have := j.isLt; omega⟩
  have his : i.succ=j := by apply Fin.ext; dsimp [i]; omega
  refine ⟨i,?_,by simpa only [his] using hju⟩
  by_contra hnot
  have hstartMem : i.castSucc∈S := by simp [S,le_of_not_gt hnot]
  have hmin : j ≤ i.castSucc := Finset.min'_le S _ hstartMem
  have hval : j.val ≤ i.val := hmin
  dsimp [i] at hval
  omega

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.open_arc_unique_owner
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R)
    (i : Fin C.count) {u : ℝ}
    (hu : u∈Set.Ioo (C.turns i.castSucc) (C.turns i.succ))
    {j : Fin n} (hj : VoronoiCell centers j (boundaryPoint u)) : j=C.owner i := by
  by_contra hji
  have hi := C.owns_arc i u ⟨hu.1.le,hu.2.le⟩
  have hunit : ∀ k, inUnitDisk (centers k) := by
    intro k
    apply (unitDisk_iff _).mpr
    nlinarith [h.radial_wall k,sq_nonneg R]
  have htie : boundaryDistanceDifference centers (C.owner i) j u=0 :=
    sub_eq_zero.mpr (le_antisymm (hi.2 j) (hj.2 (C.owner i)))
  let ε := min (u-C.turns i.castSucc) (C.turns i.succ-u)
  have hε : 0<ε := lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  obtain ⟨v,hnear,hpositive⟩ := exists_positive_side_of_boundary_tie
    centers (C.owner i) j u (Ne.symm hji) h.distinct hunit ε hε htie
  have hvabs := abs_lt.mp hnear
  have hεlo : ε≤u-C.turns i.castSucc := min_le_left _ _
  have hεhi : ε≤C.turns i.succ-u := min_le_right _ _
  have hv : v∈Set.Icc (C.turns i.castSucc) (C.turns i.succ) := by
    constructor <;> linarith
  have hvi := C.owns_arc i v hv
  have hnonpos : boundaryDistanceDifference centers (C.owner i) j v≤0 :=
    sub_nonpos.mpr (hvi.2 j)
  linarith

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.shared_unit_point_is_switch
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R)
    {i j : Fin n} (hij : i≠j) {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    ∃ k : Fin C.count, p=C.switch k := by
  obtain ⟨u,hulo,huhi,hup⟩ := exists_boundary_turn_in_period hp (C.turns ⟨0,by omega⟩)
  have huLast : u≤C.turns (Fin.last C.count) := by rw [C.period]; exact huhi
  obtain ⟨k,hku,huk⟩ := C.exists_half_open_arc hulo huLast
  have hueq : u=C.turns k.succ := by
    by_contra hne
    have hult : u<C.turns k.succ := lt_of_le_of_ne huk hne
    have hio : i=C.owner k := C.open_arc_unique_owner h k ⟨hku,hult⟩
      (by simpa only [hup] using hi)
    have hjo : j=C.owner k := C.open_arc_unique_owner h k ⟨hku,hult⟩
      (by simpa only [hup] using hj)
    exact hij (hio.trans hjo.symm)
  refine ⟨k,?_⟩
  change p=boundaryPoint (C.turns k.succ)
  rw [← hueq]
  exact hup.symm

theorem _root_.DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.shared_unit_indices_adjacent
    {n : ℕ} {centers : Fin n → Point} {R : ℝ}
    (C : BoundaryCycle centers) (h : NormalizedCover centers R) (hR : R<1/2)
    (i j : Fin C.count) (hij : i≠j) {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell centers (C.owner i) p) (hj : VoronoiCell centers (C.owner j) p) :
    C.next i=j ∨ C.next j=i := by
  obtain ⟨k,hpk⟩ := C.shared_unit_point_is_switch h (C.owner_injective.ne hij) hp hi hj
  have hcount := C.seven_le_count h hR
  have hkOwners := boundary_switch_owners h (C.neighbor_labels_ne (by omega) k)
    (C.switch_unit k) (C.switch_cells k).1 (C.switch_cells k).2
  have hio := hkOwners (C.owner i) (by simpa only [hpk] using hi)
  have hjo := hkOwners (C.owner j) (by simpa only [hpk] using hj)
  rcases hio with hi0 | hi1 <;> rcases hjo with hj0 | hj1
  · exact False.elim (hij (C.owner_injective (hi0.trans hj0.symm)))
  · left
    rw [C.owner_injective hi0,C.owner_injective hj1]
  · right
    rw [C.owner_injective hj0,C.owner_injective hi1]
  · exact False.elim (hij (C.owner_injective (hi1.trans hj1.symm)))

end
end DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency
