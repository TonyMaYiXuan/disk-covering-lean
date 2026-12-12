module

public import DiskCovering.N14.Lower.Classification.BoundaryFrame
public import DiskCovering.N14.Lower.Geometry.BoundaryPairFaces

@[expose] public section

/-! Every actual boundary tie is one of the selected owner switches. Hence
one-face pairs are precisely the cyclic outer edges and every other real
pair has two actual faces. The cycle's given arcs are proved exhaustive here
from their strict order and period; no exactness field is postulated. -/

namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (Rotation sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

private theorem consecutive_interval {n : ℕ} (hn : 0 < n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (x : ℝ)
    (hx0 : t ⟨0, by omega⟩ ≤ x) (hx1 : x ≤ t (Fin.last n)) :
    ∃ i : Fin n, t i.castSucc ≤ x ∧ x ≤ t i.succ := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hfirst : x ≤ t ⟨1, by omega⟩
      · exact ⟨⟨0, by omega⟩, hx0, hfirst⟩
      have hn' : 0 < n := by
        by_contra! hnz
        have he : n = 0 := by omega
        subst n
        exact hfirst hx1
      let tail : Fin (n + 1) → ℝ := fun i => t i.succ
      have htail : StrictMono tail := fun i j hij => ht (by
        apply Fin.lt_def.mpr
        exact Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
      obtain ⟨i, hi0, hi1⟩ := ih hn' tail htail
        (le_of_not_ge hfirst) hx1
      exact ⟨i.succ, hi0, hi1⟩

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (Rotation sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem boundary_lift (p : Point) (hp : sqNorm p = 1) :
    ∃ u : ℝ,
      D.cycle.turns ⟨0, by have := D.cycle.count_pos; omega⟩ ≤ u ∧
      u ≤ D.cycle.turns (Fin.last D.boundaryCount) ∧ boundaryPoint u = p := by
  let start := D.cycle.turns ⟨0, by have := D.cycle.count_pos; omega⟩
  let Q : Rotation := ⟨Real.cos (2 * Real.pi * start), Real.sin (2 * Real.pi * start),
    Real.cos_sq_add_sin_sq _⟩
  have hunit : sqNorm (Q.inverse.apply p) = 1 := by rw [Q.inverse.sqNorm_apply, hp]
  obtain ⟨v, hv, he⟩ := exists_boundary_turn_param hunit
  refine ⟨v + start, by dsimp only [start]; linarith [hv.1], ?_, ?_⟩
  · rw [D.cycle.period]
    dsimp only [start]
    linarith [hv.2]
  · calc
      boundaryPoint (v + start) = Q.apply (boundaryPoint v) :=
        (rotatePoint_boundaryPoint start v).symm
      _ = Q.apply (Q.inverse.apply p) := by rw [he]
      _ = p := Q.apply_inverse p

/-- The interior of a selected positive owner arc has only its selected
owner. A hypothetical tie has a transverse positive side inside that same
arc, contradicting its actual nearest-site inequalities. -/
theorem arc_interior_unique (k : Fin D.boundaryCount) (u : ℝ)
    (hu : D.cycle.turns k.castSucc < u ∧ u < D.cycle.turns k.succ)
    {j : Fin D.prepared.m} (hj : VoronoiCell D.prepared.center j (boundaryPoint u)) :
    j = D.cycle.owner k := by
  by_contra hne
  have hi := D.cycle.owns_arc k u ⟨hu.1.le, hu.2.le⟩
  let ε := min (u - D.cycle.turns k.castSucc) (D.cycle.turns k.succ - u)
  have hε : 0 < ε := lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  have htie : boundaryDistanceDifference D.prepared.center (D.cycle.owner k) j u = 0 :=
    sub_eq_zero.mpr (le_antisymm (hi.2 j) (hj.2 _))
  obtain ⟨v, hv, hpositive⟩ := exists_positive_side_of_boundary_tie
    D.prepared.center (D.cycle.owner k) j u (Ne.symm hne) D.prepared.general_position.injective
    D.prepared.normalized ε hε htie
  have hav := abs_lt.mp hv
  have hεlo : ε ≤ u - D.cycle.turns k.castSucc := min_le_left _ _
  have hεhi : ε ≤ D.cycle.turns k.succ - u := min_le_right _ _
  have hvbounds : v ∈ Set.Icc (D.cycle.turns k.castSucc) (D.cycle.turns k.succ) := by
    constructor <;> linarith
  have hvcell := D.cycle.owns_arc k v hvbounds
  have hle := hvcell.2 j
  change 0 < sqDist (boundaryPoint v) (D.prepared.center (D.cycle.owner k)) -
    sqDist (boundaryPoint v) (D.prepared.center j) at hpositive
  linarith

/-- Every real boundary pair is a cyclic adjacent owner pair, with its
original common boundary point equal to that same switch. -/
theorem boundary_pair_is_switch (hρ : ρ < radiusMajorant)
    {i j : Fin D.prepared.m} (hij : i ≠ j)
    (p : Point) (hp : sqNorm p = 1)
    (hi : VoronoiCell D.prepared.center i p)
    (hj : VoronoiCell D.prepared.center j p) :
    ∃ k : Fin D.boundaryCount, p = D.cycle.switch k ∧
      ((i = D.cycle.owner k ∧ j = D.cycle.owner (D.cycle.next k)) ∨
       (j = D.cycle.owner k ∧ i = D.cycle.owner (D.cycle.next k))) := by
  obtain ⟨u, hu0, hu1, hup⟩ := D.boundary_lift p hp
  obtain ⟨k, hk0, hk1⟩ := consecutive_interval D.cycle.count_pos
    D.cycle.turns D.cycle.turns_strict u hu0 hu1
  have hend : u = D.cycle.turns k.castSucc ∨ u = D.cycle.turns k.succ := by
    by_contra hn
    push Not at hn
    have hstrict : D.cycle.turns k.castSucc < u ∧ u < D.cycle.turns k.succ :=
      ⟨lt_of_le_of_ne hk0 hn.1.symm, lt_of_le_of_ne hk1 hn.2⟩
    have hie := D.arc_interior_unique k u hstrict (by simpa only [hup] using hi)
    have hje := D.arc_interior_unique k u hstrict (by simpa only [hup] using hj)
    exact hij (hie.trans hje.symm)
  have hpSwitch : ∃ a : Fin D.boundaryCount, p = D.cycle.switch a := by
    rcases hend with hleft | hright
    · refine ⟨D.previous k, ?_⟩
      have he := D.cycle.switch_eq_next_start (D.previous k)
      rw [D.next_previous] at he
      rw [he, ← hleft]
      exact hup.symm
    · exact ⟨k, by simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch, hright] using hup.symm⟩
  obtain ⟨a, hpa⟩ := hpSwitch
  have ha := D.cycle.switch_cells a
  have hcount : 2 ≤ D.boundaryCount := by have := D.ten_le_boundaryCount hρ; omega
  have hne := D.cycle.neighbor_labels_ne hcount a
  have howners := DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices.boundary_switch_owners D.prepared.normalizedCover
    hne (D.cycle.switch_unit a) ha.1 ha.2
  have hiowners := howners i (by simpa only [hpa] using hi)
  have hjowners := howners j (by simpa only [hpa] using hj)
  refine ⟨a, hpa, ?_⟩
  rcases hiowners with hi0 | hi1 <;> rcases hjowners with hj0 | hj1
  · exact (hij (hi0.trans hj0.symm)).elim
  · exact Or.inl ⟨hi0, hj1⟩
  · exact Or.inr ⟨hj0, hi1⟩
  · exact (hij (hi1.trans hj1.symm)).elim

theorem outer_edge_unique_face (hρ : ρ < radiusMajorant) (k : Fin D.boundaryCount) :
    ∃! f : D.prepared.toPreparedCover.Face,
      D.cycle.owner k ∈ f.val ∧ D.cycle.owner (D.cycle.next k) ∈ f.val := by
  have hcount : 2 ≤ D.boundaryCount := by have := D.ten_le_boundaryCount hρ; omega
  have hhalf : ρ < 1 / 2 := hρ.trans
    (radiusMajorant_lt_one_third.trans (by norm_num))
  exact DiskCovering.N14.Lower.Geometry.BoundaryPairFaces.unique_face_of_boundary_contact D.prepared hhalf
    (D.cycle.neighbor_labels_ne hcount k) (D.cycle.switch k) (D.cycle.switch_unit k)
    (D.cycle.switch_cells k).1 (D.cycle.switch_cells k).2

theorem other_pair_two_faces (hρ : ρ < radiusMajorant)
    {i j : Fin D.prepared.m} (hedge : VoronoiAdjacent D.prepared.center i j)
    (hnot : ∀ k : Fin D.boundaryCount,
      ¬ ((i = D.cycle.owner k ∧ j = D.cycle.owner (D.cycle.next k)) ∨
         (j = D.cycle.owner k ∧ i = D.cycle.owner (D.cycle.next k)))) :
    ∃ f g : D.prepared.toPreparedCover.Face,
      f ≠ g ∧ i ∈ f.val ∧ j ∈ f.val ∧ i ∈ g.val ∧ j ∈ g.val := by
  apply DiskCovering.N14.Lower.Geometry.ActualPairSupport.two_faces_of_no_boundary_pair D.prepared.toPreparedCover hedge
  intro p hp hcells
  obtain ⟨k, _, hk⟩ := D.boundary_pair_is_switch hρ hedge.1 p hp hcells.1 hcells.2
  exact hnot k hk

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
