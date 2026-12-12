module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar

@[expose] public section

/-!
# A closed ring of original faces is a complete interior star

The input is an injective list of physical neighbours and one original
Voronoi face between each neighbour and its successor.  Completeness is
proved, rather than assumed: the actual link is connected and has degree
two, while the displayed ring already supplies both neighbours of each of
its vertices.  No new centre or witness is introduced.

The index permutation need not be declared transitive.  Connectedness of
the actual link forces its displayed image to be the whole link.  The
only finite condition is that predecessor and successor are different.
In the four-face application it is discharged once on `Fin 4`.
-/

namespace DiskCovering.N25.Lower.Geometry.ClosedVoronoiStar
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section

/-- A nonempty two-regular subring of a connected two-regular graph is
already the whole graph.  This statement preserves its vertex map. -/
theorem ring_surjective {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconnected : G.Connected) (hdegree : ∀ x, G.degree x = 2)
    (v : K → V) (hinjective : Function.Injective v) (next : K ≃ K)
    (hseparate : ∀ i, next.symm i ≠ next i)
    (hedge : ∀ i, G.Adj (v i) (v (next i))) : Function.Surjective v := by
  let S : Finset V := Finset.univ.image v
  have hclosed {x y : V} (hx : x ∈ S) (hxy : G.Adj x y) : y ∈ S := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hprev : G.Adj (v i) (v (next.symm i)) := by
      simpa only [next.apply_symm_apply] using (hedge (next.symm i)).symm
    have hne : v (next.symm i) ≠ v (next i) :=
      hinjective.ne (hseparate i)
    have hsub : ({v (next.symm i), v (next i)} : Finset V) ⊆
        G.neighborFinset (v i) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hprev
      · exact (G.mem_neighborFinset _ _).mpr (hedge i)
    have hfull : G.neighborFinset (v i) = {v (next.symm i), v (next i)} := by
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [G.card_neighborFinset_eq_degree, hdegree]
      simp [hne]
    have hy : y = v (next.symm i) ∨ y = v (next i) := by
      have hm := (G.mem_neighborFinset _ _).mpr hxy
      rw [hfull] at hm
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hy with rfl | rfl
    · exact Finset.mem_image.mpr ⟨next.symm i, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨next i, Finset.mem_univ _, rfl⟩
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hx => ih (hclosed hx h)
  intro y
  let i : K := Classical.choice (inferInstance : Nonempty K)
  obtain ⟨p⟩ := hconnected.preconnected (v i) y
  have hy := hwalk p (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
  exact ⟨j, hj⟩

section Actual

section Basic

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n}
    {K : Type*}
    (v : K ↪ Fin n) (haway : ∀ i, v i ≠ z) (next : K ≃ K)
    (hseparate : ∀ i, next.symm i ≠ next i)
    (face : K → VoronoiFace c)
    (hface : ∀ i, (face i).val = {z, v i, v (next i)})

/-- Each ring label denotes its original neighbour of the original centre. -/
def neighbor (i : K) : Neighbor c z :=
  ⟨v i, (haway i).symm, (face i).witness,
    (face i).witness_mem h.no_three_collinear z (by rw [hface]; simp),
    (face i).witness_mem h.no_three_collinear (v i) (by rw [hface]; simp)⟩

theorem neighbor_injective :
    Function.Injective (neighbor h v haway next face hface) := by
  intro i j hij
  exact v.injective (congrArg Subtype.val hij)

include hseparate in
theorem neighbor_link (i : K) :
    (activeLink c z).Adj (neighbor h v haway next face hface i)
      (neighbor h v haway next face hface (next i)) := by
  have hnext : i ≠ next i := by
    intro he
    have hp : next.symm i = i := by
      apply next.injective
      simpa only [next.apply_symm_apply] using he
    exact hseparate i (hp.trans he)
  apply (activeLink_adj_iff _ _).mpr
  refine ⟨(neighbor_injective h v haway next face hface).ne hnext,
    face i, ?_, ?_, ?_⟩
  all_goals rw [hface]
  all_goals simp [neighbor]

end Basic

variable {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (v : K ↪ Fin n) (haway : ∀ i, v i ≠ z) (next : K ≃ K)
    (hseparate : ∀ i, next.symm i ≠ next i)
    (face : K → VoronoiFace c)
    (hface : ∀ i, (face i).val = {z, v i, v (next i)})

include h hz v haway next hseparate face hface

/-- Completeness of the physical neighbour list follows from the real
link, not from a supplied degree or a full-star premise. -/
theorem neighbor_surjective :
    Function.Surjective (neighbor h v haway next face hface) :=
  ring_surjective (activeLink c z) (activeLink_connected h hz)
    (activeLink_degree_two h hz) (neighbor h v haway next face hface)
    (neighbor_injective h v haway next face hface) next hseparate
    (neighbor_link h v haway next hseparate face hface)

def neighborEquiv : K ≃ Neighbor c z :=
  Equiv.ofBijective (neighbor h v haway next face hface)
    ⟨neighbor_injective h v haway next face hface,
      neighbor_surjective h hz v haway next hseparate face hface⟩

theorem actual_neighbor_iff (a : Fin n) :
    VoronoiAdjacent c z a ↔ ∃ i, v i = a := by
  constructor
  · intro ha
    obtain ⟨i, hi⟩ := neighbor_surjective h hz v haway next hseparate face hface ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact (neighbor h v haway next face hface i).property

theorem neighbor_card : Fintype.card (Neighbor c z) = Fintype.card K :=
  (Fintype.card_congr (neighborEquiv h hz v haway next hseparate face hface)).symm

/-- The actual face cardinal is also recovered.  The double counting
uses every original incident face and every original neighbour. -/
theorem incident_face_card : Fintype.card (IncidentFace c z) = Fintype.card K := by
  have hcount := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiSpokeBudget.incident_neighbor_sum h hz (fun _ => (1 : ℝ))
  norm_num [Finset.sum_const] at hcount
  have hn := neighbor_card h hz v haway next hseparate face hface
  rw [hn] at hcount
  have he : (Fintype.card (IncidentFace c z) : ℝ) = (Fintype.card K : ℝ) := by
    linarith
  exact_mod_cast he

/-- The complete complementary spoke budget, with the original centre,
the original neighbour labels, and the physical chord lengths. -/
theorem spoke_budget {U : ℝ} (hU : 0 < U) (hrU : r ≤ U) :
    (∑ i : K, DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (c z) (c (v i))) ≤
      ((Fintype.card K : ℝ) - 2) / 2 := by
  let e := neighborEquiv h hz v haway next hseparate face hface
  have hsum : (∑ i : K, DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (c z) (c (v i))) =
      ∑ j : Neighbor c z, DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (c z) (c j.val) := by
    exact Equiv.sum_comp e (fun j => DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (c z) (c j.val))
  rw [hsum]
  have hb := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.spoke_budget h hU hrU hz
  rw [incident_face_card h hz v haway next hseparate face hface] at hb
  exact hb

end Actual

/-- The only finite ring condition used by a four-face diamond. -/
theorem four_predecessor_ne_successor (i : Fin 4) :
    (finRotate 4).symm i ≠ finRotate 4 i := by
  fin_cases i <;> decide +kernel

/-- Four actual faces around an interior site already imply the sharp
four-spoke resource.  The caller supplies neither a degree nor completeness. -/
theorem four_spoke_budget {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z ∉ unitBoundaryCells c)
    (v : Fin 4 ↪ Fin n) (haway : ∀ i, v i ≠ z)
    (face : Fin 4 → VoronoiFace c)
    (hface : ∀ i, (face i).val = {z, v i, v (finRotate 4 i)})
    (hU : 0 < U) (hrU : r ≤ U) :
    (∑ i : Fin 4, DiskCovering.Geometry.Basic.TriangleChordAngles.phase U (c z) (c (v i))) ≤ 1 := by
  have hb := spoke_budget h hz v haway (finRotate 4)
    four_predecessor_ne_successor face hface hU hrU
  norm_num only [Fintype.card_fin] at hb
  exact hb

end
end DiskCovering.N25.Lower.Geometry.ClosedVoronoiStar
