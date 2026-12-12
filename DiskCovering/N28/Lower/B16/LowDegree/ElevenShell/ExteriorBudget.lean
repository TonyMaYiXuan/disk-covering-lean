module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.Sector37

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

noncomputable section

/-- Full central area in the original positive shell order. The proof
uses all actual central faces, regardless of their triangulation. -/
theorem shell_area_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (D : Data c (originalBlock root))
    (h11 : D.size = 11) (label : Fin 12 ↪ Fin 28)
    (hrim : rim c (originalBlock root) = shellEdges label) :
    (∑ i : Fin 11, cross (c (label (Fin.castSucc i))) (c (label (Fin.castSucc (i+1))))) / 2 ≤
      11 * (3 * Real.sqrt 3 / 4) * r^2 := by
  have hbound := complement_budget h (originalBlock root) ∅ (Finset.empty_subset _)
    (patch_size h C h16 root hroot D h11).2
  simp only [Finset.sum_empty, sub_zero, Finset.card_empty, Nat.sub_zero, Nat.cast_ofNat] at hbound
  rw [hrim, shellEdges, Finset.sum_image] at hbound
  · linarith only [hbound]
  · intro i _ j _ he
    exact Fin.castSucc_injective 11 (label.injective (congrArg Prod.fst he))

/-- The full owner polygon uses the thirty-eight original faces. -/
theorem owner_area_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (hr : r < 1/2) :
    (∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))) / 2 ≤
      38 * (3 * Real.sqrt 3 / 4) * r^2 := by
  have count := face_count C h hr
  have h38 : (voronoiFaces c).card = 38 := by omega
  have bound := Classification.FaceBudget.budget C h hr
  rw [h38] at bound
  norm_num at bound
  linarith only [bound]

/-- Signed twice-area in the positive orientation anchored at an actual
directed edge. -/
theorem face_value_of_edge {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b d : Fin n}
    (hval : f.val = {a,b,d}) (hda : d ≠ a) (hdb : d ≠ b)
    (he : (a,b) ∈ directedEdges (positiveTriangle f)) :
    (∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2)) =
      cross (c a) (c b) + cross (c b) (c d) + cross (c d) (c a) := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hverts : t.vertices = {a,b,d} := (positiveTriangle_vertices f).trans hval
  have hd : d ∈ t.vertices := by simp [hverts]
  have ne1 : (t.a,t.b) ≠ (t.b,t.c) := fun he => ht.1.ne (congrArg Prod.fst he)
  have ne2 : (t.a,t.b) ≠ (t.c,t.a) := fun he => ht.2.2.ne (congrArg Prod.fst he).symm
  have ne3 : (t.b,t.c) ≠ (t.c,t.a) := fun he => ht.2.1.ne (congrArg Prod.fst he)
  change (a,b) ∈ directedEdges t at he
  change (∑ e ∈ directedEdges t, cross (c e.1) (c e.2)) = _
  simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    ne1, ne2, ne3, or_self, not_false_eq_true, Finset.sum_singleton]
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals rcases hd with rfl | rfl | rfl <;> first | contradiction | ac_rfl

/-- Each removed SOO triangle is the original face of one owner edge.
Its interior third site makes these sixteen faces distinct. Subtracting
them from the actual owner area leaves twenty-two face caps. -/
theorem owner_minus_soo_budget {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (hr : r < 1/2)
    (f : Fin C.count → VoronoiFace c) (k : Fin C.count → Fin 28)
    (hk : ∀ i, k i ∉ unitBoundaryCells c)
    (hval : ∀ i, (f i).val = {C.owner i, C.owner (C.next i), k i}) :
    ((∑ i, cross (c (C.owner i)) (c (C.owner (C.next i)))) -
      ∑ i, (cross (c (C.owner i)) (c (C.owner (C.next i))) +
        cross (c (C.owner (C.next i))) (c (k i)) + cross (c (k i)) (c (C.owner i)))) / 2 ≤
      22 * (3 * Real.sqrt 3 / 4) * r^2 := by
  have hlabels (i : Fin C.count) :
      (f i).val ∩ unitBoundaryCells c = {C.owner i, C.owner (C.next i)} := by
    rw [hval i]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx | rfl, hboundary⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · exact False.elim (hk i hboundary)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, C.owner_boundary i⟩
      · exact ⟨Or.inr (Or.inl rfl), C.owner_boundary (C.next i)⟩
  have hEdge (i : Fin C.count) : (C.owner i, C.owner (C.next i)) ∈ rim c Finset.univ := by
    rw [full_rim_eq_outer C h hr]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hf : Function.Injective f := by
    intro i j he
    have hpair := (hlabels i).symm.trans ((congrArg (fun x : VoronoiFace c =>
      x.val ∩ unitBoundaryCells c) he).trans (hlabels j))
    exact C.owner_injective (rim_order_of_edge_eq h (hEdge i) (hEdge j) (Subtype.ext hpair)).1
  let S : Finset (VoronoiFace c) := Finset.univ.image f
  have hS : S.card = 16 := by
    rw [show S = _ from rfl, Finset.card_image_of_injective _ hf]
    simpa using h16
  have hfull : (Finset.univ : Finset (VoronoiFace c)).card = 38 := by
    have count := face_count C h hr
    have h38 : (voronoiFaces c).card = 38 := by omega
    simpa using h38
  let value (g : VoronoiFace c) := ∑ e ∈ directedEdges (positiveTriangle g), cross (c e.1) (c e.2)
  have hcount : ((Finset.univ : Finset (VoronoiFace c)) \ S).card = 22 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hfull, hS]
  have hleft : (∑ g ∈ (Finset.univ : Finset (VoronoiFace c)) \ S, value g) ≤
      22 * (3 * Real.sqrt 3 / 2 * r^2) := by
    calc
      _ ≤ ∑ _g ∈ (Finset.univ : Finset (VoronoiFace c)) \ S, 3 * Real.sqrt 3 / 2 * r^2 :=
        Finset.sum_le_sum (fun g _ => Classification.FaceBudget.face_bound h g)
      _ = _ := by rw [Finset.sum_const, hcount]; norm_num
  have harea (i : Fin C.count) : value (f i) =
      cross (c (C.owner i)) (c (C.owner (C.next i))) +
        cross (c (C.owner (C.next i))) (c (k i)) + cross (c (k i)) (c (C.owner i)) :=
    face_value_of_edge h (f i) (hval i)
      (fun he => hk i (he.symm ▸ C.owner_boundary i))
      (fun he => hk i (he.symm ▸ C.owner_boundary (C.next i)))
      (boundary_face_directed C h hr i (f i) (by simp [hval]) (by simp [hval]))
  have hsum : (∑ g ∈ S, value g) = ∑ i, value (f i) := by
    exact Finset.sum_image (fun _ _ _ _ h => hf h)
  rw [Classification.FaceBudget.owner_eq_faces C h hr]
  change ((∑ g, value g) - _) / 2 ≤ _
  simp_rw [← harea]
  rw [← hsum, ← Finset.sum_sdiff (f := value) (Finset.subset_univ S), add_sub_cancel_right]
  linarith only [hleft]

/-- The two exterior caps in any positive enumeration of the same owners. -/
theorem reindexed_owner_budgets {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (hr : r < 1/2)
    (order : Fin 16 ≃ Fin C.count) (hnext : ∀ i, order (i+1) = C.next (order i))
    (f : Fin 16 → VoronoiFace c) (k : Fin 16 → Fin 28)
    (hk : ∀ i, k i ∉ unitBoundaryCells c)
    (hval : ∀ i, (f i).val = {C.owner (order i), C.owner (order (i+1)), k i}) :
    ((∑ i, cross (c (C.owner (order i))) (c (C.owner (order (i+1))))) / 2 ≤
      38 * (3 * Real.sqrt 3 / 4) * r^2) ∧
    (((∑ i, cross (c (C.owner (order i))) (c (C.owner (order (i+1))))) -
      ∑ i, (cross (c (C.owner (order i))) (c (C.owner (order (i+1)))) +
        cross (c (C.owner (order (i+1)))) (c (k i)) + cross (c (k i)) (c (C.owner (order i))))) / 2 ≤
      22 * (3 * Real.sqrt 3 / 4) * r^2) := by
  let owner (i : Fin C.count) := c (C.owner i)
  let chosen := k ∘ order.symm
  let removed := f ∘ order.symm
  have hchosen (i : Fin C.count) := hk (order.symm i)
  have hremoved (i : Fin C.count) : (removed i).val = {C.owner i, C.owner (C.next i), chosen i} := by
    obtain ⟨j,rfl⟩ := order.surjective i
    simpa only [removed, chosen, Function.comp_apply, Equiv.symm_apply_apply, hnext] using hval j
  simp_rw [hnext]
  have howner := Equiv.sum_comp order (fun i => cross (owner i) (owner (C.next i)))
  have hcut := Equiv.sum_comp order (fun i => cross (owner i) (owner (C.next i)) +
      cross (owner (C.next i)) (c (chosen i)) + cross (c (chosen i)) (owner i))
  simp only [owner, chosen, Function.comp_apply, Equiv.symm_apply_apply] at howner hcut
  rw [howner, hcut]
  exact ⟨owner_area_budget h C h16 hr, owner_minus_soo_budget h C h16 hr removed chosen hchosen hremoved⟩

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
