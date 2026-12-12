module

public import DiskCovering.N23.Lower.Classification.B15TwoCapSupport
meta import DiskCovering.N23.Lower.Classification.B15TwoCapSupport

@[expose] public section

/-! Original owners in the three-cap collar.  A genuine long cap has two
actual faces.  The third outer face is a short ear whose three-owner
window meets the long cap's four-owner window in at most one owner.

A missed owner's complete original star is a path of actual faces.
Consecutive faces share two original owners, so this path cannot change
between the long-cap component and the extra short ear.  Consequently
only the two long-cap middle owners and the extra ear tip can be missed.
The actual OOI starting-owner image then has exactly twelve owners.

The only new finite gate concerns 15 * 15 * 2 = 450 labelled positions
of one short window and one four-owner window.  It checks a boundary-edge
conflict, not a fan word, triangulation, or geometric certificate search.
-/
namespace DiskCovering.N23.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

namespace B15ThreeCapOwners

def threeShapes {b : ℕ} (a c : Fin b) (t : Fin 2) : Fin 4 → Finset (Fin b) :=
  ![DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 0, DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1, window c, window c]

/-- The fourth entry repeats the third solely to use the existing
four-face conflict consumer.  There are only three actual faces. -/
theorem short_long_overlap_check : ∀ b : Fin 16, b.val = 15 →
    ∀ a c : Fin b.val, ∀ t : Fin 2,
      window c ≠ DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 0 →
      2 ≤ (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 ∩ window c).card →
      DiskCovering.N23.Lower.Classification.B15LongCaps.BoundaryConflict (threeShapes a c t) := by
  native_decide

/-- Propagate an actual face-component predicate along the complete
finite path; this is ordinary induction, with no bounded path table. -/
theorem path_predicate_constant {n : ℕ} (hn : 0 < n) (p : Fin n → Prop)
    (hstep : ∀ k : ℕ, ∀ hk : k + 1 < n,
      p ⟨k, by omega⟩ ↔ p ⟨k + 1, hk⟩) :
    ∀ i : Fin n, p i ↔ p ⟨0, hn⟩ := by
  have hrec : ∀ k : ℕ, ∀ hk : k < n, p ⟨k, hk⟩ ↔ p ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk
        rfl
    | succ k ih =>
        intro hk
        exact (hstep k hk).symm.trans (ih (by omega))
  intro i
  exact hrec i.val i.isLt

end B15ThreeCapOwners

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

/-- Two consecutive faces of a missed owner's *complete original* star
share the central owner and the intervening original boundary owner. -/
theorem missed_owner_star_adjacent_inter (hq : D.outsideCentral.card = 0)
    {j : Fin D.B} (hj : j ∈ D.missedFanOwners hq)
    (k : ℕ) (hk : k + 1 < (D.ownerStar j).length - 1) :
    2 ≤ (D.outerIndices ((D.ownerStar j).face ⟨k, by omega⟩) ∩
      D.outerIndices ((D.ownerStar j).face ⟨k + 1, hk⟩)).card := by
  let Q := D.ownerStar j
  have hk' : k+1<Q.length-1 := hk
  let l : Fin (Q.length - 1) := ⟨k, by omega⟩
  let r : Fin (Q.length - 1) := ⟨k + 1, hk⟩
  let v : Fin D.m := Q.vertex ⟨k + 1, by omega⟩
  have hvl : v ∈ (Q.face l).val := by rw [Q.face_vertices]; simp [v, l]
  have hvr : v ∈ (Q.face r).val := by rw [Q.face_vertices]; simp [v, r]
  have hvout := (D.mem_outerFaces _).mp (D.ownerStar_face_outer hq hj l) hvl
  obtain ⟨o, ho⟩ := (D.owner_iff v).mp hvout
  have hjo : j ≠ o := by
    intro he
    apply Q.vertex_ne ⟨k + 1, by omega⟩
    exact ho.symm.trans (congrArg D.boundary.owner he.symm)
  have hs : ({j, o} : Finset (Fin D.B)) ⊆
      D.outerIndices (Q.face l) ∩ D.outerIndices (Q.face r) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · apply Finset.mem_inter.mpr
      constructor <;> apply (D.mem_outerIndices _ _).mpr <;>
        rw [Q.face_vertices] <;> simp
    · exact Finset.mem_inter.mpr
        ⟨(D.mem_outerIndices _ _).mpr (ho.symm ▸ hvl),
          (D.mem_outerIndices _ _).mpr (ho.symm ▸ hvr)⟩
  have hc := Finset.card_le_card hs
  have hpair : ({j, o} : Finset (Fin D.B)).card = 2 := by simp [hjo]
  rw [hpair] at hc
  simpa only [l, r] using hc

/-- If a complete original owner star consists of one short-ear face,
the owner is the actual middle owner of that short ear. -/
theorem owner_star_constant_short_tip (hB : D.B = 15) (j c : Fin D.B)
    (F : D.Face) (hF : D.outerIndices F = window c)
    (hall : ∀ k, (D.ownerStar j).face k = F) : j = advance c 1 := by
  let Q := D.ownerStar j
  have hlen : Q.length = 2 := by
    have ht := Q.length_ge_two
    by_contra hn
    have hthree : 3 ≤ Q.length := by omega
    let k0 : Fin (Q.length - 1) := ⟨0, by omega⟩
    let k1 : Fin (Q.length - 1) := ⟨1, by omega⟩
    have he := Q.face.injective ((hall k0).trans (hall k1).symm)
    have he' := congrArg Fin.val he
    change (0 : ℕ) = 1 at he'
    omega
  let k : Fin (Q.length - 1) := ⟨0, by have h := Q.length_ge_two; omega⟩
  have hlast : (⟨1, by have h := Q.length_ge_two; omega⟩ : Fin Q.length) =
      ⟨Q.length - 1, by have h := Q.length_ge_two; omega⟩ := Fin.ext (by change (1 : ℕ) = Q.length - 1; omega)
  have hvertices : F.val = {D.boundary.owner j,
      D.boundary.owner (D.boundary.next j),
      D.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j)} := by
    rw [←hall k, Q.face_vertices]
    change {D.boundary.owner j, Q.vertex ⟨0, _⟩, Q.vertex ⟨1, _⟩} = _
    rw [Q.first_eq, hlast, Q.last_eq]
  let b := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary j
  have hbn : finRotate D.B b = j := (finRotate D.B).apply_symm_apply j
  have hindices : D.outerIndices F = window b := by
    ext o
    rw [D.mem_outerIndices, hvertices]
    simp only [window, hbn, D.boundary.next_eq_finRotate,
      D.owner_injective.eq_iff, Finset.mem_insert, Finset.mem_singleton, b]
    tauto
  have hbc : b = c := (DiskCovering.N23.Lower.Classification.B15Caps.shape_unique_check
    ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩ hB).1 b c
      (hindices.symm.trans hF)
  simpa only [hbc, advance, Function.iterate_succ_apply',
    Function.iterate_zero_apply] using hbn.symm

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

theorem member_indices_subset_window (f : D.Face) (hf : f = P.ear ∨ f = P.outer) :
    D.outerIndices f ⊆ DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 := by
  rcases hf with rfl | rfl
  · rw [show D.outerIndices P.ear = DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 0 from P.face_indices 0]
    exact DiskCovering.N23.Lower.Classification.B15TwoCapOwners.shape_subset_window a P.diagonal 0
  · rw [show D.outerIndices P.outer = DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 1 from P.face_indices 1]
    exact DiskCovering.N23.Lower.Classification.B15TwoCapOwners.shape_subset_window a P.diagonal 1

/-- Every other original outer face is short: a second long face would
have the same three-step chord and hence be the same actual face. -/
theorem other_outer_face_short (hB : D.B = 15) (F : D.Face)
    (hF : F ∈ D.outerFaces) (hne : F ≠ P.outer) :
    ∃ c : Fin D.B, D.outerIndices F = window c := by
  obtain ⟨c, hc | ⟨t, ht⟩⟩ := D.b15_outer_face_kind hB F hF
  · exact ⟨c, hc⟩
  · have ha := D.long_shape_chord hB P.outer (P.face_indices 1)
    have hc := D.long_shape_chord hB F ht
    have hac := Finset.card_le_one.mp (D.b15_long_chord_count_le_one hB) a ha c hc
    subst c
    have hval : F.val = (DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1).image D.boundary.owner := by
      rw [←D.outerIndices_image F hF, ht]
    obtain ⟨Q, hQ, _⟩ := D.long_cap_from_face hB a t F hval
    exact (hne ((D.long_cap_outer_unique hB P Q).trans hQ).symm).elim

theorem extra_short_window_inter_le_one (hB : D.B = 15) (c : Fin D.B)
    (F : D.Face) (hF : D.outerIndices F = window c) (hne : F ≠ P.ear)
    (hFo : F ∈ D.outerFaces) :
    (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 ∩ window c).card ≤ 1 := by
  have hshape : window c ≠ DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal 0 := by
    intro he
    apply hne
    apply Subtype.ext
    rw [←D.outerIndices_image F hFo, hF, he]
    exact P.ear_vertices.symm
  by_contra hn
  have hconf := DiskCovering.N23.Lower.Classification.B15ThreeCapOwners.short_long_overlap_check
    ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩ hB a c P.diagonal hshape (by omega)
  apply D.actual_four_faces_no_conflict ![P.ear, P.outer, F, F]
    (DiskCovering.N23.Lower.Classification.B15ThreeCapOwners.threeShapes a c P.diagonal) ?_ (Or.inl hconf)
  intro i
  fin_cases i
  · exact P.face_indices 0
  · exact P.face_indices 1
  · exact hF
  · exact hF

/-- The actual third outer face and its disjoint-interior owner window. -/
theorem three_cap_third_ear (hB : D.B = 15) (hc : D.capCount = 3) :
    ∃ c : Fin D.B, ∃ F : D.Face, F ∈ D.outerFaces ∧
      D.outerIndices F = window c ∧ F ≠ P.ear ∧ F ≠ P.outer ∧
      D.outerFaces = {P.ear, P.outer, F} ∧
      (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 ∩ window c).card ≤ 1 := by
  have hex : ∃ F ∈ D.outerFaces, F ≠ P.ear ∧ F ≠ P.outer := by
    by_contra hn
    have hs : D.outerFaces ⊆ {P.ear, P.outer} := by
      intro F hF
      by_cases he : F = P.ear
      · simp [he]
      · have ho : F = P.outer := by
          by_contra ho
          exact hn ⟨F, hF, he, ho⟩
        simp [ho]
    have hcard := Finset.card_le_card hs
    have hpair : ({P.ear, P.outer} : Finset D.Face).card = 2 := by
      simp [P.ear_ne_outer hB]
    have hthree : D.outerFaces.card = 3 := hc
    omega
  obtain ⟨F, hFo, hFe, hFp⟩ := hex
  obtain ⟨c, hFc⟩ := P.other_outer_face_short hB F hFo hFp
  have hsub : ({P.ear, P.outer, F} : Finset D.Face) ⊆ D.outerFaces := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact P.face_outer 0
    · exact P.face_outer 1
    · exact hFo
  have hcard : ({P.ear, P.outer, F} : Finset D.Face).card = 3 := by
    simp [P.ear_ne_outer hB, hFe.symm, hFp.symm]
  have hthree : D.outerFaces.card = 3 := hc
  have hcomplete : D.outerFaces = {P.ear, P.outer, F} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨c, F, hFo, hFc, hFe, hFp, hcomplete,
    P.extra_short_window_inter_le_one hB c F hFc hFe hFo⟩

/-- A complete owner star lying in the two long-cap faces has a middle
owner. Completeness, not only the two boundary faces, is the input. -/
theorem owner_star_long_middle (hB : D.B = 15) (j : Fin D.B)
    (hall : ∀ k, (D.ownerStar j).face k = P.ear ∨
      (D.ownerStar j).face k = P.outer) :
    j = advance a 1 ∨ j = advance a 2 := by
  let b := (finRotate D.B).symm j
  have hbn : D.boundary.next b = j := by
    rw [D.boundary.next_eq_finRotate]
    exact (finRotate D.B).apply_symm_apply j
  obtain ⟨k, hk⟩ := (D.ownerStar j).face_complete (D.boundaryFace j) trivial
    (D.boundaryFace_contains j).1
  obtain ⟨l, hl⟩ := (D.ownerStar j).face_complete (D.boundaryFace b) trivial
    (hbn ▸ (D.boundaryFace_contains b).2)
  have hs := P.member_indices_subset_window (D.boundaryFace j) (hk ▸ hall k)
  have ht := P.member_indices_subset_window (D.boundaryFace b) (hl ▸ hall l)
  apply DiskCovering.N23.Lower.Classification.B15TwoCapOwners.four_window_middle_check
    ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩ hB a j
  · exact hs ((D.mem_outerIndices _ _).mpr (D.boundaryFace_contains j).1)
  · apply hs
    apply (D.mem_outerIndices _ _).mpr
    simpa only [D.boundary.next_eq_finRotate] using (D.boundaryFace_contains j).2
  · exact ht ((D.mem_outerIndices _ _).mpr (D.boundaryFace_contains b).1)

/-- Propagate the component across every adjacent pair in the original
star. An extra ear and a long-cap face cannot share its actual edge. -/
theorem missed_owner_component (hq : D.outsideCentral.card = 0)
    {j : Fin D.B} (hj : j ∈ D.missedFanOwners hq)
    (c : Fin D.B) (F : D.Face) (hF : D.outerIndices F = window c)
    (hcomplete : D.outerFaces = {P.ear, P.outer, F})
    (hover : (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 ∩ window c).card ≤ 1) :
    (∀ k, (D.ownerStar j).face k = F) ∨
      (∀ k, (D.ownerStar j).face k = P.ear ∨ (D.ownerStar j).face k = P.outer) := by
  let Q := D.ownerStar j
  have hkind (k : Fin (Q.length - 1)) :
      Q.face k = P.ear ∨ Q.face k = P.outer ∨ Q.face k = F := by
    have h := D.ownerStar_face_outer hq hj k
    rw [hcomplete] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  have hlong (k : Fin (Q.length - 1)) (hk : Q.face k ≠ F) :
      Q.face k = P.ear ∨ Q.face k = P.outer := by
    rcases hkind k with he | ho | hf
    · exact Or.inl he
    · exact Or.inr ho
    · exact (hk hf).elim
  have hbad (k l : Fin (Q.length - 1))
      (hcard : 2 ≤ (D.outerIndices (Q.face k) ∩ D.outerIndices (Q.face l)).card)
      (hk : Q.face k = F) (hl : Q.face l ≠ F) : False := by
    have hs := P.member_indices_subset_window (Q.face l) (hlong l hl)
    have hsub : D.outerIndices (Q.face k) ∩ D.outerIndices (Q.face l) ⊆
        DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4 ∩ window c := by
      intro o ho
      rcases Finset.mem_inter.mp ho with ⟨ho0, ho1⟩
      exact Finset.mem_inter.mpr ⟨hs ho1, by simpa only [hk, hF] using ho0⟩
    have h := (Finset.card_le_card hsub).trans hover
    omega
  have hstep (k : ℕ) (hk : k + 1 < Q.length - 1) :
      Q.face ⟨k, by omega⟩ = F ↔ Q.face ⟨k + 1, hk⟩ = F := by
    have hcard := D.missed_owner_star_adjacent_inter hq hj k hk
    constructor
    · intro he
      by_contra hn
      exact hbad _ _ hcard he hn
    · intro he
      by_contra hn
      apply hbad _ _ (by simpa only [Finset.inter_comm] using hcard) he hn
  have hpos : 0 < Q.length - 1 := by have h := Q.length_ge_two; omega
  have hconstant := DiskCovering.N23.Lower.Classification.B15ThreeCapOwners.path_predicate_constant hpos
    (fun k => Q.face k = F) hstep
  by_cases hzero : Q.face ⟨0, hpos⟩ = F
  · exact Or.inl (fun k => (hconstant k).mpr hzero)
  · apply Or.inr
    intro k
    apply hlong k
    intro hk
    exact hzero ((hconstant k).mp hk)

include P in
theorem three_cap_missed_owner_subset (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) :
    ∃ c : Fin D.B, D.missedFanOwners hq ⊆ {advance a 1, advance a 2, advance c 1} := by
  obtain ⟨c, F, hFo, hF, hFe, hFp, hcomplete, hover⟩ := P.three_cap_third_ear hB hc
  refine ⟨c, ?_⟩
  intro j hj
  rcases P.missed_owner_component hq hj c F hF hcomplete hover with hall | hall
  · have he := D.owner_star_constant_short_tip hB j c F hF hall
    simp [he]
  · rcases P.owner_star_long_middle hB j hall with he | he
    · simp [he]
    · simp [he]

include P in
theorem three_cap_missed_owner_count (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : (D.missedFanOwners hq).card ≤ 3 := by
  obtain ⟨c, hsub⟩ := P.three_cap_missed_owner_subset hB hc hq
  have hpair : ({advance a 2, advance c 1} : Finset (Fin D.B)).card ≤ 2 := by
    by_cases he : advance a 2 = advance c 1 <;> simp [he]
  have hthree := Finset.card_insert_le (advance a 1)
    ({advance a 2, advance c 1} : Finset (Fin D.B))
  exact (Finset.card_le_card hsub).trans (by omega)

end LongCap

theorem b15_three_cap_missed_owner_count (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : (D.missedFanOwners hq).card ≤ 3 := by
  by_cases hl : D.longChordStarts.card = 0
  · have hs := D.b15_cap_count_eq hB
    have h := D.missed_owner_count_no_long hB hq hl
    omega
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hl)
    obtain ⟨P⟩ := D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
    exact P.three_cap_missed_owner_count hB hc hq

theorem b15_three_cap_fanOwnerUnion_card (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : 12 ≤ (D.fanOwnerUnion hq).card := by
  have h := D.b15_three_cap_missed_owner_count hB hc hq
  rw [missedFanOwners, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin] at h
  omega

theorem b15_three_cap_fanPosition_injective (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : Function.Injective (D.fanPosition hq) := by
  apply D.fanPosition_injective_of_union_card hq
  have hs := D.fanLength_sum_add_caps hq
  have hu := D.b15_three_cap_fanOwnerUnion_card hB hc hq
  rw [hB, hc] at hs
  omega

theorem b15_three_cap_fanOwnerUnion_card_eq (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : (D.fanOwnerUnion hq).card = 12 := by
  rw [←D.fanPosition_image hq,
    Finset.card_image_of_injective _ (D.b15_three_cap_fanPosition_injective hB hc hq),
    Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hs := D.fanLength_sum_add_caps hq
  rw [hB, hc] at hs
  omega

theorem b15_three_cap_missed_owner_card_eq (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) : (D.missedFanOwners hq).card = 3 := by
  rw [missedFanOwners, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, D.b15_three_cap_fanOwnerUnion_card_eq hB hc hq]
  omega

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

include P in
theorem three_cap_missed_owners_eq (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) :
    ∃ c : Fin D.B, D.missedFanOwners hq = {advance a 1, advance a 2, advance c 1} := by
  obtain ⟨c, hsub⟩ := P.three_cap_missed_owner_subset hB hc hq
  refine ⟨c, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [D.b15_three_cap_missed_owner_card_eq hB hc hq]
  have hpair : ({advance a 2, advance c 1} : Finset (Fin D.B)).card ≤ 2 := by
    by_cases he : advance a 2 = advance c 1 <;> simp [he]
  have hthree := Finset.card_insert_le (advance a 1)
    ({advance a 2, advance c 1} : Finset (Fin D.B))
  omega

include P in
/-- The original two long-cap middle owners really are absent from all
central fans, and therefore from every selected support-owner set. -/
theorem three_cap_middles_missed (hB : D.B = 15) (hc : D.capCount = 3)
    (hq : D.outsideCentral.card = 0) :
    advance a 1 ∈ D.missedFanOwners hq ∧ advance a 2 ∈ D.missedFanOwners hq := by
  obtain ⟨c, he⟩ := P.three_cap_missed_owners_eq hB hc hq
  rw [he]
  simp

end LongCap

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
