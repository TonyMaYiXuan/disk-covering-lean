module

public import DiskCovering.N23.Lower.Classification.B15TwoCapSupport

@[expose] public section

/-! Actual short-ear tips and original owner windows.  A true outer ear
tip cannot be adjacent to any interior site, hence cannot occur in any
actual shallow fan.  Without a long cap, these are exactly all missed
owners.  Three actual short ears contain two disjoint three-owner
windows by the already proved three-ear chain.  The new positional
argument is modular arithmetic on positions zero through six; it adds
no finite catalogue or native gate.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- This statement concerns every owner in every actual fan, not only
the selected support owner of that fan. No B15 or cap-count hypothesis
is needed for the actual short-ear tip exclusion. -/
theorem short_ear_tip_not_fanOwnerUnion (hq : D.outsideCentral.card = 0)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    advance a 1 ∉ D.fanOwnerUnion hq := by
  intro hmem
  obtain ⟨i, hi⟩ := (D.mem_fanOwnerUnion hq _).mp hmem
  obtain ⟨f, hf⟩ := D.short_ear_vertices ha
  have hf' : f.val = {D.boundary.owner a, D.boundary.owner (finRotate D.B a),
      D.boundary.owner (finRotate D.B (finRotate D.B a))} := by
    simpa only [advance, Function.iterate_succ_apply', Function.iterate_zero_apply] using hf
  have hadj := D.fanOwners_adjacent hq i (advance a 1) hi
  apply D.outer_ear_tip_no_inner_neighbor a f hf'
    (D.centralBlock_interior (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).1)
  exact voronoiDualGraph_symmetric D.center hadj

theorem short_ear_tip_missed (hq : D.outsideCentral.card = 0)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    advance a 1 ∈ D.missedFanOwners hq :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, D.short_ear_tip_not_fanOwnerUnion hq ha⟩

/-- All omitted original owners, and only those owners, are actual
short-ear tips when no long cap occurs. -/
theorem b15_no_long_missed_owners_eq (hB : D.B = 15)
    (hq : D.outsideCentral.card = 0) (hl : D.longChordStarts.card = 0) :
    D.missedFanOwners hq = D.shortEarStarts.image (finRotate D.B) := by
  apply le_antisymm
  · intro j hj
    exact D.missed_owner_is_short_tip hB hq hl hj
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    simpa only [advance, Function.iterate_succ_apply', Function.iterate_zero_apply] using
      D.short_ear_tip_missed hq ha

theorem b15_no_long_missed_owner_card (hB : D.B = 15)
    (hq : D.outsideCentral.card = 0) (hl : D.longChordStarts.card = 0) :
    (D.missedFanOwners hq).card = D.capCount := by
  rw [D.b15_no_long_missed_owners_eq hB hq hl,
    Finset.card_image_of_injective _ (finRotate D.B).injective,
    D.b15_cap_count_eq hB, hl, Nat.add_zero]

/-- A genuine short ear may contribute only its two base endpoints to
the original central fans. The tip remains a covering owner, but it is
not silently retained as a selected supporter. -/
theorem short_ear_fan_inter_subset_endpoints (hq : D.outsideCentral.card = 0)
    {a : Fin D.B} (ha : a ∈ D.shortEarStarts) :
    window a ∩ D.fanOwnerUnion hq ⊆ {a, advance a 2} := by
  intro o ho
  rcases Finset.mem_inter.mp ho with ⟨hw, hf⟩
  have hw' : window a = {a, advance a 1, advance a 2} := by
    simp only [window, advance, Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hw'] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  rcases hw with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (D.short_ear_tip_not_fanOwnerUnion hq ha hf).elim
  · exact Or.inr rfl

private theorem advance_seven_injective (hB : D.B = 15) (a : Fin D.B) :
    Function.Injective (fun k : Fin 7 => advance a k.val) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  simp only [advance, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val, hB] at hval
  have hi := i.isLt
  have hj := j.isLt
  have ha := a.isLt
  simp only [hB] at ha
  omega

/-- Positions 0,1,2 and 4,5,6 are disjoint on the original fifteen-cycle.
This is an arithmetic proof, with no list of cyclic cases. -/
theorem b15_short_chain_end_windows_disjoint (hB : D.B = 15) (a : Fin D.B) :
    Disjoint (window a) (window (advance a 4)) := by
  apply Finset.disjoint_left.mpr
  intro o ho hp
  rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] at ho hp
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ho
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
  have hjoin : advance (advance a 4) j.val = advance a (j.val + 4) := by
    change (finRotate D.B)^[j.val] ((finRotate D.B)^[4] a) =
      (finRotate D.B)^[j.val + 4] a
    rw [Function.iterate_add_apply]
  let ii : Fin 7 := ⟨i.val, by have h := i.isLt; omega⟩
  let jj : Fin 7 := ⟨j.val + 4, by have h := j.isLt; omega⟩
  have he : advance a ii.val = advance a jj.val := by
    exact hi.trans (hj.symm.trans hjoin)
  have he' := congrArg Fin.val (D.advance_seven_injective hB a he)
  have hib := i.isLt
  have hjb := j.isLt
  change i.val = j.val + 4 at he'
  omega

/-- Among three actual short caps, choose the first and last members of
the already proved actual three-ear chain. Their original owner windows
are completely disjoint. -/
theorem b15_three_short_ears_disjoint_pair (hB : D.B = 15)
    (hs : D.shortEarStarts.card = 3) :
    ∃ a ∈ D.shortEarStarts, ∃ b ∈ D.shortEarStarts,
      Disjoint (window a) (window b) := by
  let e : Fin 3 ↪o Fin D.B := D.shortEarStarts.orderEmbOfFin hs
  have he (j : Fin 3) : e j ∈ D.shortEarStarts :=
    D.shortEarStarts.orderEmbOfFin_mem hs j
  obtain ⟨a, hchain⟩ := D.three_short_ears_chain hB (he 0) (he 1) (he 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hsub : ({e 0, e 1, e 2} : Finset (Fin D.B)) ⊆ D.shortEarStarts := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact he 0
    · exact he 1
    · exact he 2
  rw [hchain] at hsub
  exact ⟨a, hsub (by simp), advance a 4, hsub (by simp),
    D.b15_short_chain_end_windows_disjoint hB a⟩

theorem b15_three_cap_no_long_disjoint_short_pair (hB : D.B = 15)
    (hc : D.capCount = 3) (hl : D.longChordStarts.card = 0) :
    ∃ a ∈ D.shortEarStarts, ∃ b ∈ D.shortEarStarts,
      Disjoint (window a) (window b) := by
  have hs := D.b15_cap_count_eq hB
  apply D.b15_three_short_ears_disjoint_pair hB
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
