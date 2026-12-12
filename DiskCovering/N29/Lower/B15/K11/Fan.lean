module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! On an eleven-edge shell, the original inside triangles determine a word
of deep vertices. A run of four gives one group of actual faces with a
common deep vertex, available to any certificate using just those faces. -/

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven

open scoped BigOperators

private def sides (label : Fin 11 → Fin 3) (x : Fin 3) : Finset (Fin 11) :=
  Finset.univ.filter fun i => label i = x

private def changes (label : Fin 11 → Fin 3) : Finset (Fin 11) :=
  Finset.univ.filter fun i => label (i - 1) ≠ label i

private def starts (label : Fin 11 → Fin 3) (x : Fin 3) : Finset (Fin 11) :=
  (changes label).filter fun i => label i = x

private def changesAt (label : Fin 11 → Fin 3) (x : Fin 3) : Finset (Fin 11) :=
  (changes label).filter fun i => label (i - 1) = x ∨ label i = x

private theorem starts_mem {label : Fin 11 → Fin 3} {x : Fin 3} {i : Fin 11} :
    i ∈ starts label x ↔ label i = x ∧ label (i - 1) ≠ x := by
  simp only [starts, changes, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

private theorem side_count (label : Fin 11 → Fin 3) : (∑ x, (sides label x).card) = 11 := by
  unfold sides
  rw [← Finset.card_eq_sum_card_fiberwise (f := label) (fun _ _ => Finset.mem_univ _)]
  simp

private theorem start_count (label : Fin 11 → Fin 3) :
    (∑ x, (starts label x).card) = (changes label).card := by
  unfold starts
  exact (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

/-- At each deep vertex the number of entries equals the number of exits,
because predecessor is a permutation of the original shell. -/
private theorem changesAt_card (label : Fin 11 → Fin 3) (x : Fin 3) :
    (changesAt label x).card = 2 * (starts label x).card := by
  let now := sides label x
  let before : Finset (Fin 11) := Finset.univ.filter fun i => label (i - 1) = x
  have shift : ∀ i : Fin 11, i + 1 - 1 = i ∧ i - 1 + 1 = i := by decide +kernel
  have shifted : before = now.image (· + 1) := by
    ext i
    simp only [before, now, sides, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨i - 1, h, (shift i).2⟩
    · rintro ⟨j, hj, rfl⟩
      rwa [(shift j).1]
  have count : before.card = now.card := by
    rw [shifted, Finset.card_image_of_injective]
    intro a b h
    exact ((shift a).1.symm.trans (congrArg (fun i : Fin 11 => i - 1) h)).trans (shift b).1
  have entries : starts label x = now \ before := by
    ext i
    simp [starts_mem, now, sides, before]
  have crossings : changesAt label x = (now \ before) ∪ (before \ now) := by
    ext i
    by_cases old : label (i - 1) = x <;> by_cases new : label i = x
    · simp [changesAt, changes, now, sides, before, old, new]
    · simp [changesAt, changes, now, sides, before, old, new, ne_comm]
    · simp [changesAt, changes, now, sides, before, old, new]
    · simp [changesAt, changes, now, sides, before, old, new]
  have disjoint : Disjoint (now \ before) (before \ now) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have a := Finset.card_sdiff_add_card_inter now before
  have b := Finset.card_sdiff_add_card_inter before now
  rw [Finset.inter_comm before now] at b
  rw [crossings, entries, Finset.card_union_of_disjoint disjoint]
  omega

private def firstThree (j : Fin 11) : Finset (Fin 11) := {j, j + 1, j + 2}

/-- If four consecutive sides never have the same label, each run accounts
for at most the first three sides following its start. -/
private theorem sides_le_three_runs (label : Fin 11 → Fin 3)
    (noFour : ¬ ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4, label (j + Fin.castLE (by decide) t) = x)
    (x : Fin 3) : (sides label x).card ≤ 3 * (starts label x).card := by
  have shifts : ∀ i : Fin 11,
      i - 2 - 1 = i - 3 ∧ (i - 3 + 1 = i - 2) ∧ (i - 3 + 2 = i - 1) ∧ i - 3 + 3 = i ∧
      i - 1 - 1 = i - 2 ∧ i - 1 + 1 = i ∧ i - 2 + 2 = i := by decide +kernel
  have covered : sides label x ⊆ (starts label x).biUnion firstThree := by
    intro i hi
    have h0 : label i = x := (Finset.mem_filter.mp hi).2
    obtain ⟨s₀, s₁, s₂, s₃, s₄, s₅, s₆⟩ := shifts i
    by_cases h1 : label (i - 1) = x
    · by_cases h2 : label (i - 2) = x
      · have h3 : label (i - 3) ≠ x := by
          intro h3
          apply noFour
          refine ⟨i - 3, x, ?_⟩
          intro t
          fin_cases t
          · change label (i - 3 + 0) = x
            simpa using h3
          · change label (i - 3 + 1) = x
            rw [s₁, h2]
          · change label (i - 3 + 2) = x
            rw [s₂, h1]
          · change label (i - 3 + 3) = x
            rw [s₃, h0]
        exact Finset.mem_biUnion.mpr ⟨i - 2, starts_mem.mpr ⟨h2, by rwa [s₀]⟩,
          by simp [firstThree, s₆]⟩
      · exact Finset.mem_biUnion.mpr ⟨i - 1, starts_mem.mpr ⟨h1, by rwa [s₄]⟩,
          by simp [firstThree, s₅]⟩
    · exact Finset.mem_biUnion.mpr ⟨i, starts_mem.mpr ⟨h0, h1⟩, by simp [firstThree]⟩
  calc
    (sides label x).card ≤ ((starts label x).biUnion firstThree).card :=
      Finset.card_le_card covered
    _ ≤ ∑ j ∈ starts label x, (firstThree j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ starts label x, 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
    _ = 3 * (starts label x).card := by simp [Nat.mul_comm]

private theorem four_consecutive_sides (label : Fin 11 → Fin 3)
    (shape : (changes label).card ≤ 3 ∨
      ∃ middle : Fin 3, (sides label middle).card ≤ 4 ∧
        ∀ x, x ≠ middle → (starts label x).card ≤ 1) :
    ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4, label (j + Fin.castLE (by decide) t) = x := by
  by_contra noFour
  have three := sides_le_three_runs label noFour
  have sum := side_count label
  rcases shape with triangle | ⟨middle, hm, ends⟩
  · have total := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin 3))) => three x)
    rw [sum, ← Finset.mul_sum, start_count] at total
    omega
  · have bound (x : Fin 3) : (sides label x).card ≤ if x = middle then 4 else 3 := by
      split_ifs with eq
      · simpa only [eq] using hm
      · have := three x
        have := ends x eq
        omega
    have total := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin 3))) => bound x)
    have caps : ∀ m : Fin 3, (∑ x : Fin 3, if x = m then 4 else 3) = 10 := by decide +kernel
    rw [sum, caps middle] at total
    omega

/-- The conclusion returns the four original faces, with the same deep
vertex in each of them and the original cyclic shell indices. -/
private theorem four_consecutive_original_faces {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 → V) (deep : Fin 3 → V)
    (label : Fin 11 → Fin 3)
    (inside : ∀ i, {shell i, shell (i + 1), deep (label i)} ∈ original)
    (shape : (changes label).card ≤ 3 ∨
      ∃ middle : Fin 3, (sides label middle).card ≤ 4 ∧
        ∀ x, x ≠ middle → (starts label x).card ≤ 1) :
    ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4,
      let i := j + Fin.castLE (by decide) t
      {shell i, shell (i + 1), deep x} ∈ original := by
  obtain ⟨j, x, h⟩ := four_consecutive_sides label shape
  exact ⟨j, x, fun t => h t ▸ inside (j + Fin.castLE (by decide) t)⟩

def twoDeepFaces {V : Type*} [DecidableEq V] (original : Finset (Finset V))
    (deep : Fin 3 → V) : Finset (Finset V) :=
  original.filter fun f => (f ∩ Finset.univ.image deep).card = 2

private theorem side_face_injective {V : Type*} [DecidableEq V]
    (shell : Fin 11 ↪ V) (deep : Fin 3 → V) (label : Fin 11 → Fin 3)
    (separate : ∀ i x, shell i ≠ deep x) :
    Function.Injective (fun i => ({shell i, shell (i + 1), deep (label i)} : Finset V)) := by
  have indices (i : Fin 11) :
      (Finset.univ.filter fun j => shell j ∈ ({shell i, shell (i + 1), deep (label i)} : Finset V)) =
        {i, i + 1} := by
    ext j
    simp [shell.injective.eq_iff, separate]
  have edge : Function.Injective (fun i : Fin 11 => ({i, i + 1} : Finset (Fin 11))) := by
    decide +kernel
  intro i j eq
  have same := congrArg (fun f : Finset V => Finset.univ.filter (fun t => shell t ∈ f)) eq
  exact edge ((indices i).symm.trans (same.trans (indices j)))

private theorem side_face_one_deep {V : Type*} [DecidableEq V]
    (shell : Fin 11 ↪ V) (deep : Fin 3 → V) (label : Fin 11 → Fin 3)
    (separate : ∀ i x, shell i ≠ deep x) (i : Fin 11) :
    ({shell i, shell (i + 1), deep (label i)} : Finset V) ∩ Finset.univ.image deep = {deep (label i)} := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(h | h | h), hv⟩
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hv
      exact (separate i j (h.symm.trans eq.symm)).elim
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hv
      exact (separate (i + 1) j (h.symm.trans eq.symm)).elim
    · exact h
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), Finset.mem_image_of_mem deep (Finset.mem_univ _)⟩

private theorem two_deep_counts {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 ↪ V) (deep : Fin 3 ↪ V)
    (label : Fin 11 → Fin 3) (separate : ∀ i x, shell i ≠ deep x)
    (inside : ∀ i, {shell i, shell (i + 1), deep (label i)} ∈ original)
    (size : original.card ≤ 15)
    (interiorEdge : ∀ f ∈ original, ∀ x y, x ≠ y → deep x ∈ f → deep y ∈ f →
      (original.filter fun g => deep x ∈ g ∧ deep y ∈ g).card = 2)
    (degree : ∀ x, (original.filter fun f => deep x ∈ f).card ≤ 8) :
    (twoDeepFaces original deep).card ≤ 3 ∨
      ∃ middle : Fin 3, (original.filter fun f => deep middle ∈ f).card ≤ 8 ∧
        4 ≤ ((twoDeepFaces original deep).filter fun f => deep middle ∈ f).card ∧
        ∀ x, x ≠ middle → ((twoDeepFaces original deep).filter fun f => deep x ∈ f).card ≤ 2 := by
  classical
  let S := (Finset.univ : Finset (Fin 3)).image deep
  let two := twoDeepFaces original deep
  let one := Finset.univ.image (fun i : Fin 11 => ({shell i, shell (i + 1), deep (label i)} : Finset V))
  have one_count : one.card = 11 := by
    simp [one, Finset.card_image_of_injective _ (side_face_injective shell deep label separate)]
  have one_class {f : Finset V} (h : f ∈ one) : f ∈ original ∧ (f ∩ S).card = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨inside i, by rw [side_face_one_deep shell deep label separate, Finset.card_singleton]⟩
  have two_class {f : Finset V} (h : f ∈ two) : f ∈ original ∧ (f ∩ S).card = 2 := Finset.mem_filter.mp h
  by_cases few : two.card ≤ 3
  · exact Or.inl few
  have disjoint : Disjoint one two := Finset.disjoint_left.mpr (fun _ hf hg =>
    (by have a := (one_class hf).2; have b := (two_class hg).2; omega))
  have subset : one ∪ two ⊆ original := by
    intro f hf
    exact (Finset.mem_union.mp hf).elim (fun h => (one_class h).1) (fun h => (two_class h).1)
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, one_count] at bound
  have four : two.card = 4 := by omega
  have cover : one ∪ two = original := by
    refine Finset.eq_of_subset_of_card_le subset ?_
    rwa [Finset.card_union_of_disjoint disjoint, one_count, four]
  have atMostTwo (f : Finset V) (hf : f ∈ original) : (f ∩ S).card ≤ 2 := by
    rcases Finset.mem_union.mp (cover.symm ▸ hf) with h | h
    · exact (one_class h).2.le.trans (by decide)
    · exact (two_class h).2.le
  have point_mem (x : Fin 3) : deep x ∈ S := Finset.mem_image_of_mem deep (Finset.mem_univ x)
  have S_count : S.card = 3 := by simp [S, Finset.card_image_of_injective _ deep.injective]
  have third : ∀ x : Fin 3, ∃ y z : Fin 3, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ ∀ j, j = x ∨ j = y ∨ j = z := by
    decide +kernel
  let omitted (x : Fin 3) := two.filter fun f => deep x ∉ f
  have membership (x : Fin 3) : ∃ y z : Fin 3, y ≠ z ∧
      omitted x = original.filter (fun f => deep y ∈ f ∧ deep z ∈ f) := by
    obtain ⟨y, z, yx, zx, yz, listed⟩ := third x
    have YX := deep.injective.ne yx
    have ZX := deep.injective.ne zx
    have YZ := deep.injective.ne yz
    have rest : S.erase (deep x) = {deep y, deep z} := by
      ext v
      constructor
      · intro h
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
        rcases listed j with rfl | rfl | rfl
        · exact ((Finset.mem_erase.mp h).1 rfl).elim
        · simp
        · simp
      · intro h
        rcases (show v = deep y ∨ v = deep z by simpa using h) with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨YX, point_mem y⟩
        · exact Finset.mem_erase.mpr ⟨ZX, point_mem z⟩
    refine ⟨y, z, yz, ?_⟩
    ext f
    constructor
    · intro h
      obtain ⟨isTwo, notMem⟩ := Finset.mem_filter.mp h
      have sub : f ∩ S ⊆ S.erase (deep x) := fun v hv =>
        Finset.mem_erase.mpr ⟨fun eq => notMem (eq ▸ (Finset.mem_inter.mp hv).1), (Finset.mem_inter.mp hv).2⟩
      have both := Finset.eq_of_subset_of_card_le sub (by rw [rest, (two_class isTwo).2, Finset.card_pair YZ])
      rw [rest] at both
      have yHere : deep y ∈ f ∩ S := by rw [both]; simp
      have zHere : deep z ∈ f ∩ S := by rw [both]; simp
      exact Finset.mem_filter.mpr ⟨(two_class isTwo).1, (Finset.mem_inter.mp yHere).1, (Finset.mem_inter.mp zHere).1⟩
    · intro h
      obtain ⟨hf, fy, fz⟩ := Finset.mem_filter.mp h
      have sub : ({deep y, deep z} : Finset V) ⊆ f ∩ S := by
        simp [Finset.insert_subset_iff, Finset.mem_inter, fy, fz, point_mem]
      have cap : (f ∩ S).card ≤ ({deep y, deep z} : Finset V).card := by rw [Finset.card_pair YZ]; exact atMostTwo f hf
      have both := Finset.eq_of_subset_of_card_le sub cap
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf, ?_⟩, ?_⟩
      · change (f ∩ S).card = 2
        rw [← both, Finset.card_pair YZ]
      · intro all
        have here : deep x ∈ f ∩ S := Finset.mem_inter.mpr ⟨all, point_mem x⟩
        simp [← both, Ne.symm YX, Ne.symm ZX] at here
  have counts (x : Fin 3) : (omitted x).card = 0 ∨ (omitted x).card = 2 := by
    by_cases empty : omitted x = ∅
    · exact Or.inl (by simp [empty])
    obtain ⟨y, z, yz, eq⟩ := membership x
    obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨real, fy, fz⟩ := Finset.mem_filter.mp (eq ▸ hf)
    exact Or.inr (eq.symm ▸ interiorEdge f real y z yz fy fz)
  have port (x : Fin 3) :
      ((two.filter fun f => deep x ∈ f).card) + (omitted x).card = 4 := by
    rw [← four]
    exact Finset.card_filter_add_card_filter_not (fun f => deep x ∈ f)
  have unique (x y : Fin 3) (ne : x ≠ y) : Disjoint (omitted x) (omitted y) := by
    apply Finset.disjoint_left.mpr
    intro f hx hy
    obtain ⟨twoF, noX⟩ := Finset.mem_filter.mp hx
    have noY := (Finset.mem_filter.mp hy).2
    have sub : f ∩ S ⊆ (S.erase (deep x)).erase (deep y) := fun p hp => by
      obtain ⟨fp, sp⟩ := Finset.mem_inter.mp hp
      exact Finset.mem_erase.mpr ⟨fun eq => noY (eq ▸ fp),
        Finset.mem_erase.mpr ⟨fun eq => noX (eq ▸ fp), sp⟩⟩
    have small := Finset.card_le_card sub
    have keep : deep y ∈ S.erase (deep x) := Finset.mem_erase.mpr ⟨deep.injective.ne ne.symm, point_mem y⟩
    rw [(two_class twoF).2, Finset.card_erase_of_mem keep, Finset.card_erase_of_mem (point_mem x), S_count] at small
    omega
  have exhaust : (Finset.univ : Finset (Fin 3)).biUnion omitted = two := by
    ext f
    constructor
    · intro h
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hx).1
    · intro hf
      have missing : ∃ x : Fin 3, deep x ∉ f := by
        by_contra! all
        have sub : S ⊆ f ∩ S := by
          intro p hp
          obtain ⟨j, _, eq⟩ := Finset.mem_image.mp hp
          exact Finset.mem_inter.mpr ⟨eq ▸ all j, hp⟩
        have impossible := Finset.card_le_card sub
        rw [S_count, (two_class hf).2] at impossible
        omega
      obtain ⟨x, hx⟩ := missing
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, hx⟩⟩
  have sum : (omitted 0).card + (omitted 1).card + (omitted 2).card = 4 := by
    rw [← four, ← exhaust, Finset.card_biUnion (fun x _ y _ ne => unique x y ne), Fin.sum_univ_three]
  have pattern : ∃ m : Fin 3, (omitted m).card = 0 ∧ ∀ x, x ≠ m → (omitted x).card = 2 := by
    rcases counts 0 with h0 | h0 <;> rcases counts 1 with h1 | h1 <;> rcases counts 2 with h2 | h2 <;> try omega
    · exact ⟨0, h0, by intro x hx; fin_cases x <;> simp_all⟩
    · exact ⟨1, h1, by intro x hx; fin_cases x <;> simp_all⟩
    · exact ⟨2, h2, by intro x hx; fin_cases x <;> simp_all⟩
  obtain ⟨middle, hm, ends⟩ := pattern
  refine Or.inr ⟨middle, degree middle, ?_, ?_⟩
  · change 4 ≤ (two.filter fun f => deep middle ∈ f).card
    have := port middle
    omega
  · intro x hx
    change (two.filter fun f => deep x ∈ f).card ≤ 2
    have := port x
    have := ends x hx
    omega

private theorem sides_add_twoDeep_le_degree {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 ↪ V) (deep : Fin 3 → V)
    (label : Fin 11 → Fin 3) (separate : ∀ i x, shell i ≠ deep x)
    (inside : ∀ i, {shell i, shell (i + 1), deep (label i)} ∈ original)
    (x : Fin 3) :
    (sides label x).card + ((twoDeepFaces original deep).filter fun f => deep x ∈ f).card ≤
      (original.filter fun f => deep x ∈ f).card := by
  let face (i : Fin 11) : Finset V := {shell i, shell (i + 1), deep (label i)}
  let one := (sides label x).image face
  let two := (twoDeepFaces original deep).filter fun f => deep x ∈ f
  have disjoint : Disjoint one two := by
    apply Finset.disjoint_left.mpr
    intro f hf htwo
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    have d := (Finset.mem_filter.mp (Finset.mem_filter.mp htwo).1).2
    rw [side_face_one_deep shell deep label separate i, Finset.card_singleton] at d
    omega
  have all : one ∪ two ⊆ original.filter (fun f => deep x ∈ f) := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
      have h : label i = x := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨inside i, by simp [face, h]⟩
    · obtain ⟨hf, hx⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hx⟩
  have cap := Finset.card_le_card all
  rwa [Finset.card_union_of_disjoint disjoint, show one.card = (sides label x).card from
    Finset.card_image_of_injective _ (side_face_injective shell deep label separate)] at cap

private theorem card_le_corner_faces {V : Type*} [DecidableEq V]
    (shell : Fin 11 ↪ V) (deep : Fin 3 → V) (separate : ∀ i x, shell i ≠ deep x)
    (positions : Finset (Fin 11)) (faces : Finset (Finset V))
    (witness : ∀ i ∈ positions, ∃ x y, {shell i, deep x, deep y} ∈ faces) :
    positions.card ≤ faces.card := by
  classical
  choose x y actual using (fun i : positions => witness i i.property)
  let face (i : positions) : Finset V := {shell i, deep (x i), deep (y i)}
  have index : Function.Injective face := by
    intro i j eq
    have h : shell i ∈ face j := by rw [← eq]; simp [face]
    have h' : shell i = shell j := by simpa [face, separate] using h
    exact Subtype.ext (shell.injective h')
  have incl : positions.attach.image face ⊆ faces := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    exact actual i
  have h := Finset.card_le_card incl
  rwa [Finset.card_image_of_injective _ index, Finset.card_attach] at h

/-- Restrict the actual two-deep faces to each endpoint of the deep path.
Each shell transition meets a two-deep face at its own shell vertex.
The intervening faces may use the middle deep vertex even if neither
incident shell side does. In the triangular case, count all two-deep faces. -/
private theorem four_consecutive_faces_of_transitions {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 ↪ V) (deep : Fin 3 → V)
    (label : Fin 11 → Fin 3) (disjoint : ∀ i x, shell i ≠ deep x)
    (inside : ∀ i, {shell i, shell (i + 1), deep (label i)} ∈ original)
    (corner : ∀ x, ∀ i ∈ changesAt label x,
      ∃ y, {shell i, deep x, deep y} ∈ twoDeepFaces original deep)
    (shape : (twoDeepFaces original deep).card ≤ 3 ∨
      ∃ middle : Fin 3, (original.filter fun f => deep middle ∈ f).card ≤ 8 ∧
        4 ≤ ((twoDeepFaces original deep).filter fun f => deep middle ∈ f).card ∧
        ∀ x, x ≠ middle → ((twoDeepFaces original deep).filter fun f => deep x ∈ f).card ≤ 2) :
    ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4,
      let i := j + Fin.castLE (by decide) t
      {shell i, shell (i + 1), deep x} ∈ original := by
  apply four_consecutive_original_faces original shell deep label inside
  rcases shape with triangle | ⟨middle, degree, middleFaces, ends⟩
  · left
    have h := card_le_corner_faces shell deep disjoint (changes label)
      (twoDeepFaces original deep) (fun i hi =>
        let hx := Finset.mem_filter.mpr ⟨hi, Or.inr rfl⟩
        let ⟨y, hy⟩ := corner (label i) i hx
        ⟨label i, y, hy⟩)
    exact h.trans triangle
  · right
    have count := sides_add_twoDeep_le_degree original shell deep label disjoint inside middle
    refine ⟨middle, by omega, fun x xne => ?_⟩
    have h := card_le_corner_faces shell deep disjoint (changesAt label x)
      ((twoDeepFaces original deep).filter (fun f => deep x ∈ f)) (fun i hi =>
        let ⟨y, hy⟩ := corner x i hi
        ⟨x, y, Finset.mem_filter.mpr ⟨hy, by simp⟩⟩)
    have bound := h.trans (ends x xne)
    rw [changesAt_card] at bound
    omega

/-- A chordless shell with triangular or path deep core has a run of four
original inside faces with the same deep vertex. A transition may pass
through two DDS faces at the same shell vertex. -/
private theorem four_consecutive_faces {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 ↪ V) (deep : Fin 3 ↪ V)
    (label : Fin 11 → Fin 3) (separate : ∀ i x, shell i ≠ deep x)
    (inside : ∀ i, {shell i, shell (i + 1), deep (label i)} ∈ original)
    (triangles : ∀ f ∈ original, f.card = 3 ∧
      f ⊆ Finset.univ.image shell ∪ Finset.univ.image deep)
    (shellSides : ∀ f ∈ original, ∀ i j, i ≠ j → shell i ∈ f → shell j ∈ f →
      ∃ k, f = {shell k, shell (k + 1), deep (label k)})
    (incidence : ∀ i x, label (i - 1) = x ∨ label i = x →
      2 ≤ (original.filter fun f => shell i ∈ f ∧ deep x ∈ f).card)
    (shape : (twoDeepFaces original deep).card ≤ 3 ∨
      ∃ middle : Fin 3, (original.filter fun f => deep middle ∈ f).card ≤ 8 ∧
        4 ≤ ((twoDeepFaces original deep).filter fun f => deep middle ∈ f).card ∧
        ∀ x, x ≠ middle → ((twoDeepFaces original deep).filter fun f => deep x ∈ f).card ≤ 2) :
    ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4,
      let i := j + Fin.castLE (by decide) t
      {shell i, shell (i + 1), deep x} ∈ original := by
  refine four_consecutive_faces_of_transitions original shell deep label separate inside ?_ shape
  intro x i hi
  have ⟨change, atSide⟩ := Finset.mem_filter.mp hi
  have changed := (Finset.mem_filter.mp change).2
  have shifts : ∀ j : Fin 11, j - 1 + 1 = j ∧ j + 1 - 1 = j := by decide +kernel
  let side (j : Fin 11) : Finset V := {shell j, shell (j + 1), deep (label j)}
  let k := if label i = x then i else i - 1
  let edge := original.filter fun f => shell i ∈ f ∧ deep x ∈ f
  have known : side k ∈ edge := by
    apply Finset.mem_filter.mpr
    refine ⟨inside k, ?_⟩
    by_cases h : label i = x
    · simp [side, k, h]
    · have old := atSide.resolve_right h
      simp [side, k, h, old, (shifts i).1]
  have size := incidence i x atSide
  change 2 ≤ edge.card at size
  have e := Finset.card_erase_add_one known
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (edge.erase (side k)).card by omega)
  obtain ⟨different, hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨real, hs, hx⟩ := Finset.mem_filter.mp hf
  obtain ⟨three, vertices⟩ := triangles f real
  have pairCard : ({shell i, deep x} : Finset V).card = 2 := by simp [separate]
  obtain ⟨u, hu, notPair⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({shell i, deep x} : Finset V).card < f.card by rw [pairCard, three]; decide)
  have faceEq : f = {shell i, deep x, u} := by
    have subset : ({shell i, deep x, u} : Finset V) ⊆ f := by
      simp [Finset.insert_subset_iff, hs, hx, hu]
    have distinct := (show u ≠ shell i ∧ u ≠ deep x by simpa using notPair)
    have card : ({shell i, deep x, u} : Finset V).card = 3 := by
      simp [separate, distinct.1.symm, distinct.2.symm]
    exact (Finset.eq_of_subset_of_card_le subset (three.trans card.symm).le).symm
  rcases Finset.mem_union.mp (vertices hu) with outer | inner
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp outer
    have ij : i ≠ j := fun h => notPair (by subst j; simp)
    obtain ⟨a, ea⟩ := shellSides f real i j ij hs hu
    have sat : i = a ∨ i = a + 1 := by
      simpa [shell.injective.eq_iff, separate, ea] using hs
    have lt : label a = x := by
      have h : deep x = deep (label a) := by
        simpa [ea, fun j => (separate j x).symm] using hx
      exact (deep.injective h).symm
    have same : a = k := by
      rcases sat with rfl | sa
      · simp [k, lt]
      · have eq : a = i - 1 := by rw [sa, (shifts a).2]
        have old : label (i - 1) = x := eq ▸ lt
        have h : label i ≠ x := fun hn => changed (old.trans hn.symm)
        simp [k, h, eq]
    exact (different (same ▸ ea)).elim
  · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp inner
    have ne : deep x ≠ deep y := fun h => notPair (by simp [← h])
    have intersection : f ∩ Finset.univ.image deep = {deep x, deep y} := by
      ext z
      rw [faceEq]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | h | h), hz⟩
        · obtain ⟨t, _, he⟩ := Finset.mem_image.mp hz
          exact (separate i t he.symm).elim
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), Finset.mem_image_of_mem deep (Finset.mem_univ _)⟩
        · exact ⟨Or.inr (Or.inr rfl), Finset.mem_image_of_mem deep (Finset.mem_univ _)⟩
    refine ⟨y, faceEq ▸ Finset.mem_filter.mpr ⟨real, ?_⟩⟩
    simp [intersection, ne]

/-- The shell data used for the fan come directly from the original edge
incidences. In particular, the label on each side is the third vertex of
its unique inside face. -/
theorem four_consecutive_faces_of_edge_incidence {V : Type*} [DecidableEq V]
    (original : Finset (Finset V)) (shell : Fin 11 ↪ V) (deep : Fin 3 ↪ V)
    (separate : ∀ i x, shell i ≠ deep x)
    (triangles : ∀ f ∈ original, f.card = 3 ∧
      f ⊆ Finset.univ.image shell ∪ Finset.univ.image deep)
    (noChord : ∀ f ∈ original, ∀ i j, i ≠ j → shell i ∈ f → shell j ∈ f →
      j = i + 1 ∨ i = j + 1)
    (boundary : ∀ i : Fin 11,
      (original.filter fun f => shell i ∈ f ∧ shell (i + 1) ∈ f).card = 1)
    (internal : ∀ f ∈ original, ∀ i x, shell i ∈ f → deep x ∈ f →
      2 ≤ (original.filter fun g => shell i ∈ g ∧ deep x ∈ g).card)
    (size : original.card ≤ 15)
    (interiorEdge : ∀ f ∈ original, ∀ x y, x ≠ y → deep x ∈ f → deep y ∈ f →
      (original.filter fun g => deep x ∈ g ∧ deep y ∈ g).card = 2)
    (degree : ∀ x, (original.filter fun f => deep x ∈ f).card ≤ 8) :
    ∃ (j : Fin 11) (x : Fin 3), ∀ t : Fin 4,
      let i := j + Fin.castLE (by decide) t
      {shell i, shell (i + 1), deep x} ∈ original := by
  classical
  have next_ne : ∀ i : Fin 11, i ≠ i + 1 := by decide +kernel
  have unique_third : ∀ i j : Fin 11, j ≠ i → j ≠ i + 1 →
      (j = i + 1 ∨ i = j + 1) → (j = (i + 1) + 1 ∨ i + 1 = j + 1) → False := by
    decide +kernel
  have side (i : Fin 11) : ∃ x : Fin 3,
      {shell i, shell (i + 1), deep x} ∈ original := by
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show
      0 < (original.filter fun g => shell i ∈ g ∧ shell (i + 1) ∈ g).card by
      rw [boundary]; decide)
    obtain ⟨actual, first, second⟩ := Finset.mem_filter.mp hf
    obtain ⟨three, supported⟩ := triangles f actual
    have distinct := shell.injective.ne (next_ne i)
    obtain ⟨v, vf, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {shell i, shell (i + 1)})
      (t := f) (by rw [Finset.card_pair distinct, three]; decide)
    rcases Finset.mem_union.mp (supported vf) with outer | inner
    · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp outer
      have different : j ≠ i ∧ j ≠ i + 1 := by
        simpa [← eq, shell.injective.eq_iff] using outside
      exact (unique_third i j different.1 different.2
        (noChord f actual i j different.1.symm first (eq.symm ▸ vf))
        (noChord f actual (i + 1) j different.2.symm second (eq.symm ▸ vf))).elim
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp inner
      have subset : ({shell i, shell (i + 1), deep x} : Finset V) ⊆ f := by
        simp [Finset.insert_subset_iff, first, second, vf]
      have cardinality : ({shell i, shell (i + 1), deep x} : Finset V).card = 3 := by
        simp [distinct, separate]
      exact ⟨x, (Finset.eq_of_subset_of_card_le subset (three.trans cardinality.symm).le).symm ▸ actual⟩
  choose label inside using side
  have shape := two_deep_counts original shell deep label separate inside size interiorEdge degree
  refine four_consecutive_faces original shell deep label separate inside triangles ?_ ?_ shape
  · intro f actual i j ne fi fj
    have boundary_face (k : Fin 11) (first : shell k ∈ f) (second : shell (k + 1) ∈ f) :
        f = {shell k, shell (k + 1), deep (label k)} := by
      let faces := original.filter fun g => shell k ∈ g ∧ shell (k + 1) ∈ g
      have one : faces.card ≤ 1 := (boundary k).le
      exact Finset.card_le_one.mp one f (Finset.mem_filter.mpr ⟨actual, first, second⟩)
        {shell k, shell (k + 1), deep (label k)} (Finset.mem_filter.mpr ⟨inside k, by simp⟩)
    rcases noChord f actual i j ne fi fj with rfl | h
    · exact ⟨i, boundary_face i fi fj⟩
    · exact ⟨j, boundary_face j fj (h ▸ fi)⟩
  · intro i x atSide
    rcases atSide with previous | current
    · have back : ∀ j : Fin 11, j - 1 + 1 = j := by decide +kernel
      exact internal _ (inside (i - 1)) i x (by simp [back i]) (by simp [previous])
    · exact internal _ (inside i) i x (by simp) (by simp [current])

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
