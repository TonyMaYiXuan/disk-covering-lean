module

public import DiskCovering.N29.Lower.B15.K11.Fan
public import DiskCovering.N29.Lower.Classification.ShellPatch

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (FaceSet ShellPatch cyclicEdges diskEdges onBlock ownerShell)

open scoped Classical

/-- In a chordless eleven-sided block with three deep sites, four consecutive
inside faces share an original deep vertex if every deep degree is at most eight. -/
theorem four_consecutive_inside_faces {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (size : P.size = 11) (sites : Q.card = 14)
    (triangles : ∀ f ∈ F, f.card = 3)
    (noChord : ∀ e ∈ onBlock (diskEdges F) Q, e ⊆ ownerShell Q O (diskEdges F) →
      e ∈ cyclicEdges P.vertices)
    (degree : ∀ x ∈ Q \ ownerShell Q O (diskEdges F),
      ((onBlock F Q).filter fun f => x ∈ f).card ≤ 8) :
    ∃ (j : Fin 11) (x : Fin n), x ∈ Q \ ownerShell Q O (diskEdges F) ∧ ∀ t : Fin 4,
      let i := finCongr size.symm (j + Fin.castLE (by decide) t)
      P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x} := by
  classical
  let S := ownerShell Q O (diskEdges F)
  let T := Q \ S
  let shell : Fin 11 ↪ Fin n := (finCongr size.symm).toEmbedding.trans P.vertices
  have shellImage : Finset.univ.image shell = S := by
    change Finset.univ.image shell = ownerShell Q O (diskEdges F)
    rw [← P.vertex_set]
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨finCongr size.symm i, h⟩,
      fun ⟨i, h⟩ => ⟨(finCongr size.symm).symm i, by simpa [shell] using h⟩⟩
  have shellMem (i : Fin 11) : shell i ∈ S := shellImage ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have deepCard : T.card = 3 := by
    have sub : S ⊆ Q := Finset.filter_subset _ _
    change (Q \ S).card = 3
    rw [Finset.card_sdiff_of_subset sub, ← P.size_eq, size, sites]
  let label := (Finset.equivFinOfCardEq deepCard).symm
  let deep : Fin 3 ↪ Fin n := label.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have deepImage : Finset.univ.image deep = T := by
    ext x
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (label i).property
    · intro h
      refine Finset.mem_image.mpr ⟨label.symm ⟨x, h⟩, Finset.mem_univ _, ?_⟩
      change (label (label.symm ⟨x, h⟩)).val = x
      rw [Equiv.apply_symm_apply]
  have deepMem (x : Fin 3) : deep x ∈ T := (label x).property
  have separate (i : Fin 11) (x : Fin 3) : shell i ≠ deep x := by
    intro h
    exact (Finset.mem_sdiff.mp (deepMem x)).2 (h ▸ shellMem i)
  have rotate {m : ℕ} (h : 11 = m) (i : Fin 11) :
      finRotate m (finCongr h i) = finCongr h (i + 1) := by
    subst m
    exact finRotate_apply i
  have atVertex (i : Fin 11) : P.vertices (finCongr size.symm i) = shell i := rfl
  have atSide (i : Fin 11) : P.vertices (finRotate P.size (finCongr size.symm i)) = shell (i + 1) := by
    exact congrArg P.vertices (rotate size.symm i)
  have rim (e : Finset (Fin n)) : e ∈ cyclicEdges P.vertices ↔
      ∃ i : Fin 11, {shell i, shell (i + 1)} = e := by
    constructor
    · intro h
      obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h
      obtain ⟨i, rfl⟩ := (finCongr size.symm).surjective j
      exact ⟨i, by simpa only [atVertex i, atSide i] using eq⟩
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨finCongr size.symm i, Finset.mem_univ _, by simp only [atSide i]; rfl⟩
  have rimSubset {e : Finset (Fin n)} (h : e ∈ cyclicEdges P.vertices) : e ⊆ S := by
    obtain ⟨i, rfl⟩ := (rim e).mp h
    exact Finset.insert_subset_iff.mpr ⟨shellMem i, Finset.singleton_subset_iff.mpr (shellMem (i + 1))⟩
  have edge {f : Finset (Fin n)} (hf : f ∈ onBlock F Q) {a b : Fin n}
      (ne : a ≠ b) (ha : a ∈ f) (hb : b ∈ f) : {a,b} ∈ onBlock (diskEdges F) Q := by
    have sub : ({a,b} : Finset (Fin n)) ⊆ f := by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro ha hb
    obtain ⟨real, contained⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨f, real, Finset.mem_powersetCard.mpr ⟨sub, Finset.card_pair ne⟩⟩, sub.trans contained⟩
  have incidence {a b : Fin n} (he : {a,b} ∈ onBlock (diskEdges F) Q) :
      ((onBlock F Q).filter fun f => a ∈ f ∧ b ∈ f).card =
        if ({a,b} : Finset (Fin n)) ∈ cyclicEdges P.vertices then 1 else 2 := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using P.incidence _ he
  have next_ne : ∀ i : Fin 11, i ≠ i + 1 := by decide +kernel
  have boundary (i : Fin 11) :
      ((onBlock F Q).filter fun f => shell i ∈ f ∧ shell (i + 1) ∈ f).card = 1 := by
    let j := finCongr size.symm i
    obtain ⟨first, second⟩ := P.inside_edge j
    change P.vertices (finRotate P.size (finCongr size.symm i)) ∈ P.inside j at second
    rw [atSide i] at second
    have h := incidence (edge (P.inside_mem j) (shell.injective.ne (next_ne i)) first second)
    rw [ite_eq_left ((rim _).mpr ⟨i, rfl⟩)] at h
    exact h
  have consecutive {f : Finset (Fin n)} (hf : f ∈ onBlock F Q) (i j : Fin 11)
      (ne : i ≠ j) (hi : shell i ∈ f) (hj : shell j ∈ f) : j = i + 1 ∨ i = j + 1 := by
    have e := edge hf (shell.injective.ne ne) hi hj
    have sub : ({shell i, shell j} : Finset (Fin n)) ⊆ S := by simp [Finset.insert_subset_iff, shellMem]
    obtain ⟨k, eq⟩ := (rim _).mp (noChord _ e sub)
    have lift : ({k,k + 1} : Finset (Fin 11)) = {i,j} :=
      Finset.image_injective shell.injective (by simpa only [Finset.image_insert, Finset.image_singleton] using eq)
    have im : i = k ∨ i = k + 1 := by simpa [lift.symm] using (Finset.mem_insert_self i ({j} : Finset (Fin 11)))
    have jm : j = k ∨ j = k + 1 := by simpa [lift.symm] using
      (Finset.mem_insert_of_mem (b := i) (Finset.mem_singleton_self j))
    rcases im with rfl | hi' <;> rcases jm with hj' | hj'
    · exact (ne hj'.symm).elim
    · exact Or.inl hj'
    · exact Or.inr (hj' ▸ hi')
    · exact (ne (hi'.trans hj'.symm)).elim
  have two {f : Finset (Fin n)} (hf : f ∈ onBlock F Q) {a : Fin n} (x : Fin 3)
      (ne : a ≠ deep x) (ha : a ∈ f) (hx : deep x ∈ f) :
      ((onBlock F Q).filter fun g => a ∈ g ∧ deep x ∈ g).card = 2 := by
    have notRim : ({a, deep x} : Finset (Fin n)) ∉ cyclicEdges P.vertices := by
      intro h
      exact (Finset.mem_sdiff.mp (deepMem x)).2 (rimSubset h (by simp))
    simpa only [ite_eq_right notRim] using incidence (edge hf ne ha hx)
  have supported (f : Finset (Fin n)) (hf : f ∈ onBlock F Q) :
      f.card = 3 ∧ f ⊆ Finset.univ.image shell ∪ Finset.univ.image deep := by
    obtain ⟨real, sub⟩ := Finset.mem_filter.mp hf
    refine ⟨triangles f real, ?_⟩
    rw [shellImage, deepImage]
    intro x hx
    by_cases h : x ∈ S
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨sub hx, h⟩)
  have faceCount : (onBlock F Q).card ≤ 15 := by
    have h := P.face_count
    omega
  obtain ⟨j, x, faces⟩ := four_consecutive_faces_of_edge_incidence (onBlock F Q) shell deep separate
    supported (fun f hf => consecutive hf) boundary (fun _ hf i x ha hx => (two hf x (separate i x) ha hx).ge)
    faceCount (fun _ hf x y ne hx hy => two hf y (deep.injective.ne ne) hx hy) (fun x => degree _ (deepMem x))
  refine ⟨j, deep x, deepMem x, fun t => ?_⟩
  let i := j + Fin.castLE (by decide) t
  let k := finCongr size.symm i
  change P.inside k = {shell i, P.vertices (finRotate P.size (finCongr size.symm i)), deep x}
  rw [atSide i]
  obtain ⟨first, second⟩ := P.inside_edge k
  change P.vertices (finRotate P.size (finCongr size.symm i)) ∈ P.inside k at second
  rw [atSide i] at second
  exact Finset.card_le_one.mp (boundary i).le _ (Finset.mem_filter.mpr ⟨P.inside_mem k, first, second⟩)
    _ (Finset.mem_filter.mpr ⟨faces t, by simp⟩)

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
