module

public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (FaceSet ShellPatch cyclicEdges diskEdges onBlock ownerShell)

/-- The three original shell labels at the proposed ear, in shell order. -/
def shellEar {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n} (P : ShellPatch O Q F)
    (i : Fin P.size) : Finset (Fin n) :=
  {P.vertices i, P.vertices (finRotate P.size i), P.vertices (finRotate P.size (finRotate P.size i))}

/-- A pure cap on at most three original shell edges contains an ear. The
inside triangle at the middle edge already contains both of its endpoints,
so its third vertex must be one of the two immediately adjacent shell sites. -/
theorem inside_ear_of_short_cap {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (triangles : ∀ f ∈ F, f.card = 3) (i : Fin P.size)
    (support : P.inside i ⊆ insert (P.vertices ((finRotate P.size).symm i)) (shellEar P i)) :
    P.inside i = shellEar P ((finRotate P.size).symm i) ∨ P.inside i = shellEar P i := by
  let prev := (finRotate P.size).symm i
  let next := finRotate P.size i
  let a := P.vertices prev
  let b := P.vertices i
  let c := P.vertices next
  let d := P.vertices (finRotate P.size next)
  let f := P.inside i
  have rev : finRotate P.size prev = i := Equiv.apply_symm_apply _ _
  have bc : b ≠ c := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := P.size_ge; omega) i).symm
  have sz : f.card = 3 := triangles f (Finset.mem_filter.mp (P.inside_mem i)).1
  have hcard : ({b,c} : Finset (Fin n)).card < f.card := by rw [Finset.card_pair bc, sz]; decide
  obtain ⟨v, hv, nov⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have edge := P.inside_edge i
  have mem : v ∈ ({a,b,c,d} : Finset (Fin n)) := support hv
  have ends : v = a ∨ v = d := by
    have hne : v ≠ b ∧ v ≠ c := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using nov
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    tauto
  have face : f = {v,b,c} := by
    have sub : ({v,b,c} : Finset (Fin n)) ⊆ f := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hv, edge.1, edge.2⟩
    exact (Finset.eq_of_subset_of_card_le sub (by
      rw [sz, Finset.card_insert_of_notMem nov, Finset.card_pair bc])).symm
  rcases ends with rfl | rfl
  · left
    change f = shellEar P prev
    rw [face, shellEar, rev]
  · right
    change f = shellEar P i
    rw [face, shellEar]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

/-- A geometric short cap supplies the original middle inside face. Once
actual shell ears have been excluded, every internal shell chord is absent. -/
theorem no_inner_chord_of_no_ears {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (triangles : ∀ f ∈ F, f.card = 3)
    (shortCap : ∀ e ∈ onBlock (diskEdges F) Q, e ⊆ ownerShell Q O (diskEdges F) →
      e ∉ cyclicEdges P.vertices → ∃ i : Fin P.size,
        P.inside i ⊆ insert (P.vertices ((finRotate P.size).symm i)) (shellEar P i))
    (noEar : ∀ i, shellEar P i ∉ onBlock F Q) :
    ∀ e ∈ onBlock (diskEdges F) Q, e ⊆ ownerShell Q O (diskEdges F) → e ∈ cyclicEdges P.vertices := by
  classical
  intro e he shell
  by_contra chord
  obtain ⟨i, cap⟩ := shortCap e he shell chord
  rcases inside_ear_of_short_cap P triangles i cap with left | right
  · exact noEar _ (left ▸ P.inside_mem i)
  · exact noEar _ (right ▸ P.inside_mem i)

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
