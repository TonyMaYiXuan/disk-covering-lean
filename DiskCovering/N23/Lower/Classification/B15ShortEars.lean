module

public import DiskCovering.N23.Lower.Classification.B15CapBudget
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N23.Lower.Classification.B15CapBudget

@[expose] public section

/-! The short ears are actual faces on three consecutive original owners.
Their number is at most three, and three ears form one chain. Only the
cyclic identities on three or four labels are checked finitely; real face
uniqueness and the geometric cluster budgets supply every exclusion. -/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi

namespace B15ShortEars

def advance {b : ℕ} (i : Fin b) (k : ℕ) : Fin b := (finRotate b)^[k] i

def window {b : ℕ} (i : Fin b) : Finset (Fin b) :=
  {i,finRotate b i,finRotate b (finRotate b i)}

def Chain {b : ℕ} (i j k : Fin b) : Prop :=
  ∃ a, ({i,j,k} : Finset (Fin b))={a,advance a 2,advance a 4}

instance {b : ℕ} (i j k : Fin b) : Decidable (Chain i j k) := by
  unfold Chain; infer_instance

private theorem window_injective_check : ∀ b : Fin 16, b.val=15 →
    ∀ i j : Fin b.val, window i=window j→i=j := by native_decide

private theorem overlap_check : ∀ b : Fin 16, b.val=15 →
    ∀ i j : Fin b.val, 2≤(window i∩window j).card →
      ∃ a, a∈window i ∧ finRotate b.val a∈window i ∧
        a∈window j ∧ finRotate b.val a∈window j := by native_decide

private theorem three_window_check : ∀ b : Fin 16, b.val=15 →
    ∀ i j k : Fin b.val, i≠j → i≠k → j≠k →
      (window i∩window j).card≤1 → (window i∩window k).card≤1 →
      (window j∩window k).card≤1 →
      (Disjoint (window i) (window j) ∧ Disjoint (window i) (window k) ∧
        Disjoint (window j) (window k)) ∨
      ((window i∩window j).card=1 ∧ Disjoint (window i∪window j) (window k)) ∨
      ((window i∩window k).card=1 ∧ Disjoint (window i∪window k) (window j)) ∨
      ((window j∩window k).card=1 ∧ Disjoint (window j∪window k) (window i)) ∨
      Chain i j k := by native_decide

private theorem no_four_chains_check : ∀ b : Fin 16, b.val=15 →
    ∀ i j k l : Fin b.val, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      Chain i j k → Chain i j l → Chain i k l → False := by native_decide

end B15ShortEars

open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

def shortEarStarts : Finset (Fin D.B) := Finset.univ.filter fun i=>
  ∃ f : D.Face, f∈D.outerFaces ∧ D.outerIndices f=DiskCovering.N23.Lower.Classification.B15ShortEars.window i

theorem mem_shortEarStarts (i : Fin D.B) : i∈D.shortEarStarts ↔
    ∃ f : D.Face, f∈D.outerFaces ∧ D.outerIndices f=DiskCovering.N23.Lower.Classification.B15ShortEars.window i := by
  simp only [shortEarStarts,Finset.mem_filter,Finset.mem_univ,true_and]

theorem short_ear_inter_le_one (hB : D.B=15) {i j : Fin D.B}
    (hi : i∈D.shortEarStarts) (hj : j∈D.shortEarStarts) (hij : i≠j) :
    (DiskCovering.N23.Lower.Classification.B15ShortEars.window i∩DiskCovering.N23.Lower.Classification.B15ShortEars.window j).card≤1 := by
  obtain ⟨f,hf,hfi⟩ := (D.mem_shortEarStarts i).mp hi
  obtain ⟨g,hg,hgj⟩ := (D.mem_shortEarStarts j).mp hj
  by_contra hn
  obtain ⟨a,haf,haf',hag,hag'⟩ := DiskCovering.N23.Lower.Classification.B15ShortEars.overlap_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB i j (by omega)
  rw [←hfi] at haf haf'
  rw [←hgj] at hag hag'
  have he (s : D.Face) (hs : a∈D.outerIndices s)
      (ht : finRotate D.B a∈D.outerIndices s) : s=D.boundaryFace a := by
    apply D.boundaryFace_unique a s ((D.mem_outerIndices s a).mp hs)
    rw [D.boundary.next_eq_finRotate]
    exact (D.mem_outerIndices s _).mp ht
  have hfg := (he f haf haf').trans (he g hag hag').symm
  have hwin : DiskCovering.N23.Lower.Classification.B15ShortEars.window i=DiskCovering.N23.Lower.Classification.B15ShortEars.window j := by
    rw [←hfi,←hgj,hfg]
  exact hij (DiskCovering.N23.Lower.Classification.B15ShortEars.window_injective_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB i j hwin)

theorem three_short_ears_chain (hB : D.B=15) {i j k : Fin D.B}
    (hi : i∈D.shortEarStarts) (hj : j∈D.shortEarStarts) (hk : k∈D.shortEarStarts)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : DiskCovering.N23.Lower.Classification.B15ShortEars.Chain i j k := by
  obtain ⟨f,hf,hfi⟩ := (D.mem_shortEarStarts i).mp hi
  obtain ⟨g,hg,hgj⟩ := (D.mem_shortEarStarts j).mp hj
  obtain ⟨p,hp,hpk⟩ := (D.mem_shortEarStarts k).mp hk
  have h := DiskCovering.N23.Lower.Classification.B15ShortEars.three_window_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB i j k hij hik hjk
    (D.short_ear_inter_le_one hB hi hj hij)
    (D.short_ear_inter_le_one hB hi hk hik)
    (D.short_ear_inter_le_one hB hj hk hjk)
  rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|h
  · rw [←hfi,←hgj] at h₁
    rw [←hfi,←hpk] at h₂
    rw [←hgj,←hpk] at h₃
    exact (D.b15_three_outer_faces_not_disjoint hB f g p hf hg hp h₁ h₂ h₃).elim
  · rw [←hfi,←hgj] at h₁ h₂
    rw [←hpk] at h₂
    exact (D.b15_outer_pair_triple_not_disjoint hB f g p hf hg hp h₁ h₂).elim
  · rw [←hfi,←hpk] at h₁ h₂
    rw [←hgj] at h₂
    exact (D.b15_outer_pair_triple_not_disjoint hB f p g hf hp hg h₁ h₂).elim
  · rw [←hgj,←hpk] at h₁ h₂
    rw [←hfi] at h₂
    exact (D.b15_outer_pair_triple_not_disjoint hB g p f hg hp hf h₁ h₂).elim
  · exact h

/-- This counts only the true three-consecutive-owner faces. Long-cap
faces are retained in `outerFaces` and are not identified with short ears. -/
theorem b15_short_ear_count_le_three (hB : D.B=15) : D.shortEarStarts.card≤3 := by
  by_contra hn
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 4≤D.shortEarStarts.card by omega)
  let a : Fin 4↪o Fin D.B := S.orderEmbOfFin hcard
  have ha (i : Fin 4) : a i∈D.shortEarStarts := hS (S.orderEmbOfFin_mem hcard i)
  have hne (i j : Fin 4) (hij : i≠j) : a i≠a j := a.injective.ne hij
  exact DiskCovering.N23.Lower.Classification.B15ShortEars.no_four_chains_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB (a 0) (a 1) (a 2) (a 3)
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
    (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
    (D.three_short_ears_chain hB (ha 0) (ha 1) (ha 2)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)))
    (D.three_short_ears_chain hB (ha 0) (ha 1) (ha 3)
      (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide)))
    (D.three_short_ears_chain hB (ha 0) (ha 2) (ha 3)
      (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 2 3 (by decide)))

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
