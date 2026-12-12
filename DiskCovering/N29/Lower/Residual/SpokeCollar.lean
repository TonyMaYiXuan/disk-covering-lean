module

public import DiskCovering.N29.Lower.Residual.SpokePhysical
meta import DiskCovering.N29.Lower.Residual.SpokePhysical

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification Geometry.FiniteComplex.FiniteAnnularWord

def states (m : Mark) : List (Fin 9 × Fin 17) :=
  (List.finRange 9).flatMap (fun j =>
    (List.range (assigned m j+1)).map (fun k =>
      (j,⟨(shellStart (assigned m) j+k)%17,Nat.mod_lt _ (by decide)⟩)))

def innerAt (m : Mark) (t : Fin 26) := ((states m)[t.val]?.getD (0,0)).1
def outerAt (m : Mark) (t : Fin 26) := ((states m)[t.val]?.getD (0,0)).2

theorem sorted : ∀ m,∀ t u : Fin 26,t ≤ u → innerAt m t ≤ innerAt m u := by native_decide
theorem onto : ∀ m,∀ j : Fin 9,∃ t,innerAt m t=j := by native_decide
theorem initial : ∀ m,outerAt m 0=0 := by native_decide
theorem moves : ∀ m t,
    (outerAt m (finRotate 26 t)=finRotate 17 (outerAt m t) ∧ innerAt m (finRotate 26 t)=innerAt m t) ∨
    (outerAt m (finRotate 26 t)=outerAt m t ∧ innerAt m (finRotate 26 t)=finRotate 9 (innerAt m t)) := by
  native_decide

def word (m : Mark) : Collar where
  outer_pos := by decide
  inner_ge_two := by decide
  length := 26
  length_eq := rfl
  outer := outerAt m
  inner := innerAt m
  inner_monotone := fun _ _ h => sorted m _ _ h
  inner_surjective := onto m
  outer_first := initial m
  step := moves m

def neigh (m : Mark) (j : Fin 9) : Finset Site :=
  Finset.univ.filter (fun x => x≠shell j ∧ ∃ t : Fin 39,shell j∈slots m t ∧ x∈slots m t)

private def collarBool : Bool :=
  (List.finRange 45).all fun m =>
    let fs := Vector.ofFn fun k : Fin 39 => slots m k
    let st := (states m).toArray
    let nb := Vector.ofFn fun j : Fin 9 =>
      let sj := shell j
      Finset.univ.filter fun x =>
        x ≠ sj ∧ (List.finRange 39).any fun t => decide (sj ∈ fs.get t ∧ x ∈ fs.get t)
    (List.finRange 9).all (fun j => decide (6 ≤ (nb.get j).card)) &&
    (List.finRange 9).all (fun j => (List.finRange 29).all fun x =>
      if x ∈ nb.get j then
        decide (x ∈ coreNeighbors j ∨
          ∃ t : Fin 26, (st.getD t.val (0, 0)).1 = j ∧ x = ownerSlot (st.getD t.val (0, 0)).2)
      else true) &&
    (List.finRange 26).all (fun t =>
      let c0 := st.getD t.val (0, 0)
      let c1 := st.getD (finRotate 26 t).val (0, 0)
      let f : Finset Site := {shell c0.1, shell c1.1, ownerSlot c0.2, ownerSlot c1.2}
      (List.finRange 39).any fun k => decide (fs.get k = f)) &&
    ((List.finRange 39).any fun k => decide (fs.get k = centralTriangle)) &&
    ((List.finRange 3).all fun p => (List.finRange 39).any fun k => decide (fs.get k = portTriangle p)) &&
    ((List.finRange 9).all fun j => (List.finRange 39).any fun k => decide (fs.get k = fanTriangle j))

private theorem collarBool_ok : collarBool = true := by native_decide

private theorem collar_row_ok (m : Mark) :
    let fs := Vector.ofFn fun k : Fin 39 => slots m k
    let st := (states m).toArray
    let nb := Vector.ofFn fun j : Fin 9 =>
      let sj := shell j
      Finset.univ.filter fun x =>
        x ≠ sj ∧ (List.finRange 39).any fun t => decide (sj ∈ fs.get t ∧ x ∈ fs.get t)
    ((List.finRange 9).all (fun j => decide (6 ≤ (nb.get j).card))) = true ∧
    ((List.finRange 9).all (fun j => (List.finRange 29).all fun x =>
      if x ∈ nb.get j then
        decide (x ∈ coreNeighbors j ∨
          ∃ t : Fin 26, (st.getD t.val (0, 0)).1 = j ∧ x = ownerSlot (st.getD t.val (0, 0)).2)
      else true)) = true ∧
    ((List.finRange 26).all (fun t =>
      let c0 := st.getD t.val (0, 0)
      let c1 := st.getD (finRotate 26 t).val (0, 0)
      let f : Finset Site := {shell c0.1, shell c1.1, ownerSlot c0.2, ownerSlot c1.2}
      (List.finRange 39).any fun k => decide (fs.get k = f))) = true ∧
    ((List.finRange 39).any fun k => decide (fs.get k = centralTriangle)) = true ∧
    ((List.finRange 3).all fun p => (List.finRange 39).any fun k => decide (fs.get k = portTriangle p)) = true ∧
    ((List.finRange 9).all fun j => (List.finRange 39).any fun k => decide (fs.get k = fanTriangle j)) = true := by
  have h := List.all_eq_true.mp collarBool_ok m (List.mem_finRange m)
  dsimp only at h
  obtain ⟨h1, hfans⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, hports⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨h3, hcent⟩ := Bool.and_eq_true_iff.mp h2
  obtain ⟨h4, hstep⟩ := Bool.and_eq_true_iff.mp h3
  obtain ⟨hsix, hexc⟩ := Bool.and_eq_true_iff.mp h4
  exact ⟨hsix, hexc, hstep, hcent, hports, hfans⟩

private theorem nb_eq (m : Mark) (j : Fin 9) :
    (Vector.ofFn fun j : Fin 9 =>
      let sj := shell j
      Finset.univ.filter fun x =>
        x ≠ sj ∧ (List.finRange 39).any fun t =>
          decide (sj ∈ (Vector.ofFn fun k : Fin 39 => slots m k).get t ∧
                  x ∈ (Vector.ofFn fun k : Fin 39 => slots m k).get t)).get j = neigh m j := by
  have hget : (Vector.ofFn fun j : Fin 9 =>
      let sj := shell j
      Finset.univ.filter fun x =>
        x ≠ sj ∧ (List.finRange 39).any fun t =>
          decide (sj ∈ (Vector.ofFn fun k : Fin 39 => slots m k).get t ∧
                  x ∈ (Vector.ofFn fun k : Fin 39 => slots m k).get t)).get j =
      Finset.univ.filter (fun x =>
        x ≠ shell j ∧ (List.finRange 39).any fun t =>
          decide (shell j ∈ slots m t ∧ x ∈ slots m t)) := by
    change (Vector.ofFn _)[j.val] = _
    rw [Vector.getElem_ofFn]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_finRange,
      decide_eq_true_eq]
    constructor <;> rintro ⟨hne, t, ht⟩ <;> refine ⟨hne, t, ?_⟩
    · change shell j ∈ (Vector.ofFn (slots m))[t.val] ∧ x ∈ (Vector.ofFn (slots m))[t.val] at ht
      simpa [Vector.getElem_ofFn] using ht
    · change shell j ∈ (Vector.ofFn (slots m))[t.val] ∧ x ∈ (Vector.ofFn (slots m))[t.val]
      simpa [Vector.getElem_ofFn] using ht
  rw [hget, neigh]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, List.mem_finRange,
    decide_eq_true_eq]

private theorem mem_allFaces_of_fs {m : Mark} {f : Finset Site}
    (h : (List.finRange 39).any (fun k => decide ((Vector.ofFn fun s : Fin 39 => slots m s).get k = f)) = true) :
    f ∈ allFaces m := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  have hk' : (Vector.ofFn fun s : Fin 39 => slots m s)[k.val] = f := of_decide_eq_true hk
  rw [Vector.getElem_ofFn] at hk'
  rw [← hk']
  exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

private theorem six : ∀ m j,6≤(neigh m j).card := fun m j => by
  have h := List.all_eq_true.mp (collar_row_ok m).1 j (List.mem_finRange j)
  rw [← nb_eq m j]
  exact of_decide_eq_true h

private theorem exhaustive : ∀ m j x,x∈neigh m j →
    x∈coreNeighbors j ∨ ∃ t : Fin 26,innerAt m t=j ∧ x=ownerSlot (outerAt m t) := by
  intro m j x hx
  have h := List.all_eq_true.mp (List.all_eq_true.mp (collar_row_ok m).2.1 j (List.mem_finRange j))
    x (List.mem_finRange x)
  rw [← nb_eq m j] at hx
  simp only [hx, ↓reduceIte, decide_eq_true_eq] at h
  rcases h with hin | ⟨t, ht1, ht2⟩
  · exact Or.inl hin
  · refine Or.inr ⟨t, ?_, ?_⟩
    · simpa [innerAt, Array.getD_eq_getD_getElem?, List.getElem?_toArray] using ht1
    · simpa [outerAt, Array.getD_eq_getD_getElem?, List.getElem?_toArray] using ht2

private theorem step_mem : ∀ m t,stepSites (word m) t∈allFaces m := fun m t => by
  have h := List.all_eq_true.mp (collar_row_ok m).2.2.1 t (List.mem_finRange t)
  have h1 : ((states m).toArray.getD t.val (0, 0)).1 = innerAt m t := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]; rfl
  have h2 : ((states m).toArray.getD t.val (0, 0)).2 = outerAt m t := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]; rfl
  have h3 : ((states m).toArray.getD (finRotate 26 t).val (0, 0)).1 = innerAt m (finRotate 26 t) := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]; rfl
  have h4 : ((states m).toArray.getD (finRotate 26 t).val (0, 0)).2 = outerAt m (finRotate 26 t) := by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]; rfl
  dsimp only at h
  rw [h1, h2, h3, h4] at h
  refine mem_allFaces_of_fs ?_
  dsimp only [stepSites, word]
  exact h

private theorem center_mem : ∀ m,centralTriangle∈allFaces m := fun m =>
  mem_allFaces_of_fs (collar_row_ok m).2.2.2.1

private theorem ports_mem : ∀ m k,portTriangle k∈allFaces m := fun m k =>
  mem_allFaces_of_fs (List.all_eq_true.mp (collar_row_ok m).2.2.2.2.1 k (List.mem_finRange k))

private theorem fans_mem : ∀ m j,fanTriangle j∈allFaces m := fun m j =>
  mem_allFaces_of_fs (List.all_eq_true.mp (collar_row_ok m).2.2.2.2.2 j (List.mem_finRange j))

noncomputable section
open scoped Classical

private theorem neighbor_iff {n : ℕ} (K : DiagramLabels n) (l : Site ≃ Fin n) {m : Mark}
    (eq : pull l K=allFaces m) (j : Fin 9) (x : Site) :
    x∈neigh m j ↔ l x≠l (shell j) ∧ ({l (shell j),l x}:Finset (Fin n))∈diskEdges K.1 := by
  constructor
  · intro hx
    obtain ⟨ne,k,hj,hx⟩ := (Finset.mem_filter.mp hx).2
    have F := (pull_mem l K (slots m k)).mp (eq.symm ▸ Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    refine ⟨l.injective.ne ne,Finset.mem_biUnion.mpr ⟨_,F,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩⟩
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image.mpr ⟨_,hj,rfl⟩,Finset.mem_image.mpr ⟨_,hx,rfl⟩⟩
    · simp [l.injective.ne ne.symm]
  · rintro ⟨ne,hx⟩
    obtain ⟨f,hf,hs⟩ := Finset.mem_biUnion.mp hx
    have fi : f.image l.symm∈pull l K := Finset.mem_image.mpr ⟨f,hf,rfl⟩
    rw [eq] at fi
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp fi
    have sub := (Finset.mem_powersetCard.mp hs).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he => ne (congrArg l he),k,?_,?_⟩
    · rw [hk]
      exact Finset.mem_image.mpr ⟨l (shell j),sub (by simp),l.symm_apply_apply _⟩
    · rw [hk]
      exact Finset.mem_image.mpr ⟨l x,sub (by simp),l.symm_apply_apply _⟩

theorem collar_of_faces {n : ℕ} (K : DiagramLabels n) (m : Mark) (l : Site ≃ Fin n)
    (faces : pull l K=allFaces m) (rim : K.2=mappedRim l) : Nonempty (PhysicalCollar K l.toEmbedding) := by
  have transfer (f : Finset Site) (hf : f∈allFaces m) : f.image l∈K.1 :=
    (pull_mem l K f).mp (faces.symm ▸ hf)
  refine ⟨⟨word m,fun t => transfer _ (step_mem m t),?_,transfer _ (center_mem m),
    fun k => transfer _ (ports_mem m k),fun j => transfer _ (fans_mem m j),?_,?_⟩⟩
  · intro t; rw [rim]; exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  · intro j
    have sub : (neigh m j).image l ⊆ Finset.univ.filter (fun y : Fin n => y≠l (shell j) ∧
        ({l (shell j),y}:Finset (Fin n))∈diskEdges K.1) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(neighbor_iff K l faces j x).mp hx⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ l.injective] at bound
    exact (six m j).trans bound
  · intro j y hn hed
    let x := l.symm y
    have eqY : l x=y := l.apply_symm_apply y
    have coerced : (l.toEmbedding : Site → Fin n) = l := rfl
    have hx : x∈neigh m j := (neighbor_iff K l faces j x).mpr (by
      rw [eqY]
      simpa only [coerced] using And.intro hn hed)
    rcases exhaustive m j x hx with inside | ⟨t,ht,he⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨x,inside,eqY⟩)
    · exact Or.inr ⟨t,ht,eqY.symm.trans (congrArg l he)⟩

/-- A sparse, directly consumable branch into the complete dihedral
routing, including the eight nonzero-index noncandidate receivers. -/
theorem physical_collar {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (m : Mark) (l : Site ≃ Fin n)
    (rim : D.labels.2=mappedRim l)
    (owners : Finset.univ.image (fun t : I => l (ownerSlot t))=positiveOwners d)
    (noOOO : ∀ f ∈ D.labels.1,¬ f⊆positiveOwners d)
    (known : ∀ f ∈ core m,f.image l∈D.labels.1) : Nonempty (PhysicalCollar D.labels l.toEmbedding) :=
  collar_of_faces D.labels m l (faces_of_sparse D m l rim owners noOOO known) rim

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
