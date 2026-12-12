module

public import DiskCovering.N29.Lower.Classification.AnnularRimFaces
public import DiskCovering.N29.Lower.B18.K9.Cycle

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OwnerAnnulus
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

abbrev Index (d : Fin n→Point) := Fin (positiveOwners d).card
def side (D : PhysicalDiagram d mark r) (w : Index d→Fin n) (i : Index d) : Finset (Fin n) :=
  {w i,D.owner i,D.owner (cycleNext i)}
def shellSide (v o : Fin k→Fin n) (i : Fin k) : Finset (Fin n) := {v i,v (finRotate k i),o i}

structure Full (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v o : Fin k→Fin n) where
  labels : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o
  third : Index d→Fin n
  onShell : ∀ i,third i∈Finset.univ.image v
  rimFaces : ∀ i,side D third i∈D.labels.1
  shellFaces : ∀ i,shellSide v o i∈D.labels.1
  distinctRim : Function.Injective (side D third)
  distinctShell : Function.Injective (shellSide v o)
  apart : Disjoint (Finset.univ.image (side D third)) (Finset.univ.image (shellSide v o))
  fill : D.labels.1=(onBlock D.labels.1 Q ∪ Finset.univ.image (shellSide v o)) ∪ Finset.univ.image (side D third)

private theorem ringPairs {b : ℕ} (hb : 3≤b) : Function.Injective (fun i : Fin b => ({i,finRotate b i}:Finset (Fin b))) := by
  intro i j eq
  apply Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective hb
  apply Sym2.ext
  intro v
  have mem : v∈s(i,finRotate b i).toFinset ↔ v∈s(j,finRotate b j).toFinset := by
    simpa only [Sym2.toFinset_mk_eq] using Finset.ext_iff.mp eq v
  simpa only [Sym2.mem_toFinset] using mem

/-- For a filled autonomous block containing all nonowners the complete
annular face table follows from the actual two rings and the absence of
an owner-only face, for all shell counts at least three. -/
theorem original (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=k)
    {v o : Fin k→Fin n} (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (hb : 3≤(positiveOwners d).card)
    (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    Nonempty (Full D Q v o) := by
  obtain ⟨w,out,paid,wi⟩ := DiskCovering.N29.Lower.Classification.AnnularPrice.rim_faces D hb none
  let A := onBlock D.labels.1 Q
  let B := Finset.univ.image (shellSide v o)
  let C := Finset.univ.image (side D w)
  have iffQ (i : Fin n) : i∈Q ↔ i∉positiveOwners d := by simp [full]
  have owner (i) : D.owner i∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have so (i) : o i∉Q := fun h => (iffQ _).mp h (L.2.2.1 i)
  have vo (i) : v i∈Q := (Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
  have outer (i) : D.owner i∉Q := fun hm => (iffQ _).mp hm (owner i)
  have inner (i) : w i∈Q := (iffQ _).mpr (out i)
  have qshell (j) : (shellSide v o j).filter (·∈Q)={v j,v (finRotate k j)} := by
    simp [shellSide,Finset.filter_insert,Finset.filter_singleton,vo,so]
  have qrim (i) : (side D w i).filter (·∈Q)={w i} := by
    simp [side,Finset.filter_insert,Finset.filter_singleton,inner,outer]
  have vne (j) : v j≠v (finRotate k j) := L.1.ne ((Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := P.size_ge;omega) j).symm)
  have si : Function.Injective (shellSide v o) := by
    intro i j e
    apply ringPairs (by have := P.size_ge;omega)
    apply Finset.image_injective L.1
    have pair := congrArg (fun t : Finset (Fin n) => t.filter (·∈Q)) e
    simpa only [qshell,Finset.image_insert,Finset.image_singleton] using pair
  have ds : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro f hB hC
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hB
    obtain ⟨i,_,eq'⟩ := Finset.mem_image.mp hC
    have id := congrArg (fun t : Finset (Fin n) => (t.filter (·∈Q)).card) (eq.trans eq'.symm)
    change ((shellSide v o j).filter (·∈Q)).card=((side D w i).filter (·∈Q)).card at id
    rw [qshell,qrim,Finset.card_pair (vne j),Finset.card_singleton] at id
    omega
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro f hA hB
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    exact so j ((Finset.mem_filter.mp hA).2 (by simp [shellSide]))
  have ac : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    rintro f hA hC
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
    exact outer j ((Finset.mem_filter.mp hA).2 (by simp [side]))
  have source : (A∪B)∪C=D.labels.1 := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) ?_) ?_
      · intro f hf;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf;exact L.2.2.2 j
      · intro f hf;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf;exact paid i
    · have ac' : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr ⟨ac,ds⟩
      have bc : B.card=k := by simp [B,Finset.card_image_of_injective _ si]
      have cc : C.card=(positiveOwners d).card := by
        change (Finset.univ.image (fun i => ({w i,D.owner i,D.owner (cycleNext i)}:Finset (Fin n)))).card=_
        rw [Finset.card_image_of_injective _ wi,Finset.card_univ,Fintype.card_fin]
      have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
      rw [←full,Finset.card_univ,Fintype.card_fin] at partition
      have sz := P.face_count
      change A.card+P.size+2=2*Q.card at sz
      have total := D.incidences.face_count
      rw [Finset.card_union_of_disjoint ac',Finset.card_union_of_disjoint ab,bc,cc];omega
  refine ⟨⟨L,w,?_,paid,L.2.2.2,wi,si,ds.symm,source.symm⟩⟩
  intro i
  rw [L.2.1]
  apply Finset.mem_filter.mpr
  refine ⟨inner i,D.owner i,owner i,mem_neighbors.mp ?_⟩
  exact adjacent_of_face (paid i) (fun eq => out i (eq.symm ▸ owner i)) (by simp) (by simp)

end
end DiskCovering.N29.Lower.Classification.OwnerAnnulus
