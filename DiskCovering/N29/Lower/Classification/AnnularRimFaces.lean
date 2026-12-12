module

public import DiskCovering.N29.Lower.Classification.AnnularSingleFace
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.N29.Lower.Classification.AnnularPriceRun

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open B17Unit22.OrdinaryFoot Geometry.Basic.VectorAngle Geometry.Wheel.WheelTriangleGeometry
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem cycle_rotate {b : ℕ} (i : Fin b) : cycleNext i=finRotate b i := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

theorem next_ne {b : ℕ} (hb : 2≤b) (i : Fin b) : i≠cycleNext i := by
  rw [cycle_rotate];exact (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne hb i).symm

/-- The actual third labels of the entire original ring, all nonowners, with no repetition of faces. -/
theorem rim_faces (D : PhysicalDiagram d mark r) (hb : 3≤(positiveOwners d).card)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    ∃ w : Fin (positiveOwners d).card→Fin n,(∀ i,w i∉positiveOwners d) ∧
      (∀ i,({w i,D.owner i,D.owner (cycleNext i)}:Finset (Fin n))∈D.labels.1) ∧
      Function.Injective (fun i => ({w i,D.owner i,D.owner (cycleNext i)}:Finset (Fin n))) := by
  let O := positiveOwners d
  have own (i) : D.owner i∈O := by
    change D.owner i∈positiveOwners d
    rw [←D.listed.2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have work (i : Fin O.card) : ∃ w,w∉O ∧ ({w,D.owner i,D.owner (cycleNext i)}:Finset (Fin n))∈D.labels.1 := by
    let e : Finset (Fin n) := {D.owner i,D.owner (cycleNext i)}
    have rim : e∈rimEdges D.labels.2 := by
      have pair : (D.owner i,D.owner (cycleNext i))∈D.labels.2 := by
        rw [←D.listed.2.2]
        exact Finset.mem_image_of_mem (fun j => (D.owner j,D.owner (cycleNext j))) (Finset.mem_univ i)
      exact Finset.mem_image.mpr ⟨_,pair,rfl⟩
    obtain ⟨f,hf,sub⟩ := Finset.mem_biUnion.mp ((D.incidences.recurs.filled_labels (by omega)).rim_subset rim)
    obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp sub
    obtain ⟨x,xf,xo⟩ := Finset.not_subset.mp (noOOO f hf)
    have eO : e⊆O := by simpa [e,Finset.insert_subset_iff] using And.intro (own i) (own (cycleNext i))
    have xe : x∉e := fun h => xo (eO h)
    have eq : insert x e=f := Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨xf,inc⟩)
      (by rw [Finset.card_insert_of_notMem xe,sz,(D.incidences.faces _ hf).1])
    exact ⟨x,xo,eq.symm ▸ hf⟩
  choose w out isFace using work
  refine ⟨w,out,isFace,?_⟩
  intro i j eq
  have clip (i : Fin O.card) : ({w i,D.owner i,D.owner (cycleNext i)}:Finset (Fin n))∩O=
      {D.owner i,D.owner (cycleNext i)} := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|h,hO⟩
      · exact (out i hO).elim
      · exact h
    · intro h
      exact ⟨Or.inr h,h.elim (fun e => e.symm ▸ own i) (fun e => e.symm ▸ own _)⟩
  have union := congrArg (fun f : Finset (Fin n) => f∩O) eq
  change _∩O=_∩O at union
  rw [clip,clip] at union
  have index : ({i,cycleNext i}:Finset (Fin O.card))={j,cycleNext j} :=
    Finset.image_injective D.listed.1 (by simpa using union)
  have im : i=j ∨ i=cycleNext j := by simpa using
    (index ▸ (Finset.mem_insert_self i {cycleNext i}) : i∈({j,cycleNext j}:Finset (Fin O.card)))
  have jm : j=i ∨ j=cycleNext i := by simpa using
    (index.symm ▸ (Finset.mem_insert_self j {cycleNext j}) : j∈({i,cycleNext i}:Finset (Fin O.card)))
  rcases im with same|h
  · exact same
  rcases jm with same|g
  · exact same.symm
  · have loop : cycleNext (cycleNext j)=j := by rw [←h,←g]
    simp only [cycle_rotate] at loop
    exact (Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne hb j loop).elim

end
end DiskCovering.N29.Lower.Classification.AnnularPrice
