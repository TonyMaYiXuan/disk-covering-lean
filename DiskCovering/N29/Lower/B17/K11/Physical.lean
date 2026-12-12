module

public import DiskCovering.N29.Lower.B17.K11.Supply
meta import DiskCovering.N29.Lower.B17.K11.Supply

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

/-- All labels, the face set, the outer thirds, the interior incidence counts
and the harmonic masses are observed on the same original twelve-site disk. -/
structure Original {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) where
  x : Fin n
  deep : Q \ shell Q (positiveOwners d) D.labels.1={x}
  v : Fin 11→Fin n
  o : Fin 11→Fin n
  a : Lifts 11
  labels : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o
  angles : NineGeometry d v a
  area : FaceArea d r Q.card v
  thirds : InnerThirds D.labels.1 Q v
  incidence : RingIncidence D.labels.1 Q v
  oriented : ∀ i,0≤orient (d (v (finRotate 11 i))) (d (v i)) (d (o i))
  mass : Supply d (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) (neighbors D.labels.1 x) x
  marked : Finset (Fin 11)
  marks : marked=Finset.univ.filter (fun i => v i∈neighbors D.labels.1 x)
  image : marked.image v=neighbors D.labels.1 x
  doubleFace : ∀ i∈marked,finRotate 11 i∈marked → ({x,v i,v (finRotate 11 i)}:Finset (Fin n))∈D.labels.1

theorem original {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=17)
    (hQ : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (hs : (shell Q (positiveOwners d) D.labels.1).card=11) : Nonempty (Original D Q) := by
  let S := shell Q (positiveOwners d) D.labels.1
  have hsub : S⊆Q := Finset.filter_subset _ _
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  have one : (Q \ S).card=1 := by change S.card=11 at hs; omega
  obtain ⟨x,deep⟩ := Finset.card_eq_one.mp one
  obtain ⟨ns,mass⟩ := supplied D A L W coarse hu full deep
  obtain ⟨v,o,a,P,H,area,thirds,inc,sign⟩ := original_with_oriented_incidence D A hu (by omega) hs
  let B := Finset.univ.filter (fun i => v i∈neighbors D.labels.1 x)
  have image : B.image v=neighbors D.labels.1 x := by
    ext j
    constructor
    · intro hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj; exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (P.2.1.symm ▸ ns hj)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
  refine ⟨⟨x,deep,v,o,a,P,H,area,thirds,inc,sign,mass,B,rfl,image,?_⟩⟩
  intro i bi bj
  have ne := (show ∀ k : Fin 11,k≠finRotate 11 k by native_decide) i
  exact original_three D (Finset.mem_filter.mp bi).2 (adjacent_of_face (P.2.2.2 i) (P.1.ne ne) (by simp) (by simp))
    (neighbor_symm (Finset.mem_filter.mp bj).2)

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
