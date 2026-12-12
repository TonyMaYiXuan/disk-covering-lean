module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- A leaf parent has just the two end owners of the tight cap as neighbors.
Any further outside neighbor extends the same cap to three steps, retaining a
true triangle through the leaf and the intermediate owner. -/
theorem parent_ports {p x : Fin D.m} (L : PhysicalLeaf D p x) (h16 : D.B=16)
    (hN : D.m≤30) (hU : D.rho<upperRadius) :
    ∃ i : Fin D.B,(∀ j,VoronoiAdjacent D.center p (D.boundary.owner j) ↔ j=i ∨ j=path D i 2) ∧
      ∀ (f : D.Face),p∈f.val → ∀ a b : Fin D.B,D.boundary.owner a∈f.val → D.boundary.owner b∈f.val → a=b := by
  obtain ⟨_,_,i,P,hm,_,nbr⟩ := sixteen_leaf D L h16 hN hU
  let O := fun j : ℕ=>D.boundary.owner (path D i j)
  have xp : VoronoiAdjacent D.center x p := L.spoke.symm
  have xa (t : ℕ) (ht : t<3) : VoronoiAdjacent D.center x (O t) := mem_neighbors.mp (by
    rw [nbr]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨path D i t,Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,rfl⟩,rfl⟩))
  have pa : VoronoiAdjacent D.center p (O 0) := hm ▸ P.left.symm
  have pb : VoronoiAdjacent D.center p (O 2) := hm ▸ P.right
  have ex (s : Fin D.B) (Q : Bridge D s (path D s 3)) (qm : Q.middle=p) (t : ℕ)
      (t0 : 0<t) (t3 : t<3) (site : path D s t=path D i 1) : False := by
    obtain ⟨f,hx,hz⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp L.leaf_mem).2
      (mem_neighbors.mpr (xa 1 (by decide)))
    have cap := closed_arc_star D Q (by omega) t0 t3 f (site ▸ hz)
    have inside : x∈insideSites D Q := Finset.mem_filter.mpr ⟨L.leaf_mem,by rw [qm]; exact xp.1,f,cap,hx⟩
    have eq := (tight_occupied D Q (Or.inr rfl) h16 hN hU ⟨x,inside⟩).1
    omega
  have interval (j : Fin D.B) (e : VoronoiAdjacent D.center p (D.boundary.owner j)) :
      delta D i j=15 ∨ delta D i j=0 ∨ delta D i j=1 ∨ delta D i j=2 ∨ delta D i j=3 := by
    have first := common_three D h16 hN hU L.parent_mem pa e
    have last := common_three D h16 hN hU L.parent_mem pb e
    have iv := i.isLt
    have jv := j.isLt
    change delta D (path D i 2) j≤3 ∨ 13≤delta D (path D i 2) j at last
    change delta D i j≤3 ∨ 13≤delta D i j at first
    simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,h16] at iv jv first last ⊢
    omega
  have allowed (j : Fin D.B) (e : VoronoiAdjacent D.center p (D.boundary.owner j)) : j=i ∨ j=path D i 2 := by
    have d := path_delta D i j
    rcases interval j e with h|h|h|h|h
    · rw [h] at d
      have ends (a b : ℕ) (h₁ : a+15=b+16) : path D j a=path D i b := by
        rw [←d]
        apply Fin.ext
        simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,h16]
        omega
      let Q : Bridge D j (path D j 3) := ⟨p,L.parent_mem,e.symm,by rw [ends 3 2 (by decide)]; exact pb⟩
      exact (ex j Q rfl 2 (by decide) (by decide) (ends 2 1 (by decide))).elim
    · exact Or.inl (h ▸ d).symm
    · rw [h] at d
      have e' : VoronoiAdjacent D.center p (O 1) := by
        change VoronoiAdjacent D.center p (D.boundary.owner (path D i 1))
        rwa [d]
      have ab : VoronoiAdjacent D.center (O 0) (O 1) := by
        change VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 1))
        rw [path_step D i 0]
        exact ⟨D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) i,D.boundary.switch i,
          (D.boundary.switch_cells i).1,(D.boundary.switch_cells i).2⟩
      exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
        xp (xa 0 (by decide)) (xa 1 (by decide)) pa e' ab).elim
    · exact Or.inr (h ▸ d).symm
    · rw [h] at d
      let Q : Bridge D i (path D i 3) := ⟨p,L.parent_mem,pa.symm,d ▸ e⟩
      exact (ex i Q rfl 1 (by decide) (by decide) rfl).elim
  refine ⟨i,fun j=>⟨allowed j,?_⟩,?_⟩
  · rintro (rfl|rfl)
    · exact pa
    · exact pb
  · intro f hpf a b af bf
    by_contra ab
    have po (j : Fin D.B) : p≠D.boundary.owner j := fun h=>(Finset.mem_sdiff.mp L.parent_mem).2
      (h ▸ D.boundary.owner_boundary _)
    have a' := original_pair D (po a) hpf af
    have b' := original_pair D (po b) hpf bf
    have meets (j : Fin D.B) (h : VoronoiAdjacent D.center p (D.boundary.owner j)) :
        VoronoiAdjacent D.center x (D.boundary.owner j) := by
      rcases allowed j h with rfl|rfl
      · exact xa 0 (by decide)
      · exact xa 2 (by decide)
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points
      xp (meets a a') (meets b b') a' b' (original_pair D (D.boundary.owner_injective.ne ab) af bf)

end
end DiskCovering.N30.Lower.Classification.ShortCaps.LeafEar
