module

public import DiskCovering.N29.Lower.B18.Ears
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.OriginalFour
open Geometry.Rod (orient orient_cyclic orient_sum)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.RadialNormalization B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
noncomputable section

private theorem opposite {n : ℕ} {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    {a b c x : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ax : a≠x) (bx : b≠x) (cx : c≠x)
    (f : ({a,b,c}:Finset (Fin n))∈voronoiFaces e)
    (g : ({a,b,x}:Finset (Fin n))∈voronoiFaces e) :
    orient (e a) (e b) (e c)*orient (e a) (e b) (e x)<0 := by
  let F : VoronoiFace e := ⟨_,f⟩
  let G : VoronoiFace e := ⟨_,g⟩
  have ne : F≠G := by
    intro eq
    have hc : c∈G.val := eq ▸ (show c∈F.val by simp [F])
    simp [G,ac.symm,bc.symm,cx] at hc
  exact F.distinct_shared_pair_opposite h.distinct h.no_three_collinear h.no_four_cocircular
    h.no_boundary_circumcenter G ne ab ac bc ax bx
    (by simp [F]) (by simp [F]) (by simp [F]) (by simp [G]) (by simp [G]) (by simp [G])

/-- Four distinct labels never support all four triples of the tetrahedron
in the chosen original triangulation, including a weak cocircular limit. -/
theorem no_four {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} (D : PhysicalDiagram d mark r)
    {a b c x : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c) (ax : a≠x) (bx : b≠x) (cx : c≠x)
    (abc : ({a,b,c}:Finset (Fin n))∈D.labels.1)
    (abx : ({a,b,x}:Finset (Fin n))∈D.labels.1) (bcx : ({b,c,x}:Finset (Fin n))∈D.labels.1)
    (cax : ({c,a,x}:Finset (Fin n))∈D.labels.1) : False := by
  obtain ⟨_,_,_,e,_,ha,_,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  rw [←hF] at abc abx bcx cax
  have cyc₁ : ({b,c,a}:Finset (Fin n))={a,b,c} := by ext i; simp [or_comm,or_left_comm]
  have cyc₂ : ({c,a,b}:Finset (Fin n))={a,b,c} := by ext i; simp [or_comm,or_left_comm]
  have side₁ := opposite ha.normalized ab ac bc ax bx cx abc abx
  have side₂ := opposite ha.normalized bc ab.symm ac.symm bx cx ax (cyc₁.symm ▸ abc) bcx
  have side₃ := opposite ha.normalized ac.symm bc.symm ab cx ax bx (cyc₂.symm ▸ abc) cax
  rw [←orient_cyclic (e a) (e b) (e c)] at side₂
  rw [orient_cyclic (e c) (e a) (e b)] at side₃
  have total := congrArg (fun t : ℝ => orient (e a) (e b) (e c)*t) (orient_sum (e a) (e b) (e c) (e x))
  nlinarith only [total,side₁,side₂,side₃,sq_nonneg (orient (e a) (e b) (e c))]

/-- Two distinct link edges of a common star cannot share a single
opposite physical face: that face would contain a triangle of neighbors
and all its three spokes. -/
theorem opposite_distinct {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {z : Fin n} {e₁ e₂ f : Finset (Fin n)}
    (h₁ : e₁.card=2) (h₂ : e₂.card=2) (diff : e₁≠e₂)
    (s₁ : e₁⊆f) (s₂ : e₂⊆f) (fm : f∈D.labels.1)
    (_outside : z∉f) (nb₁ : e₁⊆neighbors D.labels.1 z) (nb₂ : e₂⊆neighbors D.labels.1 z) : False := by
  have nc := (D.incidences.faces _ fm).1
  have union : e₁∪e₂=f := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset s₁ s₂)
    by_contra! small
    have one := Finset.card_le_card (Finset.subset_union_left (s₁:=e₁) (s₂:=e₂))
    have first := Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁:=e₁) (s₂:=e₂)) (by omega)
    have second := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁:=e₁) (s₂:=e₂)) (by omega)
    exact diff (first.trans second.symm)
  have neighbors' : f⊆neighbors D.labels.1 z := union ▸ Finset.union_subset nb₁ nb₂
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp nc
  rw [eq] at neighbors' fm
  have za := neighbors' (by simp : a∈({a,b,c}:Finset (Fin n)))
  have zb := neighbors' (by simp : b∈({a,b,c}:Finset (Fin n)))
  have zc := neighbors' (by simp : c∈({a,b,c}:Finset (Fin n)))
  have ax : a≠z := fun eq => not_self _ _ (eq ▸ za)
  have bx : b≠z := fun eq => not_self _ _ (eq ▸ zb)
  have cx : c≠z := fun eq => not_self _ _ (eq ▸ zc)
  exact no_four D ab ac bc ax bx cx fm
    (B18.Classification.Eighteen.Chord.original_three D (adjacent_of_face fm ab (by simp) (by simp)) (neighbor_symm zb) za)
    (B18.Classification.Eighteen.Chord.original_three D (adjacent_of_face fm bc (by simp) (by simp)) (neighbor_symm zc) zb)
    (B18.Classification.Eighteen.Chord.original_three D (adjacent_of_face fm ac.symm (by simp) (by simp)) (neighbor_symm za) zc)

end
end DiskCovering.N29.Lower.Classification.OriginalFour
