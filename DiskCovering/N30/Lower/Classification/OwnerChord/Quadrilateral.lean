module

public import DiskCovering.N30.Lower.Classification.OwnerChord.Triple

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChord
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem chord_face {i : Fin D.B} {k : ℕ} (hk : k≤D.B)
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i k))) (diag : Internal D edge) :
    ∃ f∈cap D edge,D.boundary.owner i∈f.val ∧ D.boundary.owner (path D i k)∈f.val := by
  let e:=edgeOfAdjacent edge
  have arc : arcChain D i k e=0:=by
    rw [arc_value D i hk]
    exact Finset.sum_eq_zero fun t _=>ite_eq_right (diag t).symm
  have coeff:=coefficients D edge e
  change edgeCoefficient (weights D edge) e=arcChain D i k e+atom e e at coeff
  rw [arc] at coeff
  have ne : (∑ f∈Finset.univ.filter (fun f : D.Face=>touch f e),weights D edge f)≠0:=by
    rw [←edgeCoefficient_eq_filter,coeff];simp [atom]
  obtain ⟨f,hf,non⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
  have both:=(Finset.mem_filter.mp hf).2
  exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,non⟩,both (by simp [e,edgeOfAdjacent]),both (by simp [e,edgeOfAdjacent])⟩

def four (i : Fin D.B) (j : Fin 4) := D.boundary.owner (path D i j.val)

/-- An original span-three chord cuts precisely a quadrilateral of four consecutive
owners. Exactly one of the two short diagonals triangulates it. -/
theorem quadrilateral (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B}
    (edge : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 3))) :
    let v:=four D i
    ∃ f g : D.Face,f≠g ∧ cap D edge={f,g} ∧
      ((f.val={v 0,v 1,v 2} ∧ g.val={v 0,v 2,v 3}) ∨
       (f.val={v 0,v 1,v 3} ∧ g.val={v 1,v 2,v 3})) := by
  let v:=four D i
  have inj : Function.Injective v:=by
    intro a b e
    exact Fin.ext (path_injOn D i (by omega : 4≤D.B) (Finset.mem_range.mpr a.isLt)
      (Finset.mem_range.mpr b.isLt) (D.boundary.owner_injective e))
  have diag:=internal_eighteen D hb (by decide) (by decide) edge
  have side (u : ℕ) (hu : u<3) : ∃ f∈cap D edge,D.boundary.owner (path D i u)∈f.val ∧
      D.boundary.owner (path D i (u+1))∈f.val:=by
    have loc : path D i u∈steps D i 3:=Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr hu,rfl⟩
    have onRim:=arc_mem D edge diag (by omega) _ loc
    obtain ⟨f,hf,df⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp onRim).1
    obtain ⟨_,_,a,b,_⟩:=directed_edge_owners D.normalizedCover f df
    exact ⟨f,hf,a,by rwa [path_step]⟩
  have allFour (f : D.Face) (h0 : v 0∈f.val) (h1 : v 1∈f.val) (h2 : v 2∈f.val) (h3 : v 3∈f.val) : False:=by
    have sub : Finset.univ.image v⊆f.val:=by
      intro z hz;obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hz
      fin_cases t <;> assumption
    have bound:=Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,f.card] at bound
    omega
  obtain ⟨f,hf,f0,f1⟩:=side 0 (by decide)
  obtain ⟨g,hg,g2,g3⟩:=side 2 (by decide)
  obtain ⟨h,hh,h1,h2⟩:=side 1 (by decide)
  obtain ⟨q,hq,q0,q3⟩:=chord_face D (by omega) edge diag
  have fg : f≠g:=fun eq=>allFour f f0 f1 (eq.symm ▸ g2) (eq.symm ▸ g3)
  have upper:=triple_cap D hb hn hU edge
  have eq : ({f,g}:Finset _) = cap D edge:=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hf,Finset.singleton_subset_iff.mpr hg⟩)
      (by rwa [Finset.card_pair fg])
  rw [←eq,Finset.mem_insert,Finset.mem_singleton] at hh hq
  have triple (u : D.Face) (a b c : Fin 4) (ab : a≠b) (ac : a≠c) (bc : b≠c)
      (a' : v a∈u.val) (b' : v b∈u.val) (c' : v c∈u.val) : u.val={v a,v b,v c}:=
    face_vertices_of_three D.normalizedCover u (inj.ne ab) (inj.ne ac) (inj.ne bc) a' b' c'
  refine ⟨f,g,fg,eq.symm,?_⟩
  rcases hh with rfl|rfl <;> rcases hq with rfl|rfl
  · exact (allFour _ f0 f1 h2 q3).elim
  · exact Or.inl ⟨triple _ 0 1 2 (by decide) (by decide) (by decide) f0 f1 h2,
      triple _ 0 2 3 (by decide) (by decide) (by decide) q0 g2 g3⟩
  · exact Or.inr ⟨triple _ 0 1 3 (by decide) (by decide) (by decide) f0 f1 q3,
      triple _ 1 2 3 (by decide) (by decide) (by decide) h1 g2 g3⟩
  · exact (allFour _ q0 h1 h2 g3).elim

end
end DiskCovering.N30.Lower.Classification.OwnerChord
