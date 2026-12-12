module

public import DiskCovering.N30.Lower.Classification.StrictCases
public import DiskCovering.Geometry.Circle.EmptyQuadrilateral
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnyEdgeScreen

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.Quadrilateral
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (blend)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Circle.EmptyQuadrilateral DiskCovering.Geometry.Circle.EmptyEdgeScreen DiskCovering.Geometry.Circle.EmptyTriangle DiskCovering.Geometry.Basic.AffineTriangle
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem edge_witness {i j : Fin M.diagram.m} (e : VoronoiAdjacent M.diagram.center i j) :
    Nonempty (StrictPairWitness M.diagram.center i j M.diagram.rho) := by
  obtain ⟨w,iw,jw,wf⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen.exists_strict_pair_witness M.diagram.normalizedCover e
  exact ⟨⟨⟨w,le_antisymm (iw.2 j) (jw.2 i),iw.2,cell_distance_le M.diagram.covering iw⟩,iw.1,wf⟩⟩

/-- A simple quadrilateral with the displayed interior diagonal has room for
at most one of the actual sites strictly inside it in a least strict cover. -/
theorem unique_inside {a b c d x y : Fin M.diagram.m}
    (abc : 0<orient (M.diagram.center a) (M.diagram.center b) (M.diagram.center c))
    (acd : 0<orient (M.diagram.center a) (M.diagram.center c) (M.diagram.center d))
    (ab : VoronoiAdjacent M.diagram.center a b) (bc : VoronoiAdjacent M.diagram.center b c)
    (cd : VoronoiAdjacent M.diagram.center c d) (da : VoronoiAdjacent M.diagram.center d a)
    (hx : M.diagram.center x∈strictRegion (M.diagram.center a) (M.diagram.center b) (M.diagram.center c) (M.diagram.center d))
    (hy : M.diagram.center y∈strictRegion (M.diagram.center a) (M.diagram.center b) (M.diagram.center c) (M.diagram.center d)) : x=y := by
  by_contra xy
  obtain ⟨wab⟩:=edge_witness M ab
  obtain ⟨wbc⟩:=edge_witness M bc
  obtain ⟨wcd⟩:=edge_witness M cd
  obtain ⟨wda⟩:=edge_witness M da
  let C:=M.diagram.center
  let r:=M.diagram.rho
  let mid:=blend (1/2) (C a) (C c)
  let S:Finset (Fin M.diagram.m):=Finset.univ.erase x
  let v : S→Point:=fun i=>if i.val=y then mid else C i.val
  have old (p : Point) (k : Fin M.diagram.m) (kx : k≠x) (ky : k≠y) (pay : sqDist p (C k)≤r^2) :
      ∃i:S,sqDist p (v i)≤r^2:=by
    let i:S:=⟨k,Finset.mem_erase.mpr ⟨kx,Finset.mem_univ _⟩⟩
    exact ⟨i,by simpa [v,i,ky] using pay⟩
  have new (p : Point) (pay : sqDist p mid≤r^2) : ∃i:S,sqDist p (v i)≤r^2:=by
    let i : S := ⟨y, Finset.mem_erase.mpr ⟨fun yx => xy yx.symm, Finset.mem_univ _⟩⟩
    exact ⟨i,by simpa [v,i] using pay⟩
  have nx:=strict_ne_vertices abc acd hx
  have ny:=strict_ne_vertices abc acd hy
  have rim (p : Point) (pay : sqDist p (C a)≤r^2 ∨ sqDist p (C b)≤r^2 ∨
      sqDist p (C c)≤r^2 ∨ sqDist p (C d)≤r^2) : ∃i:S,sqDist p (v i)≤r^2:=by
    rcases pay with ha|hb|hc|hd
    · exact old p a (fun h=>nx.1 (congrArg C h.symm)) (fun h=>ny.1 (congrArg C h.symm)) ha
    · exact old p b (fun h=>nx.2.1 (congrArg C h.symm)) (fun h=>ny.2.1 (congrArg C h.symm)) hb
    · exact old p c (fun h=>nx.2.2.1 (congrArg C h.symm)) (fun h=>ny.2.2.1 (congrArg C h.symm)) hc
    · exact old p d (fun h=>nx.2.2.2 (congrArg C h.symm)) (fun h=>ny.2.2.2 (congrArg C h.symm)) hd
  have served (p : Point) (pu : inUnitDisk p) : ∃i:S,sqDist p (v i)≤r^2:=by
    by_cases hp : p∈region (C a) (C b) (C c) (C d)
    · rcases fill (pair_length_le wab.toPairWitness) (pair_length_le wbc.toPairWitness)
        (pair_length_le wcd.toPairWitness) (pair_length_le wda.toPairWitness) hp with h|h|h|h|h
      · exact rim p (Or.inl h)
      · exact rim p (Or.inr (Or.inl h))
      · exact rim p (Or.inr (Or.inr (Or.inl h)))
      · exact rim p (Or.inr (Or.inr (Or.inr h)))
      · exact new p h
    obtain ⟨k,_,small⟩:=Finset.exists_min_image (Finset.univ:Finset (Fin M.diagram.m)) (fun j=>sqDist p (C j))
      ⟨x,Finset.mem_univ _⟩
    have minp (j : Fin M.diagram.m) : sqDist p (C k)≤sqDist p (C j):=small j (Finset.mem_univ _)
    by_cases kx : k=x
    · subst k;exact rim p (screen abc acd hx wab wbc wcd wda minp hp)
    by_cases ky : k=y
    · subst k;exact rim p (screen abc acd hy wab wbc wcd wda minp hp)
    obtain ⟨j,hj⟩:=M.diagram.covering.2 p pu
    exact old p k kx ky ((minp j).trans hj)
  have cov : covers S.card (fun i=>v (S.equivFin.symm i)) r:=by
    refine ⟨M.diagram.radius_nonneg,?_⟩
    intro p hp;obtain ⟨i,h⟩:=served p hp
    exact ⟨S.equivFin i,by simpa only [Equiv.symm_apply_apply] using h⟩
  have minimal:=M.least S.card r ⟨_,cov⟩ M.diagram.rho_lt
  have count:=Finset.card_erase_add_one (Finset.mem_univ x)
  change S.card+1=(Finset.univ:Finset (Fin M.diagram.m)).card at count
  rw [Finset.card_univ,Fintype.card_fin] at count
  have size:=M.same_count
  omega

end
end DiskCovering.N30.Lower.Classification.Quadrilateral
