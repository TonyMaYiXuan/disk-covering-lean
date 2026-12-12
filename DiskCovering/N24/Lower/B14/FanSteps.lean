module

public import DiskCovering.N24.Lower.B14.OwnerFan
public import DiskCovering.Geometry.CentralPatch.ShortPocketModTwo

@[expose] public section

namespace DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Radial.BoundaryPathSpan
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

private theorem span_cases (hb : D.B=14) {i j : Fin D.B} (sep : i≠j) (short : cyclicSpan i j≤2) :
    D.boundary.next i=j ∨ D.boundary.next (D.boundary.next i)=j ∨
    D.boundary.next j=i ∨ D.boundary.next (D.boundary.next j)=i := by
  have vi : i.val<14 := hb ▸ i.isLt
  have vj : j.val<14 := hb ▸ j.isLt
  have ij : i.val≠j.val := fun e=>sep (Fin.ext e)
  change min ((i.val-j.val)+(j.val-i.val)) (D.B-((i.val-j.val)+(j.val-i.val)))≤2 at short
  have val (k : Fin D.B) : (D.boundary.next k).val=(k.val+1)%14 := by
    change (k.val + 1) % D.B = (k.val + 1) % 14
    exact congrArg (fun n => (k.val + 1) % n) hb
  have next (k l : Fin D.B) (h : (k.val+1)%14=l.val) : D.boundary.next k=l := Fin.ext ((val k).trans h)
  by_cases h : (i.val+1)%14=j.val
  · exact Or.inl (next _ _ h)
  by_cases h' : ((i.val+1)%14+1)%14=j.val
  · exact Or.inr (Or.inl (next _ _ (by rw [val]; exact h')))
  by_cases k : (j.val+1)%14=i.val
  · exact Or.inr (Or.inr (Or.inl (next _ _ k)))
  exact Or.inr (Or.inr (Or.inr (next _ _ (by rw [val]; omega))))

def Ear (i : Fin D.B) : Prop :=
  ∃ f : VoronoiFace D.center,
    f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (D.boundary.next (D.boundary.next i))}

private theorem ear_on_chord (hb : D.B=14) (i : Fin D.B)
    (chord : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next (D.boundary.next i)))
      (D.boundary.owner i)) :
    ∃ f : VoronoiFace D.center,
      f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
        D.boundary.owner (D.boundary.next (D.boundary.next i))} ∧
      (D.boundary.owner (D.boundary.next (D.boundary.next i)),D.boundary.owner i)∈
        directedEdges (positiveTriangle f) := by
  obtain ⟨f,_,_,hf,_,_⟩ := DiskCovering.Geometry.CentralPatch.ShortPocketModTwo.original_ear_fill D.boundary D.normalizedCover D.rho_half
    D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) i chord
  have dir := boundary_face_directed D.boundary D.normalizedCover D.rho_half i f
    (by rw [hf]; simp) (by rw [hf]; simp)
  have last : D.boundary.owner (D.boundary.next (D.boundary.next i))∈(positiveTriangle f).vertices := by
    rw [positiveTriangle_vertices,hf]; simp
  have ne := D.boundary.neighbor_labels_ne (by change 2≤D.B; omega) (D.boundary.next i)
  exact ⟨f,hf,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f)
    dir last chord.1 ne.symm).2⟩

/-- Reverse advances cannot occur on a physical shell fan. For a span-two
edge its reverse orientation belongs to the three-owner ear and the forward
orientation to the shell face. -/
theorem directed_step (hR : R≤comparisonRadius) (hb : D.B=14) {i j : Fin D.B}
    (v : Fin D.m) (vint : v∉unitBoundaryCells D.center) (f : VoronoiFace D.center) (vf : v∈f.val)
    (arrow : (D.boundary.owner i,D.boundary.owner j)∈directedEdges (positiveTriangle f)) :
    D.boundary.next i=j ∨ (D.boundary.next (D.boundary.next i)=j ∧ Ear D i) := by
  obtain ⟨_,_,haf,hbf,ab,_⟩ := directed_edge_owners D.normalizedCover f arrow
  have adj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j) :=
    ⟨ab,D.witness f,D.witness_nearest f haf,D.witness_nearest f hbf⟩
  rcases span_cases D hb (fun eq=>ab (congrArg D.boundary.owner eq)) (edge_span D hR hb adj)
    with step|step|rev|rev
  · exact Or.inl step
  · right
    obtain ⟨ear,he,_⟩ := ear_on_chord D hb i (by rw [step]; exact (siteGraph D.center).adj_symm adj)
    exact ⟨step,ear,he⟩
  · have reverse := boundary_face_directed D.boundary D.normalizedCover D.rho_half j f hbf (rev.symm ▸ haf)
    rw [rev] at reverse
    exact False.elim (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f arrow reverse)
  · obtain ⟨ear,he,back⟩ := ear_on_chord D hb j (by rw [rev]; exact adj)
    rw [rev] at back he
    have eq := directed_edge_unique D.normalizedCover f ear _ arrow back
    rw [eq,he] at vf
    rcases Finset.mem_insert.mp vf with e|s
    · exact False.elim (vint (by rw [e]; exact D.boundary.owner_boundary j))
    rcases Finset.mem_insert.mp s with e|e
    · exact False.elim (vint (by rw [e]; exact D.boundary.owner_boundary (D.boundary.next j)))
    · have e' := Finset.mem_singleton.mp e
      exact False.elim (vint (by rw [e']; exact D.boundary.owner_boundary i))

/-- The first shell-fan face and the last shell-fan face are the actual
outside faces of its two incident rim edges, including across the seam. -/
theorem end_supports (C : CentralGeometry D) (s : Fin C.rim.size) :
    let P := star D C s
    3≤P.length ∧
    P.vertex ⟨1,by have := P.length_ge_two; omega⟩ = C.rim.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s) ∧
    P.vertex ⟨P.length-2,by have := P.length_ge_two; omega⟩ = C.rim.support s := by
  let P := star D C s
  let u := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s
  let w := finRotate C.rim.size s
  have plen := P.length_ge_two
  let z : Fin (P.length-1) := ⟨0,by omega⟩
  let e : Fin (P.length-1) := ⟨P.length-2,by omega⟩
  have nxt : finRotate C.rim.size u=s := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous C.rim s
  have f₀ := P.face_direction z
  change (C.rim.vertex s,P.vertex ⟨0,_⟩)∈_ at f₀
  rw [P.first_eq] at f₀
  have ref₀ := C.rim.outside_edge u
  rw [nxt] at ref₀
  have eq₀ := directed_edge_unique D.normalizedCover _ _ _ f₀ ref₀
  let k₁ : Fin P.length := ⟨1,by omega⟩
  have m₁ : P.vertex k₁∈(P.face z).val := by rw [P.face_vertices]; simp [k₁,z]
  rw [eq₀,C.rim.outside_vertices,nxt] at m₁
  have df : P.vertex k₁≠C.rim.vertex u := by
    intro h
    have same := P.vertex.injective (h.trans P.first_eq.symm)
    have val := congrArg Fin.val same
    change (1 : ℕ) = 0 at val
    omega
  have first : P.vertex k₁=C.rim.support u := by simpa [df,P.vertex_ne k₁] using m₁
  have long : 3≤P.length := by
    by_contra! short
    have e : k₁=⟨P.length-1,by omega⟩ := Fin.ext (by change (1 : ℕ) = P.length - 1; omega)
    have own := C.rim.support_outer u
    rw [←first,e,P.last_eq] at own
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim _ own
  let k₂ : Fin P.length := ⟨P.length-2,by omega⟩
  have t : (⟨e.val+1,by have := e.isLt; omega⟩:Fin P.length) = ⟨P.length-1,by omega⟩ :=
    Fin.ext (by change (P.length-2)+1=P.length-1; omega)
  have mlast : C.rim.vertex w∈(positiveTriangle (P.face e)).vertices := by
    rw [positiveTriangle_vertices,P.face_vertices,t,P.last_eq]; simp [w]
  have d₁ : C.rim.vertex w≠C.rim.vertex s :=
    (C.rim.consecutive_ne D.normalizedCover s).symm
  have d₂ : C.rim.vertex w≠P.vertex k₂ := by
    intro h
    have same := P.vertex.injective (P.last_eq.trans h)
    have val := congrArg Fin.val same
    change P.length - 1 = P.length - 2 at val
    omega
  have tail := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _)
    (P.face_direction e) mlast d₁ d₂).2
  have eq₁ := directed_edge_unique D.normalizedCover _ _ _ tail (C.rim.outside_edge s)
  have m₂ : P.vertex k₂∈(P.face e).val := by rw [P.face_vertices]; simp [e,k₂]
  rw [eq₁,C.rim.outside_vertices] at m₂
  have last : P.vertex k₂ = C.rim.support s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at m₂
    exact (m₂.resolve_left (P.vertex_ne k₂)).resolve_left d₂.symm
  exact ⟨long,first,last⟩

/-- One directed step of the fan read directly from two consecutive internal
positions of its embedded star. -/
theorem star_step (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (s : Fin C.rim.size) (l : Fin ((star D C s).length-1)) {i j : Fin D.B}
    (a : (star D C s).vertex ⟨l.val,by have := l.isLt; omega⟩=D.boundary.owner i)
    (b : (star D C s).vertex ⟨l.val+1,by have := l.isLt; omega⟩=D.boundary.owner j) :
    D.boundary.next i=j ∨ (D.boundary.next (D.boundary.next i)=j ∧ Ear D i) := by
  let P := star D C s
  have F := P.face_vertices l
  rw [a,b] at F
  have pin := P.face_direction l
  rw [a] at pin
  have mem : D.boundary.owner j∈(positiveTriangle (P.face l)).vertices := by rw [positiveTriangle_vertices,F]; simp
  have ns : D.boundary.owner j≠C.rim.vertex s := by
    rw [←b]; exact P.vertex_ne _
  have nj : D.boundary.owner j≠D.boundary.owner i := by
    rw [←b,←a]
    exact P.vertex.injective.ne (fun h=>by have e:=congrArg Fin.val h; change l.val+1=l.val at e; omega)
  exact directed_step D hR hb _ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim s) (P.face l)
    (by rw [F]; simp)
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _) pin mem ns nj).1

end
end DiskCovering.N24.Lower.B14.OwnerFan
