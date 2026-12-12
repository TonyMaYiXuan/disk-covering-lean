module

public import DiskCovering.N14.Lower.Geometry.StrictHullConvex
public import DiskCovering.Geometry.Radial.SmallCarrierRadial
public import DiskCovering.N14.Lower.Geometry.ActualPairSupport

@[expose] public section

/-! A local empty-triangle consequence of an actual inner core containing
the origin.  A segment exits one triangle and contradicts strict pair/face
intersection.  No global planar embedding or winding assertion is needed. -/
namespace DiskCovering.N14.Lower.Geometry.OriginCoreBarrier
open DiskCovering.Geometry.Basic (InTriangle PreparedCover blend)
open DiskCovering.Geometry.Rod (orient)
open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N14.Lower.Geometry.StrictAffineSupport DiskCovering.Geometry.Radial.SmallCarrierRadial
noncomputable section

private theorem reverse_adjacent {m : ℕ} {c : Fin m → Point} {i j : Fin m}
    (h : VoronoiAdjacent c i j) : VoronoiAdjacent c j i := by
  obtain ⟨p,hi,hj⟩ := h.2
  exact ⟨h.1.symm,p,hj,hi⟩

theorem no_inner_face_outer_pair_intersection {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face)
    (hf : ∀ v∈f.val, v∉C.boundaryOwners)
    {i j : Fin C.m} (hi : i∈C.boundaryOwners) (hj : j∈C.boundaryOwners)
    (hadj : VoronoiAdjacent C.center i j) {p : Point}
    (hp : Hull C.center f.val p) :
    ¬OnSegment (C.center i) (C.center j) p := by
  intro hseg
  obtain ⟨s,hs,rfl⟩ := hseg
  have hedge : Hull C.center {i,j} (blend s (C.center i) (C.center j)) :=
    hull_blend (hull_vertex C.center {i,j} i (by simp))
      (hull_vertex C.center {i,j} j (by simp)) hs.1 hs.2
  obtain ⟨H,_⟩ := DiskCovering.N14.Lower.Geometry.ActualPairSupport.strict_pair_support C hadj
  have hint := (hull_intersection (face_support C f) H).mp ⟨hp,hedge⟩
  have hempty : f.val∩({i,j} : Finset (Fin C.m))=∅ := by
    ext v
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,
      Finset.notMem_empty,iff_false,not_and]
    intro hv hpair
    rcases hpair with hvi | hvj
    · exact hf v hv (hvi.symm ▸ hi)
    · exact hf v hv (hvj.symm ▸ hj)
  rw [hempty] at hint
  exact hull_empty hint

/-- Every inner label belongs to the same actual face `f`, whose convex
hull contains zero. An actual outer three-cycle avoiding zero therefore
has no other center in its strict interior. -/
theorem empty_outer_triangle {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face)
    (hf : ∀ v∈f.val, v∉C.boundaryOwners)
    (hfull : ∀ v, v∉C.boundaryOwners → v∈f.val)
    (hzero : Hull C.center f.val (0,0))
    {i j k : Fin C.m} (hi : i∈C.boundaryOwners)
    (hj : j∈C.boundaryOwners) (hk : k∈C.boundaryOwners)
    (hij : VoronoiAdjacent C.center i j)
    (hik : VoronoiAdjacent C.center i k)
    (hjk : VoronoiAdjacent C.center j k)
    (havoid : ¬InTriangle (C.center i) (C.center j) (C.center k) (0,0)) :
    ∀ l, l≠i → l≠j → l≠k → ∀ u v : ℝ,
      0<u → 0<v → u+v<1 →
      C.center l≠DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3 u v (C.center i) (C.center j) (C.center k) := by
  intro l hli hlj hlk u v hu hv huv heq
  have hlinner := DiskCovering.N14.Lower.Geometry.TriangleVoronoiBarrier.no_outer_inside_actual_triangle C
    hij hjk (reverse_adjacent hik) u v hu hv huv heq
  have hlface : Hull C.center f.val (C.center l) :=
    hull_vertex C.center f.val l (hfull l hlinner)
  have hlT : InTriangle (C.center i) (C.center j) (C.center k) (C.center l) := by
    rw [heq]
    refine ⟨![1-u-v,u,v],?_,?_,?_,?_⟩
    · intro a
      fin_cases a <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ,DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3]; ring
    · simp [Fin.sum_univ_succ,DiskCovering.N14.Lower.Geometry.AffineSupportAlgebra.mix3]; ring
  have harea : orient (C.center i) (C.center j) (C.center k)≠0 :=
    C.general_position.no_three i j k hij.1 hjk.1 hik.1
  obtain ⟨p,hseg,hboundary⟩ := triangle_segment_exit harea hlT havoid
  have hp : Hull C.center f.val p := by
    obtain ⟨s,hs,rfl⟩ := hseg
    exact hull_blend hlface hzero hs.1 hs.2
  rcases hboundary with hpij | hpjk | hpki
  · exact no_inner_face_outer_pair_intersection C f hf hi hj hij hp hpij
  · exact no_inner_face_outer_pair_intersection C f hf hj hk hjk hp hpjk
  · exact no_inner_face_outer_pair_intersection C f hf hk hi (reverse_adjacent hik) hp hpki

end
end DiskCovering.N14.Lower.Geometry.OriginCoreBarrier
