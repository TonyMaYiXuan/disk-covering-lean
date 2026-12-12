module

public import DiskCovering.N27.Lower.Classification.FiniteFaceTransport
meta import DiskCovering.N27.Lower.Classification.FiniteFaceTransport
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! Fixed finite obstructions, realized by actual continuous face witnesses.
The arithmetic checks describe only the small templates; their geometric
soundness is supplied by the preceding continuous deletion theorems. -/
namespace DiskCovering.N27.Lower.Classification.SmallTemplates
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Circle.QuadrilateralRegion
open scoped Classical
noncomputable section

private def tetra : Fin 4 → Fin 3 → Fin 4 :=
  ![![0,1,2],![0,1,3],![0,2,3],![1,2,3]]
private theorem tetra_vertex_distinct : ∀f, Function.Injective (tetra f) := by native_decide
private theorem tetra_face_distinct : Function.Injective
    (fun f => ({tetra f 0,tetra f 1,tetra f 2} : Finset (Fin 4))) := by native_decide
private theorem tetra_closed : ∀a b : Fin 4, a≠b →
    (Finset.univ.filter (fun f : Fin 4 =>
      a∈({tetra f 0,tetra f 1,tetra f 2} : Finset (Fin 4)) ∧
      b∈({tetra f 0,tetra f 1,tetra f 2} : Finset (Fin 4)))).card≠1 := by native_decide

/-- No actual four-clique. Every triple would be an actual face, but the
four faces have no free edge, contradicting positive oriented area. -/
theorem no_four_clique {R : ℝ} (C : ActualCompetitor R)
    (v : Fin 4 → Fin C.siteCount) (hinj : Function.Injective v)
    (hadj : ∀a b, a≠b → VoronoiAdjacent C.centers (v a) (v b)) : False := by
  let I := DiskCovering.N27.Lower.Classification.FaceRealization.ofTriples C v hinj tetra tetra_vertex_distinct
    tetra_face_distinct (fun f a b hab => hadj _ _
      (fun h => hab (tetra_vertex_distinct f h)))
  exact I.reject_closed_faces Finset.univ ⟨0,Finset.mem_univ _⟩ tetra_closed

/-- Outer cycle 0,1,2,3; two internal vertices 4,5. Six faces describe the
union of the stars of two adjacent internal degree-four vertices. -/
def doubleFan : Fin 6 → Fin 3 → Fin 6 :=
  ![![4,5,0],![4,5,2],![4,0,1],![4,1,2],![5,0,3],![5,3,2]]
private theorem fan_vertex_distinct : ∀f, Function.Injective (doubleFan f) := by native_decide
private theorem fan_face_distinct : Function.Injective
    (fun f => ({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6))) := by native_decide
private theorem fan_cut : ∀a b : Fin 6, a≠b →
    (Finset.univ.filter (fun f : Fin 6 =>
      a∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)) ∧
      b∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)))).card=1 →
      s(a,b)∈edges (0:Fin 6) 1 2 3 := by native_decide
private theorem fan_vertices :
    ((Finset.univ.biUnion (fun f : Fin 6 =>
      ({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)))) \ {0,1,2,3}).card=2 := by native_decide
private theorem fan_boundary :
    (∃f, (0:Fin 6)∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)) ∧
      1∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6))) ∧
    (∃f, (1:Fin 6)∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)) ∧
      2∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6))) ∧
    (∃f, (2:Fin 6)∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)) ∧
      3∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6))) ∧
    (∃f, (3:Fin 6)∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6)) ∧
      0∈({doubleFan f 0,doubleFan f 1,doubleFan f 2} : Finset (Fin 6))) := by native_decide

/-- A concrete geometric rejection, with no claim that the six faces
were independently drawable or that the four-cycle was convex. -/
theorem no_double_fan {R : ℝ} (C : ActualCompetitor R)
    (v : Fin 6 → Fin C.siteCount) (hinj : Function.Injective v)
    (hadj : ∀f a b, a≠b →
      VoronoiAdjacent C.centers (v (doubleFan f a)) (v (doubleFan f b))) : False := by
  let I := DiskCovering.N27.Lower.Classification.FaceRealization.ofTriples C v hinj doubleFan fan_vertex_distinct
    fan_face_distinct hadj
  apply I.reject_four_cycle_cut Finset.univ 0 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    fan_boundary.1 fan_boundary.2.1 fan_boundary.2.2.1 fan_boundary.2.2.2 fan_cut
  exact fan_vertices.ge

end


end DiskCovering.N27.Lower.Classification.SmallTemplates
