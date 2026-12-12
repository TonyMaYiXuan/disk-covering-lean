module

public import DiskCovering.N29.Lower.B15.K11.Ear
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
public import DiskCovering.N29.Lower.Classification.PhysicalDiagram

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical

/-- A pure shell ear cannot use the same owner on both adjacent outer
faces. Those three original faces would make the ear's three shell sites
and the common owner a four-clique in every normalized realization. -/
theorem no_ear_at_repeated_support {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {Q : Finset (Fin n)} (D : PhysicalDiagram d mark r)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (disjoint : Disjoint Q (positiveOwners d))
    (i : Fin P.size) (same : P.supporter i = P.supporter (finRotate P.size i)) :
    shellEar P i ∉ onBlock D.labels.1 Q := by
  intro ear
  let j := finRotate P.size i
  let k := finRotate P.size j
  let a := P.vertices i
  let b := P.vertices j
  let c := P.vertices k
  let o := P.supporter i
  have abc : ({a,b,c} : Finset (Fin n)) ∈ D.labels.1 := (Finset.mem_filter.mp ear).1
  have abo : ({a,b,o} : Finset (Fin n)) ∈ D.labels.1 := P.outside i
  have bco : ({b,c,o} : Finset (Fin n)) ∈ D.labels.1 := by
    change ({P.vertices j,P.vertices k,P.supporter i} : Finset (Fin n)) ∈ D.labels.1
    rw [same]
    exact P.outside j
  have more : 3 ≤ P.size := by have := P.size_ge; omega
  have ab : a ≠ b := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i).symm
  have bc : b ≠ c := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) j).symm
  have ac : a ≠ c := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne more i).symm
  have away (t : Fin P.size) : P.vertices t ≠ o := by
    have m := P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ t)
    intro eq
    exact Finset.disjoint_left.mp disjoint (Finset.mem_filter.mp m).1
      (eq.symm ▸ P.genuine_owner i)
  obtain ⟨_,_,_,e,_,ha,_,faces,_⟩ := D.incidences.recurs 1 zero_lt_one
  have edge {x y : Fin n} {f : Finset (Fin n)} (real : f ∈ D.labels.1) (ne : x ≠ y)
      (xf : x ∈ f) (yf : y ∈ f) : VoronoiAdjacent e x y := by
    let F : VoronoiFace e := ⟨f, faces.symm ▸ real⟩
    exact ⟨ne, F.witness, F.witness_mem ha.normalized.no_three_collinear x xf,
      F.witness_mem ha.normalized.no_three_collinear y yf⟩
  exact Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent ha.normalized ha.privatePoints
    (edge abc ab (by simp) (by simp)) (edge abc ac (by simp) (by simp))
    (edge abo (away i) (by simp) (by simp)) (edge abc bc (by simp) (by simp))
    (edge abo (away j) (by simp) (by simp)) (edge bco (away k) (by simp) (by simp))

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
