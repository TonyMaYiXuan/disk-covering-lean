module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreClosure
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds

@[expose] public section

/-! Original sources at a possible unique interior vertex outside the root
block. The degree counts distinct actual neighbors, and every pair of outer
neighbors retains its original cyclic span. -/

namespace DiskCovering.N25.Lower.Classification.B14Satellite
open DiskCovering.Geometry.Basic (cross sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

theorem at_most_one_inner_neighbor {ρ : ℝ} (C : Prepared25 ρ)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock) :
    ((neighbors C.center y)\unitBoundaryCells C.center).card≤1 := by
  classical
  let v : InteriorVertex C.center := ⟨y,(Finset.mem_sdiff.mp hy).1⟩
  have hv : v∉Combinatorics.RootBlock.block (adj C.center) C.originSite :=
    fun h => (Finset.mem_sdiff.mp hy).2 ((mem_originalBlock C.originSite v).mpr h)
  have inner {a : Fin C.m} (ha : a∈neighbors C.center y\unitBoundaryCells C.center) :
      a∈C.centralBlock := by
    by_contra haQ
    have haI := mem_interiorSites.mpr (Finset.mem_sdiff.mp ha).2
    have haO := Finset.mem_sdiff.mpr ⟨haI,haQ⟩
    have eq := Finset.card_le_one.mp hp.le a haO y hy
    exact (mem_neighbors.mp (Finset.mem_sdiff.mp ha).1).1 eq.symm
  apply Finset.card_le_one.mpr
  intro a ha b hb
  let A : InteriorVertex C.center := ⟨a,C.centralCutData.interior (inner ha)⟩
  let B : InteriorVertex C.center := ⟨b,C.centralCutData.interior (inner hb)⟩
  have he := Combinatorics.RootBlock.outside_neighbor_unique (adj C.center) (adj_symm C.center) hv
    ((mem_originalBlock C.originSite A).mp (inner ha)) ((mem_originalBlock C.originSite B).mp (inner hb))
    (mem_neighbors.mp (Finset.mem_sdiff.mp ha).1) (mem_neighbors.mp (Finset.mem_sdiff.mp hb).1)
  exact congrArg Subtype.val he

theorem outer_neighbor_count {ρ : ℝ} (C : Prepared25 ρ)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock) :
    3≤((neighbors C.center y)∩unitBoundaryCells C.center).card := by
  have cnt := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four C.normalizedCover C.private_points y
    (mem_interiorSites.mp (Finset.mem_sdiff.mp hy).1)
  have h := Finset.card_sdiff_add_card_inter (neighbors C.center y) (unitBoundaryCells C.center)
  have hi := at_most_one_inner_neighbor C hp hy
  omega

theorem outer_pair_span {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14)
    {y : Fin C.m} {i j : Fin C.boundary.count}
    (hi : C.boundary.owner i∈neighbors C.center y)
    (hj : C.boundary.owner j∈neighbors C.center y) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j≤3 := by
  let G := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center
  have ei : G.Adj y (C.boundary.owner i) := mem_neighbors.mp hi
  have ej : G.Adj y (C.boundary.owner j) := mem_neighbors.mp hj
  let path : G.Walk (C.boundary.owner i) (C.boundary.owner j) := .cons ei.symm (.cons ej .nil)
  have h := DiskCovering.N25.Lower.Classification.BoundaryArcBounds.two_step_owner_span C path (by simp [path])
  omega

def outerIndices {ρ : ℝ} (C : Prepared25 ρ) (y : Fin C.m) : Finset (Fin C.boundary.count) :=
  Finset.univ.filter fun i => C.boundary.owner i ∈ neighbors C.center y

private theorem window_check : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check 14 3=true := by
  apply decide_eq_true
  intro c a b ha hb hab hh
  have hc := c.isLt
  have h1 := a.isLt
  have h2 := b.isLt
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.distance,DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.lift,DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward] at *
  split_ifs at * <;> omega

theorem outer_window {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14) (y : Fin C.m) :
    ∃ a : Fin C.boundary.count, ∀i∈outerIndices C y,DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a i≤3 := by
  classical
  have hC : DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check C.boundary.count 3=true := by rw [hb]; exact window_check
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.common_window hC C.boundary.count_pos
  intro i hi j hj
  exact outer_pair_span C hb (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem outer_image {ρ : ℝ} (C : Prepared25 ρ) (y : Fin C.m) :
    (outerIndices C y).image C.boundary.owner=(neighbors C.center y)∩unitBoundaryCells C.center := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
      (C.boundary.owner_range _).mpr ⟨i,rfl⟩⟩
  · intro ha
    obtain ⟨i,hi⟩ := (C.boundary.owner_range a).mp (Finset.mem_inter.mp ha).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [hi]; exact (Finset.mem_inter.mp ha).1⟩,hi⟩

theorem three_or_four {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock) :
    (outerIndices C y).card=3 ∨ (outerIndices C y).card=4 := by
  classical
  have low := outer_neighbor_count C hp hy
  rw [← outer_image C y,Finset.card_image_of_injective _ C.boundary.owner_injective] at low
  obtain ⟨a,hw⟩ := outer_window C hb y
  have inj : Function.Injective (DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a) := by
    intro i j he
    apply Fin.ext
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 := a.isLt
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward] at he
    split_ifs at he <;> omega
  have sub : (outerIndices C y).image (DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a)⊆Finset.range 4 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by have := hw j hj; omega)
  have high := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at high
  omega

/-- The two physical link neighbors of an actual neighbor remain distinct
after transport from the clipped Voronoi link to original center labels. -/
theorem link_pair {ρ : ℝ} (C : Prepared25 ρ) {y v : Fin C.m}
    (hy : y∈interiorSites C.center) (hv : v∈neighbors C.center y) :
    ∃ a b : Fin C.m, a≠b ∧ a∈neighbors C.center y ∧ b∈neighbors C.center y ∧
      VoronoiAdjacent C.center v a ∧ VoronoiAdjacent C.center v b := by
  classical
  let V : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor C.center y := ⟨v,mem_neighbors.mp hv⟩
  let G := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink C.center y
  have card : (G.neighborFinset V).card=2 := by
    rw [G.card_neighborFinset_eq_degree]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_degree_two C.normalizedCover (mem_interiorSites.mp hy) V
  obtain ⟨a,b,hne,he⟩ := Finset.card_eq_two.mp card
  have ha : G.Adj V a := (G.mem_neighborFinset _ _).mp (by rw [he]; simp)
  have hb : G.Adj V b := (G.mem_neighborFinset _ _).mp (by rw [he]; simp)
  exact ⟨a.val,b.val,fun h => hne (Subtype.ext h),mem_neighbors.mpr a.property,
    mem_neighbors.mpr b.property,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_edge_sites C.normalizedCover ha).2.2,
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_edge_sites C.normalizedCover hb).2.2⟩

/-- Every outer position in the link must have an adjacent occupied outer
position: two inner link neighbors would contradict the root-block closure. -/
theorem occupied_adjacent {ρ : ℝ} (C : Prepared25 ρ)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock)
    (hc : ∀ i j, VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner j) →
      j=C.boundary.next i ∨ i=C.boundary.next j)
    {i : Fin C.boundary.count} (hi : i∈outerIndices C y) :
    ∃ j∈outerIndices C y,j=C.boundary.next i ∨ i=C.boundary.next j := by
  classical
  obtain ⟨a,b,hab,ha,hb,hva,hvb⟩ := link_pair C (Finset.mem_sdiff.mp hy).1 (Finset.mem_filter.mp hi).2
  have outer : a∈unitBoundaryCells C.center ∨ b∈unitBoundaryCells C.center := by
    by_contra! hn
    exact hab (Finset.card_le_one.mp (at_most_one_inner_neighbor C hp hy) a
      (Finset.mem_sdiff.mpr ⟨ha,hn.1⟩) b (Finset.mem_sdiff.mpr ⟨hb,hn.2⟩))
  have lift {z : Fin C.m} (hz : z∈unitBoundaryCells C.center)
      (hzN : z∈neighbors C.center y) (hAdj : VoronoiAdjacent C.center (C.boundary.owner i) z) :
      ∃ j∈outerIndices C y,j=C.boundary.next i ∨ i=C.boundary.next j := by
    obtain ⟨j,rfl⟩ := (C.boundary.owner_range z).mp hz
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzN⟩,hc i j hAdj⟩
  exact outer.elim (fun h => lift h ha hva) (fun h => lift h hb hvb)

theorem endpoint_inner {ρ : ℝ} (C : Prepared25 ρ) {y : Fin C.m}
    (hy : y∈interiorSites C.center) (i : Fin C.boundary.count)
    (hi : i∈outerIndices C y) (only : Fin C.boundary.count)
    (hunique : ∀ j∈outerIndices C y,
      VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner j) → j=only) :
    ∃ x∈(neighbors C.center y)\unitBoundaryCells C.center,
      VoronoiAdjacent C.center (C.boundary.owner i) x := by
  obtain ⟨a,b,hab,ha,hb,hva,hvb⟩ := link_pair C hy (Finset.mem_filter.mp hi).2
  by_cases hA : a∈unitBoundaryCells C.center
  · by_cases hB : b∈unitBoundaryCells C.center
    · obtain ⟨j,rfl⟩ := (C.boundary.owner_range a).mp hA
      obtain ⟨k,rfl⟩ := (C.boundary.owner_range b).mp hB
      have hj := hunique j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩) hva
      have hk := hunique k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩) hvb
      exact (hab (congrArg C.boundary.owner (hj.trans hk.symm))).elim
    · exact ⟨b,Finset.mem_sdiff.mpr ⟨hb,hB⟩,hvb⟩
  · exact ⟨a,Finset.mem_sdiff.mpr ⟨ha,hA⟩,hva⟩

open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

private theorem offset_forward {n : ℕ} (hn : n=14) (a b : Fin n) :
    owner a (DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a b)=b := by
  subst n
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [owner,DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward,Fin.val_mk]
  split_ifs <;> omega

private theorem offset_injective {n : ℕ} (hn : n=14) (a : Fin n) {j k : Nat}
    (hj : j≤5) (hk : k≤5) (he : owner a j=owner a k) : j=k := by
  subst n
  have e := congrArg Fin.val he
  have ha := a.isLt
  simp only [owner,Fin.val_mk] at e
  omega

private theorem offset_next {ρ : ℝ} (C : Prepared25 ρ) (a : Fin C.boundary.count) (j : Nat) :
    C.boundary.next (owner a j)=owner a (j+1) := by
  rw [C.boundary_next_eq_rotate,owner_next]

def shortPositions {ρ : ℝ} (C : Prepared25 ρ) (y : Fin C.m) (start : Fin C.boundary.count) :
    Finset (Fin 4) := Finset.univ.filter (fun v => owner start v.val∈outerIndices C y)

def Touch (i j : Fin 4) : Prop := i.val+1=j.val ∨ j.val+1=i.val

private theorem local_shape (S : Finset (Fin 4)) (n : 3≤S.card)
    (h : ∀i:Fin 4,i∈S→∃j:Fin 4,j∈S ∧ Touch i j) :
    S={0,1,2} ∨ S={1,2,3} ∨ S={0,1,2,3} := by
  have ok : (Finset.univ : Finset (Fin 4)).powerset.checkAll (fun t => decide (3≤t.card →
      (∀i:Fin 4,i∈t→∃j:Fin 4,j∈t ∧ (i.val+1=j.val ∨ j.val+1=i.val)) →
        t={0,1,2} ∨ t={1,2,3} ∨ t={0,1,2,3}))=true := by decide +kernel
  have hs := (Finset.checkAll_eq_true _ _).mp ok S (Finset.mem_powerset.mpr (Finset.subset_univ S))
  exact (of_decide_eq_true hs) n h

theorem position_shape {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock)
    (hc : ∀ i j, VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner j) →
      j=C.boundary.next i ∨ i=C.boundary.next j) :
    ∃ start : Fin C.boundary.count,
      (∀i∈outerIndices C y, ∃ j∈shortPositions C y start, owner start j.val=i) ∧
      (shortPositions C y start={0,1,2} ∨ shortPositions C y start={1,2,3} ∨
        shortPositions C y start={0,1,2,3}) := by
  classical
  obtain ⟨w,window⟩ := outer_window C hb y
  let S := shortPositions C y w
  have cover (i : Fin C.boundary.count) (hi : i∈outerIndices C y) :
      ∃ j∈S,owner w j.val=i := by
    let j : Fin 4 := ⟨DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward w i,by have := window i hi; omega⟩
    have hj : owner w j.val=i := offset_forward hb w i
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hj]; exact hi⟩,hj⟩
  have himage : S.image (fun j:Fin 4 => owner w j.val)=outerIndices C y := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_image.mpr (cover i hi)
  have hcard : (S.image (fun j:Fin 4 => owner w j.val)).card≤S.card := Finset.card_image_le
  rw [himage] at hcard
  have cnt := three_or_four C hb hp hy
  refine ⟨w,cover,local_shape S (by omega) ?_⟩
  intro i hi
  obtain ⟨j,hj,hij⟩ := occupied_adjacent C hp hy hc (Finset.mem_filter.mp hi).2
  obtain ⟨k,hk,rfl⟩ := cover j hj
  refine ⟨k,hk,?_⟩
  rcases hij with h | h
  · rw [offset_next] at h
    exact Or.inl (offset_injective hb w (by omega) (by omega) h.symm)
  · rw [offset_next] at h
    exact Or.inr (offset_injective hb w (by omega) (by omega) h.symm)

structure Run {ρ : ℝ} (C : Prepared25 ρ) (y : Fin C.m) where
  start : Fin C.boundary.count
  first : Nat
  size : Nat
  size_cases : size=2 ∨ size=3
  window_bound : first+size≤3
  bridge : Fin C.m
  bridge_mem : bridge∈neighbors C.center y\unitBoundaryCells C.center
  complete : ∀ i∈outerIndices C y,∃j,first≤j ∧ j≤first+size ∧ owner start j=i
  occupied : ∀ j, first ≤ j → j ≤ first + size → owner start j ∈ outerIndices C y
  bridge_first : VoronoiAdjacent C.center (C.boundary.owner (owner start first)) bridge
  bridge_last : VoronoiAdjacent C.center (C.boundary.owner (owner start (first+size))) bridge

theorem run_exists {ρ : ℝ} (C : Prepared25 ρ) (hb : C.boundary.count=14)
    (hp : (interiorSites C.center\C.centralBlock).card=1) {y : Fin C.m}
    (hy : y∈interiorSites C.center\C.centralBlock)
    (hc : ∀ i j, VoronoiAdjacent C.center (C.boundary.owner i) (C.boundary.owner j) →
      j=C.boundary.next i ∨ i=C.boundary.next j) : Nonempty (Run C y) := by
  obtain ⟨w,cover,shape⟩ := position_shape C hb hp hy hc
  let S := shortPositions C y w
  obtain ⟨l,m,hm,h3,range⟩ : ∃l m:Nat,(m=2 ∨ m=3) ∧ l+m≤3 ∧
      ∀j:Fin 4,j∈S ↔ l≤j.val ∧ j.val≤l+m := by
    rcases shape with h | h | h
    · refine ⟨0,2,Or.inl rfl,by omega,?_⟩
      intro j; change j∈shortPositions C y w ↔ _; rw [h]; fin_cases j <;> decide
    · refine ⟨1,2,Or.inl rfl,by omega,?_⟩
      intro j; change j∈shortPositions C y w ↔ _; rw [h]; fin_cases j <;> decide
    · refine ⟨0,3,Or.inr rfl,by omega,?_⟩
      intro j; change j∈shortPositions C y w ↔ _; rw [h]; fin_cases j <;> decide
  have covered (i) (hi : i∈outerIndices C y) : ∃ j,l≤j ∧ j≤l+m ∧ owner w j=i := by
    obtain ⟨j,hj,he⟩ := cover i hi
    exact ⟨j.val,((range j).mp hj).1,((range j).mp hj).2,he⟩
  have inside (j) (hlo : l≤j) (hhi : j≤l+m) : owner w j∈outerIndices C y := by
    let v : Fin 4 := ⟨j,by omega⟩
    exact (Finset.mem_filter.mp ((range v).mpr ⟨hlo,hhi⟩)).2
  have step (j k : Nat) (hj : j≤3) (hk : k≤3)
      (edge : VoronoiAdjacent C.center (C.boundary.owner (owner w j)) (C.boundary.owner (owner w k))) :
      k=j+1 ∨ j=k+1 := by
    have hh := hc _ _ edge
    simp only [offset_next] at hh
    exact hh.elim (fun h => Or.inl (offset_injective hb w (by omega) (by omega) h))
      (fun h => Or.inr (offset_injective hb w (by omega) (by omega) h))
  obtain ⟨x,hx,hfirst⟩ := endpoint_inner C (Finset.mem_sdiff.mp hy).1 (owner w l)
    (inside l (by omega) (by omega)) (owner w (l+1)) (by
      intro i hi edge
      obtain ⟨k,hk,hu,rfl⟩ := covered i hi
      exact congrArg (owner w) (by have := step l k (by omega) (by omega) edge; omega))
  obtain ⟨z,hz,hlast⟩ := endpoint_inner C (Finset.mem_sdiff.mp hy).1 (owner w (l+m))
    (inside (l+m) (by omega) (by omega)) (owner w (l+m-1)) (by
      intro i hi edge
      obtain ⟨k,hk,hu,rfl⟩ := covered i hi
      exact congrArg (owner w) (by have := step (l+m) k h3 (by omega) edge; omega))
  have he := Finset.card_le_one.mp (at_most_one_inner_neighbor C hp hy) z hz x hx
  exact ⟨⟨w,l,m,hm,h3,x,hx,covered,inside,hfirst,he ▸ hlast⟩⟩

namespace Run
variable {ρ : ℝ} {C : Prepared25 ρ} {y : Fin C.m} (S : Run C y)

def outer (j : Nat) := C.boundary.owner (owner S.start (S.first+j))

theorem near (j : Nat) (hj : j≤S.size) : VoronoiAdjacent C.center y (S.outer j) :=
  mem_neighbors.mp (Finset.mem_filter.mp (S.occupied (S.first+j) (by omega) (by omega))).2

theorem outer_step (j : Nat) : VoronoiAdjacent C.center (S.outer j) (S.outer (j+1)) := by
  have h := C.boundary_step_adjacent (owner S.start (S.first+j))
  simpa only [outer,offset_next,Nat.add_assoc] using h

theorem outer_face (j : Nat) (hj : j<S.size) :
    ({S.outer j,S.outer (j+1),y} : Finset (Fin C.m))∈voronoiFaces C.center :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
    (S.outer_step j) (S.near (j+1) (by omega)).symm (S.near j (by omega))

theorem first_face : ({S.bridge,S.outer 0,y} : Finset (Fin C.m))∈voronoiFaces C.center :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
    (by simpa only [outer,Nat.add_zero] using S.bridge_first.symm) (S.near 0 (by omega)).symm
    (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1)

theorem last_face : ({S.outer S.size,S.bridge,y} : Finset (Fin C.m))∈voronoiFaces C.center :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
    S.bridge_last (mem_neighbors.mp (Finset.mem_sdiff.mp S.bridge_mem).1).symm (S.near _ le_rfl)

end Run

private theorem priced_cross (a b : Point) {r : ℝ} (hr : 0<r) :
    cross a b≤r*sqNorm b+sqNorm a/(4*r) := by
  have he : r*sqNorm b+sqNorm a/(4*r)=(4*r^2*sqNorm b+sqNorm a)/(4*r) := by
    field_simp [hr.ne']
  rw [he]
  apply (le_div_iff₀ (by positivity : 0<4*r)).mpr
  simp only [cross,sqNorm]
  nlinarith only [sq_nonneg (2*r*b.1+a.2),sq_nonneg (2*r*b.2-a.1)]

/-- Affine majorant of the actual face area in the squared length of one
specified original edge. Both other endpoint rods use the same witness. -/
theorem edge_area_price (w a b c : Point) {r : ℝ}
    (ha : sqDist w a≤r^2) (hb : sqDist w b≤r^2) (hc : sqDist w c≤r^2) :
    (cross a b+cross b c+cross c a)/2 ≤
      (5731/5000)*r^2+(533/10000)*sqDist a b := by
  let H : Point := ((b.1-a.1)/2,(b.2-a.2)/2)
  let H' : Point := (-H.1,-H.2)
  let M : Point := ((a.1+b.1)/2-w.1,(a.2+b.2)/2-w.2)
  let T := vsub c w
  have first := priced_cross H T (by norm_num : (0:ℝ)<4131/10000)
  have second := priced_cross H' M (by norm_num : (0:ℝ)<7331/10000)
  have aa : cross H T+cross H' M=(cross a b+cross b c+cross c a)/2 := by
    dsimp only [H,H',T,vsub,M,cross]; ring
  have mm : sqNorm M+sqNorm H=(sqDist w a+sqDist w b)/2 := by
    dsimp only [M,H,sqNorm,sqDist]; ring
  have tt : sqNorm T=sqDist w c := by dsimp only [T,vsub,sqNorm,sqDist]; ring
  have hh : sqNorm H'=sqNorm H := by dsimp only [H',sqNorm]; ring
  have dd : sqDist a b=4*sqNorm H := by dsimp only [H,sqNorm,sqDist]; ring
  rw [tt] at first
  rw [hh] at second
  rw [dd,←aa]
  let excess : ℝ := 1/(4*(4131/10000)) + 1/(4*(7331/10000)) - 7331/10000
  have hsum : cross H T + cross H' M ≤ (5731/5000)*r^2 + excess*sqNorm H := by
    dsimp only [excess]
    norm_num at first second ⊢
    linarith only [first, second, ha, hb, hc, mm]
  have hslack : excess ≤ 4*(533/10000) := by norm_num [excess]
  calc
    _ ≤ _ := hsum
    _ ≤ (5731/5000)*r^2 + (4*(533/10000))*sqNorm H :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hslack (sqNorm_nonneg H))
    _ = _ := by ring

end
end DiskCovering.N25.Lower.Classification.B14Satellite
