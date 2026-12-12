module

public import DiskCovering.N29.Lower.B15.K11.Ear
public import DiskCovering.N29.Lower.Classification.ShellFaceBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (cross)
open Geometry.Rod (orient orient_reverse)

open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

private theorem ear_indices {m : ℕ} (size : m = 11) (j : Fin m) :
    j ≠ finRotate m (finRotate m j) ∧
    (∀ i : Fin m, ({i, finRotate m i} : Finset (Fin m)) ≠
      {j, finRotate m (finRotate m j)}) := by
  subst m
  revert j
  decide +kernel

private def LongPair {m : ℕ} (edge : Finset (Fin m)) : Prop :=
  ∃ j : Fin m, ∃ k : Fin 2,
    edge = {j, ((finRotate m : Fin m → Fin m)^[k.val + 4]) j}

private theorem third_shell_index {m : ℕ} (size : m = 11) (j k : Fin m) :
    k = j ∨ k = finRotate m j ∨ k = finRotate m (finRotate m j) ∨
      k = (finRotate m).symm j ∨ k = finRotate m (finRotate m (finRotate m j)) ∨
      LongPair {j, k} ∨ LongPair {finRotate m (finRotate m j), k} := by
  subst m
  unfold LongPair
  revert j k
  decide +kernel

private theorem face_edge {n : ℕ} {F : FaceSet n} {f : Finset (Fin n)} (real : f ∈ F)
    {a b : Fin n} (different : a ≠ b) (ha : a ∈ f) (hb : b ∈ f) :
    ({a,b} : Finset (Fin n)) ∈ diskEdges F := by
  apply Finset.mem_biUnion.mpr
  refine ⟨f, real, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair different⟩⟩
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb

/-- The root edge of an actual shell ear has a second actual block face.
The eleven-shell chord bound leaves only the adjacent left slot, adjacent
right slot, or a genuine deep vertex as its third label. -/
theorem ear_other_face {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (size : P.size = 11) (triangles : ∀ f ∈ F, f.card = 3)
    (noLong : ∀ (i : Fin P.size) (steps : ℕ), (steps = 4 ∨ steps = 5) →
      ({P.vertices i, P.vertices (((finRotate P.size : Fin P.size → Fin P.size)^[steps]) i)} :
        Finset (Fin n)) ∉ diskEdges F)
    (j : Fin P.size) (ear : shellEar P j ∈ onBlock F Q) :
    let next := finRotate P.size
    let a := P.vertices j
    let c := P.vertices (next (next j))
    ∃ z : Fin n, z ∉ ({a,c} : Finset (Fin n)) ∧
      ({a,c,z} : Finset (Fin n)) ∈ onBlock F Q ∧
      ({a,c,z} : Finset (Fin n)) ≠ shellEar P j ∧
      (z = P.vertices (next.symm j) ∨ z = P.vertices (next (next (next j))) ∨
        z ∈ Q \ ownerShell Q O (diskEdges F)) := by
  classical
  let next := finRotate P.size
  let a := P.vertices j
  let c := P.vertices (next (next j))
  let root : Finset (Fin n) := {a,c}
  have rootsDistinct : a ≠ c := P.vertices.injective.ne (ear_indices size j).1
  have rootCard : root.card = 2 := Finset.card_pair rootsDistinct
  have subEar : root ⊆ shellEar P j := by
    simp [root, a, c, next, shellEar, Finset.insert_subset_iff]
  have rootActual : root ∈ onBlock (diskEdges F) Q := by
    obtain ⟨real, contained⟩ := Finset.mem_filter.mp ear
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨shellEar P j, real, Finset.mem_powersetCard.mpr ⟨subEar, rootCard⟩⟩,
      subEar.trans contained⟩
  have rootInternal : root ∉ cyclicEdges P.vertices := by
    intro mem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp mem
    apply (ear_indices size j).2 i
    apply Finset.image_injective P.vertices.injective
    simpa only [Finset.image_insert, Finset.image_singleton] using hi
  let around := (onBlock F Q).filter fun f => root ⊆ f
  have aroundCard : around.card = 2 := by
    simpa only [around, ite_eq_right rootInternal] using P.incidence root rootActual
  obtain ⟨f,hf,other⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {shellEar P j}) (t := around) (by rw [aroundCard]; simp)
  have distinct : f ≠ shellEar P j := by simpa only [Finset.mem_singleton] using other
  obtain ⟨retained, endpoints⟩ := Finset.mem_filter.mp hf
  obtain ⟨real, contained⟩ := Finset.mem_filter.mp retained
  have card : f.card = 3 := triangles f real
  obtain ⟨z,hz,offRoot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := root) (t := f) (by rw [rootCard, card]; decide)
  have pair (x : Fin n) : ({a,c,x} : Finset (Fin n)) = insert x root := by
    ext y
    simp only [root, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have face : ({a,c,z} : Finset (Fin n)) = f := by
    rw [pair]
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hz, endpoints⟩)
    rw [card, Finset.card_insert_of_notMem offRoot, rootCard]
  have middle : z ≠ P.vertices (next j) := by
    intro h
    apply distinct
    rw [← face, h]
    ext y
    simp only [a,c,next,shellEar, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨z,offRoot, face.symm ▸ retained, face.symm ▸ distinct, ?_⟩
  by_cases onShell : z ∈ ownerShell Q O (diskEdges F)
  · rw [← P.vertex_set] at onShell
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp onShell
    have noPair {u v : Fin P.size}
        (edge : ({P.vertices u,P.vertices v} : Finset (Fin n)) ∈ diskEdges F) :
        ¬ LongPair ({u,v} : Finset (Fin P.size)) := by
      rintro ⟨i,s,eq⟩
      have images := congrArg (Finset.image P.vertices) eq
      simp only [Finset.image_insert, Finset.image_singleton] at images
      exact noLong i (s.val + 4) (by have := s.isLt; omega) (images ▸ edge)
    have leftEdge : ({a,P.vertices k} : Finset (Fin n)) ∈ diskEdges F :=
      face_edge real (fun h => offRoot (by rw [← h]; simp [root])) (endpoints (by simp [root])) hz
    have rightEdge : ({c,P.vertices k} : Finset (Fin n)) ∈ diskEdges F :=
      face_edge real (fun h => offRoot (by rw [← h]; simp [root])) (endpoints (by simp [root])) hz
    rcases third_shell_index size j k with h | h | h | h | h | h | h
    · exact (offRoot (by rw [h]; simp [root,a])).elim
    · exact (middle (congrArg P.vertices h)).elim
    · exact (offRoot (by rw [h]; simp [root,c,next])).elim
    · exact Or.inl (congrArg P.vertices h)
    · exact Or.inr (Or.inl (congrArg P.vertices h))
    · exact (noPair leftEdge h).elim
    · exact (noPair rightEdge h).elim
  · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨contained hz, onShell⟩))

private theorem ear_vertices_distinct {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (P : ShellPatch O Q F) (j : Fin P.size) :
    let a := P.vertices j
    let b := P.vertices (finRotate P.size j)
    let c := P.vertices (finRotate P.size (finRotate P.size j))
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have size := P.size_ge
  exact ⟨P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) j).symm,
    P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne (by omega) j).symm,
    P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) (finRotate P.size j)).symm⟩

/-- The outer face and the original ear lie on opposite sides of their
common shell edge, fixing the ear's counterclockwise order. -/
theorem ear_orientation {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (disjoint : Disjoint Q (positiveOwners d))
    (j : Fin P.size) (ear : shellEar P j ∈ onBlock D.labels.1 Q)
    (outward : 0 ≤ orient (d (P.vertices (finRotate P.size j))) (d (P.vertices j)) (d (P.supporter j))) :
    0 < orient (d (P.vertices j)) (d (P.vertices (finRotate P.size j)))
      (d (P.vertices (finRotate P.size (finRotate P.size j)))) := by
  let a := P.vertices j
  let b := P.vertices (finRotate P.size j)
  let c := P.vertices (finRotate P.size (finRotate P.size j))
  let o := P.supporter j
  obtain ⟨real, contained⟩ := Finset.mem_filter.mp ear
  obtain ⟨ab,ac,bc⟩ := ear_vertices_distinct P j
  have ha : a ∈ shellEar P j := by simp [a, shellEar]
  have hb : b ∈ shellEar P j := by simp [b, shellEar]
  have hc : c ∈ shellEar P j := by simp [c, shellEar]
  have ownerOutside : o ∉ Q := fun h => Finset.disjoint_left.mp disjoint h (P.genuine_owner j)
  have outerMem : o ∈ ({a,b,o} : Finset (Fin n)) := by simp
  have distinct : shellEar P j ≠ ({a,b,o} : Finset (Fin n)) :=
    fun h => ownerOutside (contained (h.symm ▸ outerMem))
  have product := D.incidences.recurs.original_opposite M real (P.outside j) distinct ab ac bc
    (fun h : a = o => ownerOutside (h ▸ contained ha))
    (fun h : b = o => ownerOutside (h ▸ contained hb))
    ha hb hc (by simp) (by simp) outerMem
  change orient (d a) (d b) (d c) * orient (d a) (d b) (d o) < 0 at product
  have outside : orient (d a) (d b) (d o) ≤ 0 := by
    change 0 ≤ orient (d b) (d a) (d o) at outward
    rw [orient_reverse] at outward
    exact neg_nonneg.mp outward
  change 0 < orient (d a) (d b) (d c)
  by_contra! nonpositive
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos nonpositive outside)) product

/-- The neighbor across the actual ear root is counterclockwise when its
first two vertices traverse the root in the reverse direction to the ear. -/
theorem ear_neighbor_orientation {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (j : Fin P.size)
    (ear : shellEar P j ∈ onBlock D.labels.1 Q) (z : Fin n)
    (neighbor : {P.vertices j, P.vertices (finRotate P.size (finRotate P.size j)),z} ∈ onBlock D.labels.1 Q)
    (distinct : ({P.vertices j, P.vertices (finRotate P.size (finRotate P.size j)),z} : Finset (Fin n))
      ≠ shellEar P j)
    (positive : 0 < orient (d (P.vertices j)) (d (P.vertices (finRotate P.size j)))
      (d (P.vertices (finRotate P.size (finRotate P.size j))))) :
    0 < orient (d (P.vertices j)) (d (P.vertices (finRotate P.size (finRotate P.size j)))) (d z) := by
  let a := P.vertices j
  let b := P.vertices (finRotate P.size j)
  let c := P.vertices (finRotate P.size (finRotate P.size j))
  have real : ({a,c,z} : Finset (Fin n)) ∈ D.labels.1 := (Finset.mem_filter.mp neighbor).1
  obtain ⟨ab,ac,bc⟩ := ear_vertices_distinct P j
  have offRoot : z ∉ ({a,c} : Finset (Fin n)) := by
    intro hit
    have card := (D.incidences.faces {a,c,z} real).1
    have eq : ({a,c,z} : Finset (Fin n)) = insert z {a,c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [eq, Finset.insert_eq_of_mem hit, Finset.card_pair ac] at card
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at offRoot
  have product := D.incidences.recurs.original_opposite M (Finset.mem_filter.mp ear).1 real
    distinct.symm (i := a) (j := c) (k := b) (l := z)
    ac ab bc.symm (fun eq => offRoot.1 eq.symm) (fun eq => offRoot.2 eq.symm)
    (by simp [a, shellEar]) (by simp [c, shellEar]) (by simp [b, shellEar])
    (by simp) (by simp) (by simp)
  change orient (d a) (d c) (d b) * orient (d a) (d c) (d z) < 0 at product
  have earSide : orient (d a) (d c) (d b) < 0 := by
    rw [orient_swap]
    exact neg_lt_zero.mpr positive
  change 0 < orient (d a) (d c) (d z)
  by_contra! nonpositive
  exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos earSide.le nonpositive)) product

/-- The selected original ear has one genuine face point and leaves
fourteen original block faces in the area bound. -/
theorem physical_ear {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) (sites : Q.card = 14)
    (stokes : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d P.vertices)
    (disjoint : Disjoint Q (positiveOwners d))
    (j : Fin P.size) (ear : shellEar P j ∈ onBlock D.labels.1 Q)
    (outward : 0 ≤ orient (d (P.vertices (finRotate P.size j))) (d (P.vertices j)) (d (P.supporter j))) :
    let a := P.vertices j
    let b := P.vertices (finRotate P.size j)
    let c := P.vertices (finRotate P.size (finRotate P.size j))
    (∃ w, inUnitDisk w ∧ ∀ x ∈ shellEar P j, sqDist (d x) w ≤ r^2) ∧
    (∑ i, cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) / 2 -
      orient (d a) (d b) (d c) / 2 ≤ 14 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 := by
  have real := (Finset.mem_filter.mp ear).1
  constructor
  · obtain ⟨w,inside,rods⟩ := D.face_rods M.covering real
    exact ⟨w, inside, fun x hx => (rods x hx).1⟩
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have faces : (onBlock D.labels.1 Q).card = 15 := by have h := P.face_count; omega
  have area := DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos real
  change DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (shellEar P j) = _ at area
  rw [abs_of_pos (ear_orientation D M P disjoint j ear outward)] at area
  have bound := DiskCovering.N29.Lower.Classification.BlockStokes.remaining_area T pos M.covering (stokes T)
    (Finset.singleton_subset_iff.mpr ear)
  simpa only [Finset.sum_singleton, faces, Finset.card_singleton, Nat.reduceSub,
    Nat.cast_ofNat, area] using bound

/-- Select the original ear and its distinct neighbor across the marked
root edge. Each face retains its own genuine witness and contributes its
directed area in the actual orientation. -/
theorem physical_ear_pair {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) (sites : Q.card = 14)
    (stokes : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d P.vertices)
    (disjoint : Disjoint Q (positiveOwners d))
    (j : Fin P.size) (ear : shellEar P j ∈ onBlock D.labels.1 Q)
    (outward : 0 ≤ orient (d (P.vertices (finRotate P.size j))) (d (P.vertices j)) (d (P.supporter j)))
    (z : Fin n)
    (neighbor : {P.vertices j, P.vertices (finRotate P.size (finRotate P.size j)),z} ∈ onBlock D.labels.1 Q)
    (distinct : ({P.vertices j, P.vertices (finRotate P.size (finRotate P.size j)),z} : Finset (Fin n))
      ≠ shellEar P j) :
    let a := P.vertices j
    let b := P.vertices (finRotate P.size j)
    let c := P.vertices (finRotate P.size (finRotate P.size j))
    (∃ w₀ w₁, inUnitDisk w₀ ∧ inUnitDisk w₁ ∧
      (∀ x ∈ shellEar P j, sqDist (d x) w₀ ≤ r^2) ∧
      (∀ x ∈ ({a,c,z} : Finset (Fin n)), sqDist (d x) w₁ ≤ r^2)) ∧
    (∑ i, cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) / 2 -
      (orient (d a) (d b) (d c) / 2 + orient (d a) (d c) (d z) / 2) ≤
      13 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 := by
  have originalEar := (Finset.mem_filter.mp ear).1
  have originalNeighbor := (Finset.mem_filter.mp neighbor).1
  constructor
  · obtain ⟨w₀,h₀,rods₀⟩ := D.face_rods M.covering originalEar
    obtain ⟨w₁,h₁,rods₁⟩ := D.face_rods M.covering originalNeighbor
    exact ⟨w₀,w₁,h₀,h₁, fun x hx => (rods₀ x hx).1, fun x hx => (rods₁ x hx).1⟩
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have faces : (onBlock D.labels.1 Q).card = 15 := by have h := P.face_count; omega
  have earArea := DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos originalEar
  change DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (shellEar P j) = _ at earArea
  have neighborArea := DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos originalNeighbor
  have earPositive := ear_orientation D M P disjoint j ear outward
  rw [abs_of_pos earPositive] at earArea
  rw [abs_of_pos (ear_neighbor_orientation D M P j ear z neighbor distinct earPositive)] at neighborArea
  have chosen : ({shellEar P j, {P.vertices j, P.vertices (finRotate P.size (finRotate P.size j)),z}} :
      FaceSet n) ⊆ onBlock D.labels.1 Q := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ear, neighbor⟩
  have bound := DiskCovering.N29.Lower.Classification.BlockStokes.remaining_area T pos M.covering (stokes T) chosen
  simpa only [Finset.sum_pair distinct.symm, Finset.card_pair distinct.symm, faces,
    Nat.reduceSub, Nat.cast_ofNat, earArea, neighborArea] using bound

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
