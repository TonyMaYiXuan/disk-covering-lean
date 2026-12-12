module

public import DiskCovering.N12.Lower.Classification.RootFace
public import DiskCovering.N12.Lower.Classification.InteriorRoot
public import DiskCovering.N12.Lower.Classification.FreeFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FinitePathInner

@[expose] public section

/-! The boundary-third-vertex root case. This file derives the complete
boundary link path and the separation caused by deleting the root face's
opposite link edge. These are consequences of `LegalDisk`, not assumptions
about the output of deletion. The later passage from the split complex to
two independently relabelled legal disks is a separate global obligation. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder
open DiskCovering.Geometry.FiniteComplex.FinitePathInner
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

namespace LegalDisk
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} (D : LegalDisk B I fs)
include D

def boundaryPrevVertex (v : Fin (B+I)) (_hv : v.val < B) : Fin (B+I) :=
  ⟨if v.val=0 then B-1 else v.val-1,by have hB := D.boundary_ge_three; split_ifs <;> omega⟩

def boundaryNextVertex (v : Fin (B+I)) (hv : v.val < B) : Fin (B+I) :=
  ⟨if v.val+1<B then v.val+1 else 0,by have hB := D.boundary_ge_three; split_ifs <;> omega⟩

theorem boundaryPrev_lt (v : Fin (B+I)) (hv : v.val < B) :
    (D.boundaryPrevVertex v hv).val < B := by
  have hB := D.boundary_ge_three
  dsimp [boundaryPrevVertex]
  split_ifs <;> omega

theorem boundaryNext_lt (v : Fin (B+I)) (hv : v.val < B) :
    (D.boundaryNextVertex v hv).val < B := by
  have hB := D.boundary_ge_three
  dsimp [boundaryNextVertex]
  split_ifs <;> omega

theorem boundaryPrev_ne (v : Fin (B+I)) (hv : v.val < B) :
    D.boundaryPrevVertex v hv ≠ v := by
  intro he
  have h := congrArg Fin.val he
  have hB := D.boundary_ge_three
  dsimp [boundaryPrevVertex] at h
  split_ifs at h <;> omega

theorem boundaryNext_ne (v : Fin (B+I)) (hv : v.val < B) :
    D.boundaryNextVertex v hv ≠ v := by
  intro he
  have h := congrArg Fin.val he
  have hB := D.boundary_ge_three
  dsimp [boundaryNextVertex] at h
  split_ifs at h <;> omega

theorem boundaryPrev_ne_next (v : Fin (B+I)) (hv : v.val < B) :
    D.boundaryPrevVertex v hv ≠ D.boundaryNextVertex v hv := by
  intro he
  have h := congrArg Fin.val he
  have hB := D.boundary_ge_three
  dsimp [boundaryPrevVertex,boundaryNextVertex] at h
  split_ifs at h <;> omega

theorem next_vertex_mod (v : Fin (B+I)) (hv : v.val < B) :
    (D.boundaryNextVertex v hv).val = (v.val+1)%B := by
  dsimp [boundaryNextVertex]
  split_ifs with hh
  · exact (Nat.mod_eq_of_lt hh).symm
  · have he : v.val+1=B := by omega
    simp [he]

theorem prev_vertex_mod (v : Fin (B+I)) (hv : v.val < B) :
    ((D.boundaryPrevVertex v hv).val+1)%B = v.val := by
  have hB := D.boundary_ge_three
  dsimp [boundaryPrevVertex]
  split_ifs with hh
  · rw [show B-1+1=B by omega,Nat.mod_self,hh]
  · rw [show v.val-1+1=v.val by omega,Nat.mod_eq_of_lt hv]

theorem boundaryPair_iff_prev_next (v a : Fin (B+I)) (hv : v.val < B) :
    boundaryPair B v.val a.val ↔
      a = D.boundaryPrevVertex v hv ∨ a = D.boundaryNextVertex v hv := by
  constructor
  · rintro ⟨_,ha,hstep⟩
    rcases hstep with hstep | hstep
    · right
      apply Fin.ext
      rw [D.next_vertex_mod]
      exact hstep.symm
    · left
      apply Fin.ext
      by_cases hlast : a.val+1<B
      · rw [Nat.mod_eq_of_lt hlast] at hstep
        have hv0 : v.val ≠ 0 := by omega
        simp only [boundaryPrevVertex,ite_eq_right hv0]
        omega
      · have he : a.val+1=B := by omega
        rw [he,Nat.mod_self] at hstep
        have hv0 : v.val=0 := hstep.symm
        simp only [boundaryPrevVertex,ite_eq_left hv0]
        omega
  · rintro (rfl | rfl)
    · exact ⟨hv,D.boundaryPrev_lt v hv,Or.inr (D.prev_vertex_mod v hv)⟩
    · exact ⟨hv,D.boundaryNext_lt v hv,Or.inl (D.next_vertex_mod v hv).symm⟩

theorem boundary_neighbor_adj (v a : Fin (B+I)) (hne : v ≠ a)
    (hb : boundaryPair B v.val a.val) : siteAdj (B+I) fs v a := by
  have hc := D.pair_incidence v a hne
  rw [ite_eq_left hb] at hc
  have hpos : 0 < pairFaceCount fs v.val a.val := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hpos
  exact ⟨hne,k,(Finset.mem_filter.mp hk).2⟩

def beforeAtBoundary (v : Fin (B+I)) (hv : v.val < B) :
    {a : Fin (B+I) // siteAdj (B+I) fs v a} :=
  ⟨D.boundaryPrevVertex v hv,D.boundary_neighbor_adj v _
    (D.boundaryPrev_ne v hv).symm
    ((D.boundaryPair_iff_prev_next v _ hv).2 (Or.inl rfl))⟩

def afterAtBoundary (v : Fin (B+I)) (hv : v.val < B) :
    {a : Fin (B+I) // siteAdj (B+I) fs v a} :=
  ⟨D.boundaryNextVertex v hv,D.boundary_neighbor_adj v _
    (D.boundaryNext_ne v hv).symm
    ((D.boundaryPair_iff_prev_next v _ hv).2 (Or.inr rfl))⟩

theorem boundary_link_endpoint_degrees (v : Fin (B+I)) (hv : v.val < B) :
    (linkGraph (B+I) fs v).degree (D.beforeAtBoundary v hv) = 1 ∧
    (linkGraph (B+I) fs v).degree (D.afterAtBoundary v hv) = 1 := by
  constructor
  · rw [D.link_degree]
    change pairFaceCount fs v.val (D.boundaryPrevVertex v hv).val = 1
    rw [D.pair_incidence v _ (D.boundaryPrev_ne v hv).symm,
      ite_eq_left ((D.boundaryPair_iff_prev_next v _ hv).2 (Or.inl rfl))]
  · rw [D.link_degree]
    change pairFaceCount fs v.val (D.boundaryNextVertex v hv).val = 1
    rw [D.pair_incidence v _ (D.boundaryNext_ne v hv).symm,
      ite_eq_left ((D.boundaryPair_iff_prev_next v _ hv).2 (Or.inr rfl))]

theorem boundary_link_inner_degree (v : Fin (B+I)) (hv : v.val < B)
    (a : {a : Fin (B+I) // siteAdj (B+I) fs v a})
    (ha : a ≠ D.beforeAtBoundary v hv) (hb : a ≠ D.afterAtBoundary v hv) :
    (linkGraph (B+I) fs v).degree a = 2 := by
  have hbp : ¬ boundaryPair B v.val a.val.val := by
    intro h
    rcases (D.boundaryPair_iff_prev_next v a.val hv).1 h with h | h
    · exact ha (Subtype.ext h)
    · exact hb (Subtype.ext h)
  rw [D.link_degree,D.pair_incidence v a.val a.property.1,ite_eq_right hbp,ite_eq_left a.property]

/-- All neighbors and all edges of the boundary link occur once in this
ordered path, whose two endpoints are the original boundary neighbors. -/
theorem boundary_link_order (v : Fin (B+I)) (hv : v.val < B) :
    ∃ xs : List {a : Fin (B+I) // siteAdj (B+I) fs v a},
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (D.beforeAtBoundary v hv) ∧
      xs.getLast? = some (D.afterAtBoundary v hv) ∧
      (∀ a, a ∈ xs) ∧
      ∀ a b, (linkGraph (B+I) fs v).Adj a b ↔
        s(a,b) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)) := by
  have hne : D.beforeAtBoundary v hv ≠ D.afterAtBoundary v hv := by
    intro h
    exact D.boundaryPrev_ne_next v hv (congrArg Subtype.val h)
  exact exists_ordered_path_of_endpoint_degrees (linkGraph (B+I) fs v)
    (D.beforeAtBoundary v hv) (D.afterAtBoundary v hv) hne (D.links_connected v)
    (D.boundary_link_endpoint_degrees v hv).1 (D.boundary_link_endpoint_degrees v hv).2
    (D.boundary_link_inner_degree v hv)

end LegalDisk

/-- The record identifies the already existing root face. No property of
the two child disks is a field. -/
structure BoundaryRoot {B I : ℕ} {fs : List Face} (D : LegalDisk B I fs) where
  vertex : Fin (B+I)
  boundary : 1 ≤ vertex.val ∧ vertex.val ≤ B-2
  face : Fin fs.length
  face_eq : fs.get face = ⟨0,vertex.val,B-1⟩

namespace BoundaryRoot
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

theorem vertex_lt : r.vertex.val < B := by have h := r.boundary; have hB := D.boundary_ge_three; omega
theorem vertex_ne_left : r.vertex ≠ D.rootLeft := by
  intro h
  have he := congrArg Fin.val h
  have hb := r.boundary
  dsimp [DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft] at he
  omega
theorem vertex_ne_right : r.vertex ≠ D.rootRight := by
  intro h
  have he := congrArg Fin.val h
  have hb := r.boundary
  have hB := D.boundary_ge_three
  dsimp [DiskCovering.N12.Lower.Classification.LegalDisk.rootRight] at he
  omega

theorem root_contains_vertex : containsVertex fs r.face r.vertex.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices]

theorem root_contains_left : containsVertex fs r.face D.rootLeft.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices,DiskCovering.N12.Lower.Classification.LegalDisk.rootLeft]

theorem root_contains_right : containsVertex fs r.face D.rootRight.val := by
  unfold containsVertex
  rw [r.face_eq]
  simp [faceVertices,DiskCovering.N12.Lower.Classification.LegalDisk.rootRight]

def leftAtVertex : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} :=
  ⟨D.rootLeft,r.vertex_ne_left,r.face,
    r.root_contains_vertex,r.root_contains_left⟩

def rightAtVertex : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} :=
  ⟨D.rootRight,r.vertex_ne_right,r.face,
    r.root_contains_vertex,r.root_contains_right⟩

theorem opposite_link_edge :
    (linkGraph (B+I) fs r.vertex).Adj r.leftAtVertex r.rightAtVertex := by
  refine ⟨?_,r.face,?_,?_,?_⟩
  · intro h
    exact D.root_endpoints_ne (congrArg Subtype.val h)
  · exact r.root_contains_vertex
  · exact r.root_contains_left
  · exact r.root_contains_right

theorem ordered_link :
    ∃ xs : List {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a},
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (D.beforeAtBoundary r.vertex r.vertex_lt) ∧
      xs.getLast? = some (D.afterAtBoundary r.vertex r.vertex_lt) ∧
      (∀ a, a ∈ xs) ∧
      ∀ a b, (linkGraph (B+I) fs r.vertex).Adj a b ↔
        s(a,b) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)) :=
  D.boundary_link_order r.vertex r.vertex_lt

end BoundaryRoot

/-- The dichotomy's boundary branch supplies the literal input root
record; sorting fixes the root face to `(0,k,B-1)`. -/
def boundaryRootOfThird {B I : ℕ} {fs : List Face} (D : LegalDisk B I fs)
    (hk : 1 ≤ D.rootThirdNat ∧ D.rootThirdNat ≤ B-2) : BoundaryRoot D := by
  refine ⟨D.rootThird,hk,D.rootFaceIndex,?_⟩
  have hs := D.sorted_faces (fs.get D.rootFaceIndex) (List.get_mem _ _)
  have he := D.rootFace_vertices
  have ha : (fs.get D.rootFaceIndex).a ∈ ({0,B-1,D.rootThirdNat}:Finset ℕ) := by
    rw [← he]
    simp [faceVertices]
  have hb : (fs.get D.rootFaceIndex).b ∈ ({0,B-1,D.rootThirdNat}:Finset ℕ) := by
    rw [← he]
    simp [faceVertices]
  have hc : (fs.get D.rootFaceIndex).c ∈ ({0,B-1,D.rootThirdNat}:Finset ℕ) := by
    rw [← he]
    simp [faceVertices]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  have hB := D.boundary_ge_three
  have hfa : (fs.get D.rootFaceIndex).a = 0 := by omega
  have hfb : (fs.get D.rootFaceIndex).b = D.rootThirdNat := by omega
  have hfc : (fs.get D.rootFaceIndex).c = B-1 := by omega
  cases hrow : fs.get D.rootFaceIndex
  simp_all only [LegalDisk.rootThird]

section OrderedCut
variable {V : Type*} [DecidableEq V]

private def cutSide (xs : List V) (cut : ℕ) (x : V) : Bool :=
  decide (∃ q : Fin xs.length, q.val ≤ cut ∧ xs.get q = x)

private theorem cutSide_get (xs : List V) (hn : xs.Nodup) (cut : ℕ)
    (q : Fin xs.length) : cutSide xs cut (xs.get q) = decide (q.val ≤ cut) := by
  unfold cutSide
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨p,hp,he⟩
    have hpq : p=q := (List.nodup_iff_injective_get.mp hn) he
    exact hpq ▸ hp
  · intro hq
    exact ⟨q,hq,rfl⟩

omit [DecidableEq V] in
private theorem side_constant_on_reachable (G : SimpleGraph V) (side : V → Bool)
    (hs : ∀ x y, G.Adj x y → side x = side y)
    {a b : V} (hab : G.Reachable a b) : side a = side b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => rfl
  | @tail b c hbc hadj ih => exact ih.trans (hs b c hadj)

/-- Removing an edge of an actual no-repeat spanning path separates its
two ends. The explicit Boolean cut also supplies face-split compatibility. -/
private theorem ordered_edge_cut (G : SimpleGraph V) (xs : List V)
    (hn : xs.Nodup)
    (hedges : ∀ x y, G.Adj x y ↔
      s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2)))
    (a b : V) (hab : G.Adj a b) :
    ∃ side : V → Bool, side a ≠ side b ∧
      ∀ x y, (G.deleteEdges {s(a,b)}).Adj x y → side x = side y := by
  obtain ⟨⟨u,v⟩,huv,he⟩ := List.mem_map.mp ((hedges a b).1 hab)
  obtain ⟨k,hk,hku,hkv⟩ := index_of_consecutive_pair xs u v huv
  let p : Fin xs.length := ⟨k,by omega⟩
  let q : Fin xs.length := ⟨k+1,hk⟩
  have hu : xs.get p = u := hku
  have hv : xs.get q = v := hkv
  have hp : cutSide xs k u = true := by
    rw [← hu,cutSide_get xs hn k p]
    simp [p]
  have hq : cutSide xs k v = false := by
    rw [← hv,cutSide_get xs hn k q]
    simp [q]
  have habside : cutSide xs k a ≠ cutSide xs k b := by
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hp,hq]
  refine ⟨cutSide xs k,habside,?_⟩
  intro x y hxy
  rw [SimpleGraph.deleteEdges_adj] at hxy
  obtain ⟨⟨c,d⟩,hcd,hcdeq⟩ := List.mem_map.mp ((hedges x y).1 hxy.1)
  obtain ⟨j,hj,hjc,hjd⟩ := index_of_consecutive_pair xs c d hcd
  have hjne : j ≠ k := by
    intro hjk
    subst j
    have hsame : s(x,y) = s(a,b) := by
      calc
        _ = s(c,d) := hcdeq.symm
        _ = s(u,v) := by rw [hjc.symm.trans hku,hjd.symm.trans hkv]
        _ = _ := he
    exact hxy.2 (by simp [hsame])
  have hleft : cutSide xs k c = decide (j ≤ k) := by
    rw [← hjc]
    exact cutSide_get xs hn k ⟨j,by omega⟩
  have hright : cutSide xs k d = decide (j+1 ≤ k) := by
    rw [← hjd]
    exact cutSide_get xs hn k ⟨j+1,hj⟩
  have hiff : (j ≤ k) ↔ j+1 ≤ k := by omega
  have hsame : cutSide xs k c = cutSide xs k d := by
    rw [hleft,hright]
    exact decide_eq_decide.mpr hiff
  rcases Sym2.eq_iff.mp hcdeq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hsame
  · exact hsame.symm

/-- A single edge deletion in a connected graph creates at most the two
components containing its endpoints; no finite-cardinality assumption is
needed for this reachability formulation. -/
private theorem delete_edge_reaches_either (G : SimpleGraph V) (hc : G.Connected)
    (a b : V) (x : V) :
    (G.deleteEdges {s(a,b)}).Reachable a x ∨
      (G.deleteEdges {s(a,b)}).Reachable b x := by
  have h := hc.preconnected a x
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail x y hxy hadj ih =>
      by_cases he : s(x,y) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr SimpleGraph.Reachable.rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
      · have ha : (G.deleteEdges {s(a,b)}).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hadj,by simpa using he⟩
        exact ih.elim (fun h => Or.inl (h.trans ha.reachable))
          (fun h => Or.inr (h.trans ha.reachable))

end OrderedCut

namespace BoundaryRoot
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

/-- The boundary case creates two different, exhaustive local components.
This includes k=1 or k=B-2: a component is allowed to be a singleton link
vertex, corresponding to the formal empty-edge child disk. -/
theorem deleted_link_two_components :
    let H := (linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}
    ¬ H.Reachable r.leftAtVertex r.rightAtVertex ∧
      ∀ x, H.Reachable r.leftAtVertex x ∨ H.Reachable r.rightAtVertex x := by
  obtain ⟨xs,hn,_,_,_,_,he⟩ := r.ordered_link
  obtain ⟨side,hne,hconstant⟩ := ordered_edge_cut
    (linkGraph (B+I) fs r.vertex) xs hn he
    r.leftAtVertex r.rightAtVertex r.opposite_link_edge
  constructor
  · intro hreach
    exact hne (side_constant_on_reachable _ side hconstant hreach)
  · exact delete_edge_reaches_either _ (D.links_connected r.vertex)
      r.leftAtVertex r.rightAtVertex

theorem deleted_link_side : ∃ side :
    {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} → Bool,
    side r.leftAtVertex ≠ side r.rightAtVertex ∧
      ∀ x y, ((linkGraph (B+I) fs r.vertex).deleteEdges
        {s(r.leftAtVertex,r.rightAtVertex)}).Adj x y → side x = side y := by
  obtain ⟨xs,hn,_,_,_,_,he⟩ := r.ordered_link
  exact ordered_edge_cut _ xs hn he r.leftAtVertex r.rightAtVertex r.opposite_link_edge

theorem unique_root_face (f : Fin fs.length)
    (hf : containsVertex fs f 0 ∧ containsVertex fs f (B-1)) : f = r.face := by
  obtain ⟨k,hk,hunique⟩ := D.root_face_existsUnique
  have hr : containsVertex fs r.face 0 ∧ containsVertex fs r.face (B-1) := by
    exact ⟨r.root_contains_left,r.root_contains_right⟩
  exact (hunique f hf).trans (hunique r.face hr).symm

def extendSide (side : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} → Bool)
    (a : Fin (B+I)) : Bool :=
  if h : siteAdj (B+I) fs r.vertex a then side ⟨a,h⟩ else false

theorem extendSide_neighbor
    (side : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} → Bool)
    (a : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a}) :
    r.extendSide side a.val = side a := by
  simp [extendSide,a.property]

/-- Every surviving face identifies the same side for its two neighbors
at the split vertex. The unique deleted face is the only possible exception. -/
theorem remaining_face_side_equal
    (side : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} → Bool)
    (hs : ∀ x y, ((linkGraph (B+I) fs r.vertex).deleteEdges
        {s(r.leftAtVertex,r.rightAtVertex)}).Adj x y → side x = side y)
    (f : Fin fs.length) (hf : f ≠ r.face) (u w : Fin (B+I))
    (hvu : r.vertex ≠ u) (hvw : r.vertex ≠ w) (huw : u ≠ w)
    (hfv : containsVertex fs f r.vertex.val)
    (hfu : containsVertex fs f u.val) (hfw : containsVertex fs f w.val) :
    r.extendSide side u = r.extendSide side w := by
  let un : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} := ⟨u,hvu,f,hfv,hfu⟩
  let wn : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} := ⟨w,hvw,f,hfv,hfw⟩
  have hadj : (linkGraph (B+I) fs r.vertex).Adj un wn :=
    ⟨fun h => huw (congrArg Subtype.val h),f,hfv,hfu,hfw⟩
  have hnot : s(un,wn) ≠ s(r.leftAtVertex,r.rightAtVertex) := by
    intro he
    apply hf
    apply r.unique_root_face
    rcases Sym2.eq_iff.mp he with ⟨hu,hw⟩ | ⟨hu,hw⟩
    · have hu' := congrArg (fun a => a.val.val) hu
      have hw' := congrArg (fun a => a.val.val) hw
      change u.val=0 at hu'
      change w.val=B-1 at hw'
      exact ⟨hu' ▸ hfu,hw' ▸ hfw⟩
    · have hu' := congrArg (fun a => a.val.val) hu
      have hw' := congrArg (fun a => a.val.val) hw
      change u.val=B-1 at hu'
      change w.val=0 at hw'
      exact ⟨hw' ▸ hfw,hu' ▸ hfu⟩
  have hstep : ((linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}).Adj un wn := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hadj,by simpa using hnot⟩
  simpa only [← r.extendSide_neighbor side un,← r.extendSide_neighbor side wn] using
    hs un wn hstep

theorem remaining_split_compatible
    (side : {a : Fin (B+I) // siteAdj (B+I) fs r.vertex a} → Bool)
    (hs : ∀ x y, ((linkGraph (B+I) fs r.vertex).deleteEdges
        {s(r.leftAtVertex,r.rightAtVertex)}).Adj x y → side x = side y)
    (f : Fin fs.length) (hf : f ≠ r.face) :
    (D.triangle f).SplitCompatible r.vertex (r.extendSide side) := by
  have ht := D.triangle_valid f
  have ha : containsVertex fs f (D.triangle f).a.val := by
    rw [← D.triangle_mem]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : containsVertex fs f (D.triangle f).b.val := by
    rw [← D.triangle_mem]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hc : containsVertex fs f (D.triangle f).c.val := by
    rw [← D.triangle_mem]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  refine ⟨?_,?_,?_⟩
  · intro hv
    apply r.remaining_face_side_equal side hs f hf
      (D.triangle f).b (D.triangle f).c
    · simpa only [← hv] using ht.1.ne
    · simpa only [← hv] using ht.2.2.ne.symm
    · exact ht.2.1.ne
    · simpa only [hv] using ha
    · exact hb
    · exact hc
  · intro hv
    apply r.remaining_face_side_equal side hs f hf
      (D.triangle f).c (D.triangle f).a
    · simpa only [← hv] using ht.2.1.ne
    · simpa only [← hv] using ht.1.ne.symm
    · exact ht.2.2.ne
    · simpa only [hv] using hb
    · exact hc
    · exact ha
  · intro hv
    apply r.remaining_face_side_equal side hs f hf
      (D.triangle f).a (D.triangle f).b
    · simpa only [← hv] using ht.2.2.ne
    · simpa only [← hv] using ht.2.1.ne.symm
    · exact ht.1.ne
    · simpa only [hv] using hc
    · exact ha
    · exact hb

/-- Deleting the old boundary edge removes no edge of a surviving face. -/
theorem remaining_triangle_valid (f : Fin fs.length) (hf : f ≠ r.face) :
    (D.triangle f).Valid ((siteGraph (B+I) fs).deleteEdges {s(D.rootLeft,D.rootRight)}) := by
  apply ((D.triangle f).valid_iff_edges_subset _).mpr
  intro e he
  have hG := ((D.triangle f).valid_iff_edges_subset _).mp (D.triangle_valid f) e he
  have hnot : e ≠ s(D.rootLeft,D.rootRight) := by
    intro hroot
    apply hf
    apply r.unique_root_face
    rw [hroot] at he
    have hl := (D.triangle f).edge_endpoint_mem he (by simp : D.rootLeft ∈ s(D.rootLeft,D.rootRight))
    have hr := (D.triangle f).edge_endpoint_mem he (by simp : D.rootRight ∈ s(D.rootLeft,D.rootRight))
    exact ⟨(D.triangle_mem f D.rootLeft).1 hl,(D.triangle_mem f D.rootRight).1 hr⟩
  simpa only [SimpleGraph.edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff] using
    And.intro hG hnot

/-- Actual nontrivial split data, with all surviving face and edge IDs
retained. The two final child `LegalDisk` records are not asserted here. -/
theorem exists_compatible_site_split : ∃ side : Fin (B+I) → Bool,
    side D.rootLeft ≠ side D.rootRight ∧
    ∀ f : Fin fs.length, f ≠ r.face →
      (D.triangle f).Valid ((siteGraph (B+I) fs).deleteEdges {s(D.rootLeft,D.rootRight)}) ∧
      (D.triangle f).SplitCompatible r.vertex side := by
  obtain ⟨side,hne,hs⟩ := r.deleted_link_side
  refine ⟨r.extendSide side,?_,?_⟩
  · change r.extendSide side r.leftAtVertex.val ≠
      r.extendSide side r.rightAtVertex.val
    rw [r.extendSide_neighbor side r.leftAtVertex,
      r.extendSide_neighbor side r.rightAtVertex]
    exact hne
  · intro f hf
    exact ⟨r.remaining_triangle_valid f hf,r.remaining_split_compatible side hs f hf⟩

/-- Keep all original vertices and only erase the old root boundary edge. -/
def erasedSkeleton (_r : BoundaryRoot D) : SimpleGraph (Fin (B+I)) :=
  (siteGraph (B+I) fs).deleteEdges {s(D.rootLeft,D.rootRight)}

def remainingFaces : Finset (Fin fs.length) := Finset.univ.erase r.face

theorem mem_remainingFaces (f : Fin fs.length) : f ∈ r.remainingFaces ↔ f ≠ r.face := by
  simp [remainingFaces]

theorem remaining_faces_card : r.remainingFaces.card+1=fs.length := by
  simpa [remainingFaces] using Finset.card_erase_add_one
    (Finset.mem_univ r.face : r.face ∈ (Finset.univ : Finset (Fin fs.length)))

theorem erasedSkeleton_edge_card :
    Nat.card r.erasedSkeleton.edgeSet+1 = Nat.card (siteGraph (B+I) fs).edgeSet := by
  have hroot : s(D.rootLeft,D.rootRight) ∈ (siteGraph (B+I) fs).edgeSet := by
    exact ⟨D.root_endpoints_ne,r.face,r.root_contains_left,r.root_contains_right⟩
  simp only [Nat.card_coe_set_eq,erasedSkeleton,SimpleGraph.edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one hroot

theorem remaining_euler : (B+I)+r.remainingFaces.card =
    Nat.card r.erasedSkeleton.edgeSet+1 := by
  have h₀ := D.site_euler
  have h₁ := r.remaining_faces_card
  have h₂ := r.erasedSkeleton_edge_card
  omega

theorem erasedSkeleton_connected : r.erasedSkeleton.Connected := by
  have ha : (siteGraph (B+I) fs).Adj D.rootLeft r.vertex :=
    (show (siteGraph (B+I) fs).Adj r.vertex D.rootLeft from r.leftAtVertex.property).symm
  have hb : (siteGraph (B+I) fs).Adj r.vertex D.rootRight := r.rightAtVertex.property
  have hna : s(D.rootLeft,r.vertex) ≠ s(D.rootLeft,D.rootRight) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,_⟩
    · exact r.vertex_ne_right h
    · exact D.root_endpoints_ne h
  have hnb : s(r.vertex,D.rootRight) ≠ s(D.rootLeft,D.rootRight) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨h,_⟩ | ⟨_,h⟩
    · exact r.vertex_ne_left h
    · exact D.root_endpoints_ne h.symm
  have ha' : r.erasedSkeleton.Adj D.rootLeft r.vertex := by
    rw [erasedSkeleton,SimpleGraph.deleteEdges_adj]
    exact ⟨ha,by simpa using hna⟩
  have hb' : r.erasedSkeleton.Adj r.vertex D.rootRight := by
    rw [erasedSkeleton,SimpleGraph.deleteEdges_adj]
    exact ⟨hb,by simpa using hnb⟩
  have hnbridge : ¬ (siteGraph (B+I) fs).IsBridge s(D.rootLeft,D.rootRight) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact ha'.reachable.trans hb'.reachable
  exact D.site_connected.preconnected.connected_deleteEdges_of_not_isBridge hnbridge

/-- Euler forces the actual compatible two-copy complex to be disconnected.
This is a global separation result, not an assumption drawn from a planar
picture or a local link cut. -/
theorem compatible_split_disconnected (side : Fin (B+I) → Bool)
    (hc : ∀ f ∈ r.remainingFaces, (D.triangle f).SplitCompatible r.vertex side) :
    ¬ (DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.splitGraph r.erasedSkeleton r.vertex side).Connected := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.no_connected_two_way_split D.triangle r.remainingFaces
    r.erasedSkeleton r.vertex side
  · intro f hf
    exact r.remaining_triangle_valid f ((r.mem_remainingFaces f).1 hf)
  · exact hc
  · intro s hs hne
    exact D.faces_have_free_edge s hne
  · simpa using r.remaining_euler

/-- The right component of the deleted link fixes the Boolean convention:
root-left is false and root-right is true. -/
def localSide (a : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u}) : Bool :=
  decide (((linkGraph (B+I) fs r.vertex).deleteEdges
    {s(r.leftAtVertex,r.rightAtVertex)}).Reachable r.rightAtVertex a)

theorem localSide_left : r.localSide r.leftAtVertex = false := by
  have hn : ¬ ((linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}).Reachable r.rightAtVertex r.leftAtVertex :=
    fun h => r.deleted_link_two_components.1 h.symm
  simp [localSide,hn]

theorem localSide_right : r.localSide r.rightAtVertex = true := by simp [localSide]

theorem localSide_constant (a b : {u : Fin (B+I) // siteAdj (B+I) fs r.vertex u})
    (hab : ((linkGraph (B+I) fs r.vertex).deleteEdges
      {s(r.leftAtVertex,r.rightAtVertex)}).Adj a b) : r.localSide a=r.localSide b := by
  apply decide_eq_decide.mpr
  exact ⟨fun h => h.trans hab.reachable,fun h => h.trans hab.symm.reachable⟩

def splitSide : Fin (B+I) → Bool := r.extendSide r.localSide

theorem splitSide_left : r.splitSide D.rootLeft = false := by
  exact (r.extendSide_neighbor r.localSide r.leftAtVertex).trans r.localSide_left

theorem splitSide_right : r.splitSide D.rootRight = true := by
  exact (r.extendSide_neighbor r.localSide r.rightAtVertex).trans r.localSide_right

def splitSkeleton : SimpleGraph (Fin (B+I) ⊕ Unit) :=
  DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.splitGraph r.erasedSkeleton r.vertex r.splitSide

theorem split_compatible (f : Fin fs.length) (hf : f ≠ r.face) :
    (D.triangle f).SplitCompatible r.vertex r.splitSide :=
  r.remaining_split_compatible r.localSide r.localSide_constant f hf

theorem split_valid (f : Fin fs.length) (hf : f ≠ r.face) :
    ((D.triangle f).split r.vertex r.splitSide).Valid r.splitSkeleton :=
  (D.triangle f).split_valid r.erasedSkeleton r.vertex r.splitSide
    (r.remaining_triangle_valid f hf) (r.split_compatible f hf)

theorem split_disconnected : ¬ r.splitSkeleton.Connected := by
  apply r.compatible_split_disconnected
  intro f hf
  exact r.split_compatible f ((r.mem_remainingFaces f).1 hf)

end BoundaryRoot

section SplitConnectivity
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
variable {V : Type*} [DecidableEq V]

private theorem split_adj (G : SimpleGraph V) (v : V) (side : V → Bool)
    (x y : V) (hxy : G.Adj x y) :
    (splitGraph G v side).Adj (splitEnd v side x y) (splitEnd v side y x) := by
  change s(splitEnd v side x y,splitEnd v side y x) ∈ (splitGraph G v side).edgeSet
  rw [splitGraph_edgeSet]
  exact ⟨s(x,y),hxy,rfl⟩

/-- Splitting one vertex of a connected graph creates at most the two
components containing its two copies. This is independent of planarity. -/
private theorem split_reaches_copy (G : SimpleGraph V) (hG : G.Connected)
    (v : V) (side : V → Bool) (x : V ⊕ Unit) :
    (splitGraph G v side).Reachable (Sum.inl v) x ∨
      (splitGraph G v side).Reachable (Sum.inr ()) x := by
  cases x with
  | inr u => cases u; exact Or.inr SimpleGraph.Reachable.rfl
  | inl x =>
    have hpath := hG.preconnected v x
    rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
    induction hpath with
    | refl => exact Or.inl SimpleGraph.Reachable.rfl
    | @tail a b hp hab ih =>
      by_cases hb : b=v
      · subst b
        exact Or.inl SimpleGraph.Reachable.rfl
      · by_cases ha : a=v
        · subst a
          have hed := split_adj G v side v b hab
          by_cases hs : side b=true
          · have h : (splitGraph G v side).Adj (Sum.inr ()) (Sum.inl b) := by
              simpa [splitEnd,hb,hs] using hed
            exact Or.inr h.reachable
          · have h : (splitGraph G v side).Adj (Sum.inl v) (Sum.inl b) := by
              simpa [splitEnd,hb,hs] using hed
            exact Or.inl h.reachable
        · have h : (splitGraph G v side).Adj (Sum.inl a) (Sum.inl b) := by
            simpa [splitEnd,ha,hb] using split_adj G v side a b hab
          exact ih.elim (fun hr => Or.inl (hr.trans h.reachable))
            (fun hr => Or.inr (hr.trans h.reachable))

end SplitConnectivity

namespace BoundaryRoot
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

theorem split_left_root_edge :
    r.splitSkeleton.Adj (Sum.inl D.rootLeft) (Sum.inl r.vertex) := by
  have hG : r.erasedSkeleton.Adj D.rootLeft r.vertex := by
    rw [erasedSkeleton,SimpleGraph.deleteEdges_adj]
    refine ⟨(show (siteGraph (B+I) fs).Adj r.vertex D.rootLeft from
      r.leftAtVertex.property).symm,?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨_,h⟩ | ⟨h,_⟩
    · exact r.vertex_ne_right h
    · exact D.root_endpoints_ne h
  have h := split_adj r.erasedSkeleton r.vertex r.splitSide D.rootLeft r.vertex hG
  simpa [splitSkeleton,splitEnd,r.vertex_ne_left.symm,r.splitSide_left] using h

theorem split_right_root_edge :
    r.splitSkeleton.Adj (Sum.inr ()) (Sum.inl D.rootRight) := by
  have hG : r.erasedSkeleton.Adj r.vertex D.rootRight := by
    rw [erasedSkeleton,SimpleGraph.deleteEdges_adj]
    refine ⟨r.rightAtVertex.property,?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨h,_⟩ | ⟨_,h⟩
    · exact r.vertex_ne_left h
    · exact D.root_endpoints_ne h.symm
  have h := split_adj r.erasedSkeleton r.vertex r.splitSide r.vertex D.rootRight hG
  simpa [splitSkeleton,splitEnd,r.vertex_ne_right.symm,r.splitSide_right] using h

/-- Exactly two global components, containing the two respective endpoints
of the deleted root boundary edge. -/
theorem split_two_components :
    ¬ r.splitSkeleton.Reachable (Sum.inl D.rootLeft) (Sum.inl D.rootRight) ∧
    ∀ x, r.splitSkeleton.Reachable (Sum.inl D.rootLeft) x ∨
      r.splitSkeleton.Reachable (Sum.inl D.rootRight) x := by
  have hex : ∀ x, r.splitSkeleton.Reachable (Sum.inl D.rootLeft) x ∨
      r.splitSkeleton.Reachable (Sum.inl D.rootRight) x := by
    intro x
    rcases split_reaches_copy r.erasedSkeleton r.erasedSkeleton_connected
        r.vertex r.splitSide x with hx | hx
    · exact Or.inl (r.split_left_root_edge.reachable.trans hx)
    · exact Or.inr (r.split_right_root_edge.symm.reachable.trans hx)
  refine ⟨?_,hex⟩
  intro hboth
  apply r.split_disconnected
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨Sum.inl D.rootLeft,?_⟩
  intro x
  exact (hex x).elim id (fun h => hboth.trans h)

/-- Component membership assigns every surviving vertex and every face to
an actual side; it is not an arbitrary label partition. -/
def componentSide (x : Fin (B+I) ⊕ Unit) : Bool :=
  decide (r.splitSkeleton.Reachable (Sum.inl D.rootRight) x)

theorem componentSide_left : r.componentSide (Sum.inl D.rootLeft)=false := by
  have hn : ¬ r.splitSkeleton.Reachable (Sum.inl D.rootRight) (Sum.inl D.rootLeft) :=
    fun h => r.split_two_components.1 h.symm
  simp [componentSide,hn]

theorem componentSide_right : r.componentSide (Sum.inl D.rootRight)=true := by
  simp [componentSide]

theorem componentSide_constant {x y : Fin (B+I) ⊕ Unit}
    (hxy : r.splitSkeleton.Reachable x y) : r.componentSide x=r.componentSide y := by
  apply decide_eq_decide.mpr
  exact ⟨fun h => h.trans hxy,fun h => h.trans hxy.symm⟩

theorem componentSide_reachable_iff (x y : Fin (B+I) ⊕ Unit) :
    r.componentSide x=r.componentSide y ↔ r.splitSkeleton.Reachable x y := by
  constructor
  · intro he
    by_cases hx : r.splitSkeleton.Reachable (Sum.inl D.rootRight) x
    · have hy : r.splitSkeleton.Reachable (Sum.inl D.rootRight) y := by
        have hb : r.componentSide y=true := by rw [← he]; simp [componentSide,hx]
        simpa [componentSide] using hb
      exact hx.symm.trans hy
    · have hy : ¬ r.splitSkeleton.Reachable (Sum.inl D.rootRight) y := by
        intro hy
        have hb : r.componentSide x=true := by rw [he]; simp [componentSide,hy]
        exact hx (by simpa [componentSide] using hb)
      have hx' := (r.split_two_components.2 x).resolve_right hx
      have hy' := (r.split_two_components.2 y).resolve_right hy
      exact hx'.symm.trans hy'
  · exact r.componentSide_constant

def faceSide (f : Fin fs.length) : Bool :=
  r.componentSide ((D.triangle f).split r.vertex r.splitSide).a

theorem split_face_side (f : Fin fs.length) (hf : f ≠ r.face)
    (x : Fin (B+I) ⊕ Unit)
    (hx : x ∈ ((D.triangle f).split r.vertex r.splitSide).vertices) :
    r.componentSide x=r.faceSide f := by
  have hr := ((D.triangle f).split r.vertex r.splitSide).vertex_reachable
    r.splitSkeleton (r.split_valid f hf) hx
  exact (r.componentSide_constant hr).symm

def facePartition (side : Bool) : Finset (Fin fs.length) :=
  r.remainingFaces.filter (fun f => r.faceSide f=side)

theorem mem_facePartition (side : Bool) (f : Fin fs.length) :
    f ∈ r.facePartition side ↔ f ≠ r.face ∧ r.faceSide f=side := by
  simp [facePartition,r.mem_remainingFaces]

theorem facePartition_disjoint : Disjoint (r.facePartition false) (r.facePartition true) := by
  apply Finset.disjoint_left.mpr
  intro f hf hg
  have hf' := (r.mem_facePartition false f).1 hf
  have hg' := (r.mem_facePartition true f).1 hg
  simp_all

theorem facePartition_union : r.facePartition false ∪ r.facePartition true = r.remainingFaces := by
  ext f
  simp only [Finset.mem_union,r.mem_facePartition,r.mem_remainingFaces]
  cases r.faceSide f <;> simp

theorem original_face_partition :
    insert r.face (r.facePartition false ∪ r.facePartition true) = Finset.univ := by
  rw [r.facePartition_union,remainingFaces]
  exact Finset.insert_erase (Finset.mem_univ _)

def interiorPartition : Finset (Fin I) := Finset.univ.filter
  (fun i => r.componentSide (Sum.inl ⟨B+i.val,by omega⟩)=false)

end BoundaryRoot

end
end DiskCovering.N12.Lower.Classification
