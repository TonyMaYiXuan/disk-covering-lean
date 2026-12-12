module

public import DiskCovering.N12.Lower.Classification.BoundaryRoot

@[expose] public section

/-! The two actual components after deleting a boundary-third root face.
The component graphs, face families, and all edge IDs are retained, so the
Euler identities below are consequences of the original legal disk. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

private def boolFibersEquiv {V : Type*} (f : V → Bool) :
    ({x : V // f x=false} ⊕ {x : V // f x=true}) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if h : f x=false then Sum.inl ⟨x,h⟩ else
    Sum.inr ⟨x,by cases hf : f x <;> simp_all⟩
  left_inv x := by
    cases x with
    | inl x => simp [x.property]
    | inr x => simp [x.property]
  right_inv x := by dsimp only; split_ifs <;> rfl

private theorem bool_fibers_card {V : Type*} [Fintype V] (f : V → Bool) :
    Fintype.card {x : V // f x=false} + Fintype.card {x : V // f x=true} =
      Fintype.card V := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (boolFibersEquiv f)

private theorem reachable_induce_color {V : Type*} (G : SimpleGraph V) (color : V → Bool)
    (hc : ∀ x y, G.Adj x y → color x=color y) (s : Bool)
    {x y : V} (hxy : G.Reachable x y) (hx : color x=s) (hy : color y=s) :
    (G.induce {x | color x=s}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  revert hy
  induction hxy with
  | refl =>
    intro hy
    exact SimpleGraph.Reachable.rfl
  | @tail a b hab hadj ih =>
    intro hy
    have ha : color a=s := (hc a b hadj).trans hy
    exact (ih ha).trans (show (G.induce {x | color x=s}).Adj ⟨a,ha⟩ ⟨b,hy⟩ from hadj).reachable

namespace BoundaryRoot
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

abbrev SideVertex (side : Bool) := {x : Fin (B+I) ⊕ Unit // r.componentSide x=side}
abbrev SideFace (side : Bool) := {f : Fin fs.length // f ∈ r.facePartition side}

def sideGraph (side : Bool) : SimpleGraph (r.SideVertex side) :=
  r.splitSkeleton.induce {x | r.componentSide x=side}

def sideTriangle (side : Bool) (f : r.SideFace side) : Triangle (r.SideVertex side) :=
  let t := (D.triangle f.val).split r.vertex r.splitSide
  let hf := (r.mem_facePartition side f.val).1 f.property
  ⟨⟨t.a,hf.2⟩,
    ⟨t.b,(r.split_face_side f.val hf.1 t.b (by simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])).trans hf.2⟩,
    ⟨t.c,(r.split_face_side f.val hf.1 t.c (by simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])).trans hf.2⟩⟩

theorem sideTriangle_valid (side : Bool) (f : r.SideFace side) :
    (r.sideTriangle side f).Valid (r.sideGraph side) :=
  r.split_valid f.val ((r.mem_facePartition side f.val).1 f.property).1

theorem sideTriangle_edges_image (side : Bool) (f : r.SideFace side) :
    (r.sideTriangle side f).edges.image (Sym2.map Subtype.val) =
      ((D.triangle f.val).split r.vertex r.splitSide).edges := by
  simp [sideTriangle,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges]

theorem sideTriangle_vertices_image (side : Bool) (f : r.SideFace side) :
    (r.sideTriangle side f).vertices.image Subtype.val =
      ((D.triangle f.val).split r.vertex r.splitSide).vertices := by
  simp [sideTriangle,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]

theorem sideGraph_connected (side : Bool) : (r.sideGraph side).Connected := by
  let a : r.SideVertex side := match side with
    | false => ⟨Sum.inl D.rootLeft,r.componentSide_left⟩
    | true => ⟨Sum.inl D.rootRight,r.componentSide_right⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨a,?_⟩
  intro x
  have hr := (r.componentSide_reachable_iff a.val x.val).1 (a.property.trans x.property.symm)
  exact reachable_induce_color r.splitSkeleton r.componentSide
    (fun x y h => r.componentSide_constant h.reachable) side hr a.property x.property

/-- Forgetting the component subtype is injective even on unordered edges. -/
theorem sideEdgeMap_injective (side : Bool) :
    Function.Injective (Sym2.map (Subtype.val : r.SideVertex side → Fin (B+I) ⊕ Unit)) := by
  intro e d hed
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := d
  change s(a.val,b.val)=s(c.val,d.val) at hed
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp hed with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨Subtype.ext ha,Subtype.ext hb⟩
  · exact Or.inr ⟨Subtype.ext ha,Subtype.ext hb⟩

/-- Every subfamily of either component inherits the original free edge.
No endpoint or face is identified in this transportation. -/
theorem side_faces_free (side : Bool) (s : Finset (r.SideFace side)) (hs : s.Nonempty) :
    ∃ e, (s.filter (fun f => e ∈ (r.sideTriangle side f).edges)).card=1 := by
  classical
  let old : Finset (Fin fs.length) := s.image Subtype.val
  have hold : old.Nonempty := hs.image Subtype.val
  obtain ⟨d,hd⟩ := D.faces_have_free_edge old hold
  obtain ⟨f,hf,huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hd
  have hfold : f ∈ old := (Finset.mem_filter.mp hf).1
  obtain ⟨j,hj,hjf⟩ := Finset.mem_image.mp hfold
  subst f
  have hdj : d ∈ (D.triangle j.val).edges := (Finset.mem_filter.mp hf).2
  have hds : splitEdge r.vertex r.splitSide d ∈
      ((D.triangle j.val).split r.vertex r.splitSide).edges := by
    rw [(D.triangle j.val).split_edges r.erasedSkeleton r.vertex r.splitSide
      (r.remaining_triangle_valid j.val ((r.mem_facePartition side j.val).1 j.property).1)
      (r.split_compatible j.val ((r.mem_facePartition side j.val).1 j.property).1)]
    exact Finset.mem_image_of_mem _ hdj
  rw [← r.sideTriangle_edges_image side j] at hds
  obtain ⟨e,hej,he⟩ := Finset.mem_image.mp hds
  refine ⟨e,?_⟩
  have heq : s.filter (fun f => e ∈ (r.sideTriangle side f).edges) = {j} := by
    ext k
    constructor
    · intro hk
      have hks := (Finset.mem_filter.mp hk).1
      have hke := (Finset.mem_filter.mp hk).2
      have hmap : splitEdge r.vertex r.splitSide d ∈
          ((D.triangle k.val).split r.vertex r.splitSide).edges := by
        rw [← r.sideTriangle_edges_image side k,← he]
        exact Finset.mem_image_of_mem _ hke
      rw [(D.triangle k.val).split_edges r.erasedSkeleton r.vertex r.splitSide
        (r.remaining_triangle_valid k.val ((r.mem_facePartition side k.val).1 k.property).1)
        (r.split_compatible k.val ((r.mem_facePartition side k.val).1 k.property).1)] at hmap
      obtain ⟨d',hd',hdd⟩ := Finset.mem_image.mp hmap
      have hd'eq : d'=d := (splitEdge_injective r.vertex r.splitSide) hdd
      have hko : k.val ∈ old.filter (fun f => d ∈ (D.triangle f).edges) := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hks,hd'eq ▸ hd'⟩
      have hkj : k=j := Subtype.ext (huniq k.val hko)
      simp [hkj]
    · intro hk
      have hkj : k=j := by simpa using hk
      subst k
      exact Finset.mem_filter.mpr ⟨hj,hej⟩
  rw [heq]
  simp

theorem side_euler_bound (side : Bool) :
    Fintype.card (r.SideVertex side) + Fintype.card (r.SideFace side) ≤
      Nat.card (r.sideGraph side).edgeSet+1 := by
  simpa using free_triangle_euler_bound (r.sideTriangle side) Finset.univ
    (fun s _ hs => r.side_faces_free side s hs) (r.sideGraph side)
    (r.sideGraph_connected side) (fun f _ => r.sideTriangle_valid side f)

/-- The two vertex subtypes partition every original site and the one new
copy of the split boundary vertex. -/
theorem side_vertices_card_sum :
    Fintype.card (r.SideVertex false)+Fintype.card (r.SideVertex true) = B+I+1 := by
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit] using
    bool_fibers_card r.componentSide

theorem side_faces_card_sum :
    Fintype.card (r.SideFace false)+Fintype.card (r.SideFace true)+1 = fs.length := by
  have hc := Finset.card_union_of_disjoint r.facePartition_disjoint
  rw [r.facePartition_union] at hc
  have hf := r.remaining_faces_card
  have hfalse : Fintype.card (r.SideFace false)=(r.facePartition false).card := by
    exact Fintype.card_coe _
  have htrue : Fintype.card (r.SideFace true)=(r.facePartition true).card := by
    exact Fintype.card_coe _
  omega

/-- An edge has one component color, since its endpoints are adjacent. -/
def edgeSide (e : r.splitSkeleton.edgeSet) : Bool := r.componentSide e.val.out.1

theorem edgeSide_endpoint (e : r.splitSkeleton.edgeSet) (x : Fin (B+I) ⊕ Unit)
    (hx : x ∈ e.val) : r.componentSide x=r.edgeSide e := by
  rcases e with ⟨e,he⟩
  obtain ⟨a,b⟩ := e
  have hab : r.componentSide a=r.componentSide b :=
    r.componentSide_constant (show r.splitSkeleton.Adj a b from he).reachable
  have hout := Sym2.out_fst_mem s(a,b)
  simp only [Sym2.mem_iff] at hx hout
  dsimp [edgeSide]
  rcases hx with rfl | rfl <;> rcases hout with hout | hout <;> simp_all

def sideEdgeMap (side : Bool) : (r.sideGraph side).edgeSet →
    {e : r.splitSkeleton.edgeSet // r.edgeSide e=side} := fun e => by
  let q : Sym2 (Fin (B+I) ⊕ Unit) := Sym2.map Subtype.val e.val
  have hq : q ∈ r.splitSkeleton.edgeSet := by
    rcases e with ⟨e,he⟩
    obtain ⟨a,b⟩ := e
    exact he
  refine ⟨⟨q,hq⟩,?_⟩
  rcases e with ⟨e,he⟩
  obtain ⟨a,b⟩ := e
  have ha := r.edgeSide_endpoint ⟨q,hq⟩ a.val (by simp [q])
  exact ha.symm.trans a.property

theorem sideEdgeMap_bijective (side : Bool) : Function.Bijective (r.sideEdgeMap side) := by
  constructor
  · intro e d hed
    apply Subtype.ext
    apply r.sideEdgeMap_injective side
    exact congrArg (fun x => x.val.val) hed
  · intro e
    rcases e with ⟨⟨e,he⟩,hs⟩
    obtain ⟨a,b⟩ := e
    have ha : r.componentSide a=side :=
      (r.edgeSide_endpoint ⟨s(a,b),he⟩ a (by simp)).trans hs
    have hb : r.componentSide b=side :=
      (r.edgeSide_endpoint ⟨s(a,b),he⟩ b (by simp)).trans hs
    let d : (r.sideGraph side).edgeSet := ⟨s(⟨a,ha⟩,⟨b,hb⟩),he⟩
    exact ⟨d,by apply Subtype.ext; apply Subtype.ext; rfl⟩

def sideEdgeEquiv (side : Bool) : (r.sideGraph side).edgeSet ≃
    {e : r.splitSkeleton.edgeSet // r.edgeSide e=side} :=
  Equiv.ofBijective (r.sideEdgeMap side) (r.sideEdgeMap_bijective side)

theorem side_edges_card_sum :
    Nat.card (r.sideGraph false).edgeSet+Nat.card (r.sideGraph true).edgeSet =
      Nat.card r.erasedSkeleton.edgeSet := by
  rw [Nat.card_congr (r.sideEdgeEquiv false),Nat.card_congr (r.sideEdgeEquiv true)]
  have hc := bool_fibers_card r.edgeSide
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hc
  rw [show Nat.card r.splitSkeleton.edgeSet=Nat.card r.erasedSkeleton.edgeSet from
    splitGraph_edge_card r.erasedSkeleton r.vertex r.splitSide] at hc
  exact hc

/-- The two lower Euler bounds add to equality, so each actual component
has Euler characteristic one independently. -/
theorem side_euler (side : Bool) :
    Fintype.card (r.SideVertex side)+Fintype.card (r.SideFace side) =
      Nat.card (r.sideGraph side).edgeSet+1 := by
  have hl := r.side_euler_bound false
  have hr := r.side_euler_bound true
  have hv := r.side_vertices_card_sum
  have hf := r.side_faces_card_sum
  have he := r.side_edges_card_sum
  have h₀ := r.remaining_euler
  have h₁ := r.remaining_faces_card
  cases side <;> omega

end BoundaryRoot
end
end DiskCovering.N12.Lower.Classification
