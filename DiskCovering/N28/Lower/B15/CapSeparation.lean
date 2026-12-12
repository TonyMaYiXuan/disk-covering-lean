module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
public import DiskCovering.N28.Lower.B15.OriginalCaps
public import DiskCovering.Geometry.CentralPatch.CentralPatchFacePropagation

@[expose] public section

namespace DiskCovering.N28.Lower.B15.CapSeparation
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Minimality.TwoSideCapacity Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N28.Lower.B15.CapFaces DiskCovering.N28.Lower.B15.CapContour
open scoped Classical BigOperators
noncomputable section

/-- Across an original edge that does not occur in the oriented boundary,
the two original incident faces have the same membership. -/
theorem no_jump {n : ℕ} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    (F : Finset (VoronoiFace d)) {x y : Fin n} (ne : x≠y)
    (away : (x,y)∉boundaryEdges F sides) (away' : (y,x)∉boundaryEdges F sides)
    {f g : VoronoiFace d} (xf : x∈f.val) (yf : y∈f.val) (xg : x∈g.val) (yg : y∈g.val) :
    f∈F → g∈F := by
  intro inside
  have orient (l : VoronoiFace d) (xl : x∈l.val) (yl : y∈l.val) :
      (x,y)∈sides l ∨ (y,x)∈sides l :=
    (directed_or_swap_iff _ _ (positiveTriangle_valid hn l) x y).mpr
      ⟨ne,by simpa only [positiveTriangle_vertices] using xl,
        by simpa only [positiveTriangle_vertices] using yl⟩
  have one {u v : Fin n} (edge : (u,v)∈sides f)
      (reverse : (v,u)∈sides g) (unmarked : (u,v)∉boundaryEdges F sides) : g∈F := by
    have exist : (v,u)∈allEdges F sides := by
      by_contra h
      exact unmarked (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,inside,edge⟩,h⟩)
    obtain ⟨l,hl,hle⟩ := Finset.mem_biUnion.mp exist
    exact directed_edge_unique hn l g (v,u) hle reverse ▸ hl
  rcases orient f xf yf with h|h <;> rcases orient g xg yg with k|k
  · exact directed_edge_unique hn f g (x,y) h k ▸ inside
  · exact one h k away
  · exact one h k away'
  · exact directed_edge_unique hn f g (y,x) h k ▸ inside

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {h15 : C.count=15} {a : Fin 15} {r : DiskCovering.N28.Lower.B15.CapPrices.Row} {x : Fin 28}

private theorem boundary_outer (small : r.val<3) {u v : Fin 28}
    (uv : (u,v)∈boundary h15 a r x x) : u∈unitBoundaryCells d ∨ v∈unitBoundaryCells d := by
  have outer (i : Fin 15) : ow h15 a i∈unitBoundaryCells d := C.owner_boundary _
  rcases Finset.mem_union.mp uv with rimside|spoke
  · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp rimside
    have e : ow h15 a j = u := congrArg Prod.fst eq
    exact Or.inl (e ▸ outer j)
  · simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at spoke
    rcases spoke with e|e
    · exact Or.inl (e.1.symm ▸ outer _)
    · exact Or.inr (e.2.symm ▸ outer _)

/-- A physical two-edge short cap lies entirely on the exterior side of
the central triangulation. No interior face of the central block can occur
in its filling, even when the block is not saturated. -/
theorem off_block (small : r.val<3) (F : Finset (VoronoiFace d))
    (bd : boundaryEdges F sides=boundary h15 a r x x) (cap : F.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r)
    (f : VoronoiFace d) (hf : f.val⊆originalBlock A.root) : f∉F := by
  let Q := originalBlock A.root
  have hi {i : Fin 28} (h : i∈Q) : i∉unitBoundaryCells d := mem_interiorSites.mp (originalBlock_subset A.root h)
  have skip {u v : Fin 28} (hu : u∈Q) (hv : v∈Q) : (u,v)∉boundaryEdges F sides := by
    rw [bd]
    exact fun edge => (boundary_outer small edge).elim (hi hu) (hi hv)
  intro inf
  have pair : ∀ g : VoronoiFace d,g.val⊆Q → ∀ l : VoronoiFace d,l.val⊆Q →
      ∀ u v : Fin 28,u≠v → u∈g.val → v∈g.val → u∈l.val → v∈l.val → g∈F → l∈F := by
    intro g hg l _ u v ne ug vg ul vl
    exact no_jump A.diagram.normalized F ne (skip (hg ug) (hg vg)) (skip (hg vg) (hg ug)) ug vg ul vl
  have allin (g : VoronoiFace d) (hg : g.val⊆Q) : g∈F :=
    Geometry.CentralPatch.CentralPatchFacePropagation.all_faces A.diagram.normalized A.root A.rootDeep A.deep
      (by have := A.ten; omega) (·∈F) pair f g hf hg inf
  have sub : Geometry.CentralPatch.CentralPatchEuler.faceSets d Q⊆F.image Subtype.val := by
    intro t ht
    obtain ⟨ht,hQ⟩ := Finset.mem_filter.mp ht
    let g : VoronoiFace d := ⟨t,ht⟩
    exact Finset.mem_image.mpr ⟨g,allin g hQ,rfl⟩
  have fit := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at fit
  have tiny := (show ∀ q : DiskCovering.N28.Lower.B15.CapPrices.Row,q.val<3 → 39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount q≤6 by decide) r small
  have faces := A.faces
  have deep := A.root_off_rim
  have ten := A.ten
  change (Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card+A.rim.size+2=2*Q.card at faces
  change A.rim.size<Q.card at deep
  change 10≤Q.card at ten
  omega

theorem off_shell_edge (small : r.val<3) (F : Finset (VoronoiFace d))
    (bd : boundaryEdges F sides=boundary h15 a r x x) (cap : F.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r)
    (i : Fin A.rim.size) : A.rim.outsideFace i∉F := by
  let u := A.rim.vertex i
  let v := A.rim.vertex (finRotate A.rim.size i)
  have hO (j) : A.rim.vertex j∉unitBoundaryCells d :=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem j)).1)
  have closed : (u,v)∉boundaryEdges F sides := by
    rw [bd]; exact fun e => (boundary_outer small e).elim (hO i) (hO _)
  have rev : (v,u)∉boundaryEdges F sides := by
    rw [bd]; exact fun e => (boundary_outer small e).elim (hO _) (hO i)
  obtain ⟨_,_,iu,iv,ne,_,_,_⟩ := directed_edge_owners A.diagram.normalized _ (A.rim.inside_edge i)
  obtain ⟨_,_,ov,ou,_,_,_,_⟩ := directed_edge_owners A.diagram.normalized _ (A.rim.outside_edge i)
  exact fun h => off_block A small F bd cap _ (A.rim.inside_subset i)
    (no_jump A.diagram.normalized F ne closed rev ou ov iu iv h)

private theorem endpoints (small : r.val<3) (hx : x∉unitBoundaryCells d) {y : Fin 28}
    (e : (x,y)∈boundary h15 a r x x ∨ (y,x)∈boundary h15 a r x x) :
    y=ow h15 a 0 ∨ y=ow h15 a (endIndex (width r)) := by
  have outer (j : Fin 15) : ow h15 a j∈unitBoundaryCells d := C.owner_boundary _
  rcases e with h|h
  · rcases Finset.mem_union.mp h with side|cut
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp side
      have e : ow h15 a j = x := congrArg Prod.fst eq
      exact (hx (e ▸ outer j)).elim
    · simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
      rcases cut with e|e
      · exact (hx (e.1.symm ▸ outer _)).elim
      · exact Or.inl e.2
  · rcases Finset.mem_union.mp h with side|cut
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp side
      have e : ow h15 a (j+1) = x := congrArg Prod.snd eq
      exact (hx (e ▸ outer (j+1))).elim
    · simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
      rcases cut with e|e
      · exact Or.inr e.1
      · exact (hx (e.2.symm ▸ outer _)).elim

private theorem on_path (i : Fin A.rim.size) {F : Finset (VoronoiFace d)}
    (small : r.val<3) (bd : boundaryEdges F sides=boundary h15 a r (A.rim.vertex i) (A.rim.vertex i))
    {l u : Fin (A.star i).length} (start : (A.star i).vertex l=ow h15 a 0)
    (finish : (A.star i).vertex u=ow h15 a (endIndex (width r)))
    (k : Fin ((A.star i).length-1)) (lk : l.val≤k.val)
    (avoids : ∀ j : Fin (A.star i).length,l.val<j.val → j.val≤k.val → j≠u) :
    (A.star i).face k∈F := by
  let P := A.star i
  let v := A.rim.vertex i
  have vo : v∉unitBoundaryCells d := mem_interiorSites.mp
    (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  have k_lt : k.val < P.length - 1 := k.isLt
  have along (t : Nat) (lt : l.val≤t) (tk : t≤k.val) :
      P.face ⟨t,by omega⟩∈F := by
    induction t with
    | zero =>
      have ll : l.val=0 := by omega
      let z : Fin (P.length-1) := ⟨0,by omega⟩
      have member : (v,P.vertex l)∈boundaryEdges F sides := by
        rw [bd,start]
        exact Finset.mem_union_right _ (by simp [back,small,v])
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp member).1
      have hdir := P.face_direction z
      have idx : (⟨z.val,by have := z.isLt; omega⟩:Fin P.length)=l := Fin.ext ll.symm
      rw [idx] at hdir
      exact directed_edge_unique A.diagram.normalized f _ _ he hdir ▸ hf
    | succ t ih =>
      by_cases eq : l.val=t+1
      · let z : Fin (P.length-1) := ⟨t+1,by omega⟩
        have member : (v,P.vertex l)∈boundaryEdges F sides := by
          rw [bd,start]; exact Finset.mem_union_right _ (by simp [back,small,v])
        obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp member).1
        have hdir := P.face_direction z
        have idx : (⟨z.val,by have := z.isLt; omega⟩:Fin P.length)=l := Fin.ext eq.symm
        rw [idx] at hdir
        exact directed_edge_unique A.diagram.normalized f _ _ he hdir ▸ hf
      · let b : Fin P.length := ⟨t+1,by omega⟩
        let s : Fin (P.length-1) := ⟨t,by omega⟩
        let e : Fin (P.length-1) := ⟨t+1,by omega⟩
        have el : P.vertex b≠ow h15 a 0 := fun E => eq (congrArg Fin.val (P.vertex.injective (start.trans E.symm)))
        have eu : P.vertex b≠ow h15 a (endIndex (width r)) := fun E =>
          avoids b (by dsimp [b]; omega) tk (P.vertex.injective (E.trans finish.symm))
        have none : ¬ ((v,P.vertex b)∈boundaryEdges F sides ∨ (P.vertex b,v)∈boundaryEdges F sides) := by
          rw [bd]; exact fun h => (endpoints small vo h).elim el eu
        exact no_jump A.diagram.normalized F (P.vertex_ne b).symm
          (fun h => none (Or.inl h)) (fun h => none (Or.inr h))
          (by rw [P.face_vertices s]; simp) (by rw [P.face_vertices s]; simp [b,s])
          (by rw [P.face_vertices e]; simp) (by rw [P.face_vertices e]; simp [b,e])
          (ih (by omega) (by omega))
  exact along k.val lk le_rfl

/-- An interior label off the boundary brings its entire original neighbor
set with it. The connected link transports membership across actual faces. -/
theorem edge_inside {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    (F : Finset (VoronoiFace d)) {z : Fin n} (inner : z∉unitBoundaryCells d)
    (inF : z∈Minimality.ThreeChain.sites F)
    (clear : ∀ y : Fin n,(z,y)∉boundaryEdges F sides ∧ (y,z)∉boundaryEdges F sides)
    {w : Fin n} (edge : VoronoiAdjacent d z w) : ∃ g∈F,z∈g.val ∧ w∈g.val := by
  obtain ⟨f,hf,hzf⟩ := Finset.mem_biUnion.mp inF
  obtain ⟨a,af,az,_⟩ := face_exists_third_label f z z
  have near : VoronoiAdjacent d z a := ⟨az.symm,f.witness,f.witness_mem hn.no_three_collinear _ hzf,
    f.witness_mem hn.no_three_collinear _ af⟩
  let Inc (y : Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor d z) := ∃ g∈F,z∈g.val ∧ y.val∈g.val
  let a' : Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor d z := ⟨a,near⟩
  let w' : Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor d z := ⟨w,edge⟩
  have visit (b c : Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor d z) (step : (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink d z).Adj b c)
      (ib : Inc b) : Inc c := by
    obtain ⟨g,hg,zg,bg⟩ := ib
    obtain ⟨_,h,zh,bh,ch⟩ := (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_adj_iff b c).mp step
    exact ⟨h,no_jump hn F b.prop.1 (clear b.val).1 (clear b.val).2 zg bg zh bh hg,zh,ch⟩
  have along {a b : Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor d z} (p : (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink d z).Walk a b) :
      Inc a → Inc b := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun inc => ih (visit _ _ h inc)
  obtain ⟨p⟩ := (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink_connected hn inner).preconnected a' w'
  exact along p ⟨f,hf,hzf,af⟩

theorem neighbors_inside {n : ℕ} {d : Fin n→Point} {r : ℝ} (hn : NormalizedCover d r)
    (F : Finset (VoronoiFace d)) {z : Fin n} (inner : z∉unitBoundaryCells d)
    (inF : z∈Minimality.ThreeChain.sites F)
    (clear : ∀ y : Fin n,(z,y)∉boundaryEdges F sides ∧ (y,z)∉boundaryEdges F sides)
    {w : Fin n} (edge : VoronoiAdjacent d z w) : w∈Minimality.ThreeChain.sites F := by
  obtain ⟨f,hf,_,hw⟩ := edge_inside hn F inner inF clear edge
  exact Finset.mem_biUnion.mpr ⟨f,hf,hw⟩

private theorem no_vertex (small : r.val<3) {p : Fin 28} (out : p∉unitBoundaryCells d)
    (ne : p≠x) {y : Fin 28} : (p,y)∉boundary h15 a r x x ∧ (y,p)∉boundary h15 a r x x := by
  have outer (i : Fin 15) : ow h15 a i∈unitBoundaryCells d := C.owner_boundary _
  constructor <;> intro h <;> rcases Finset.mem_union.mp h with rimedge|cut
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp rimedge
    have e : ow h15 a i = p := congrArg Prod.fst eq
    exact out (e ▸ outer i)
  · simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
    exact cut.elim (fun e => out (e.1.symm ▸ outer _)) (fun e => ne e.1)
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp rimedge
    have e : ow h15 a (i+1) = p := congrArg Prod.snd eq
    exact out (e ▸ outer (i+1))
  · simp only [back,ite_eq_left small,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
    exact cut.elim (fun e => ne e.2) (fun e => out (e.2.symm ▸ outer _))

private theorem off_perimeter (small : r.val<3) {p : Fin 28} (out : p∉unitBoundaryCells d)
    (ne : p≠x) : p∉Minimality.ThreeChain.vertices (boundary h15 a r x x) := by
  rintro h
  obtain ⟨⟨u,v⟩,edge,eq⟩ := Finset.mem_image.mp h
  change u=p at eq
  subst u
  exact (no_vertex small out ne).1 edge

structure LeafPatch (h15 : C.count=15) (x p : Fin 28) where
  a : Fin 15
  r : DiskCovering.N28.Lower.B15.CapPrices.Row
  small : r.val<3
  faces : Finset (VoronoiFace d)
  boundary_eq : boundaryEdges faces sides=boundary h15 a r x x
  count : faces.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r
  limit : ((Minimality.ThreeChain.sites faces) \ Minimality.ThreeChain.vertices (boundary h15 a r x x)).card ≤ interiorLimit r
  inner : p∉unitBoundaryCells d
  ne : p≠x
  member : p∈Minimality.ThreeChain.sites faces
  left : VoronoiAdjacent d (ow h15 a 0) x
  right : VoronoiAdjacent d x (ow h15 a (endIndex (width r)))

theorem LeafPatch.incident {x p : Fin 28} (L : LeafPatch h15 x p)
    (hn : NormalizedCover d upperRadius) (f : VoronoiFace d) (pf : p∈f.val) : f∈L.faces := by
  obtain ⟨y,yf,yp,_⟩ := face_exists_third_label f p p
  have near : VoronoiAdjacent d p y := ⟨yp.symm,f.witness,f.witness_mem hn.no_three_collinear _ pf,
    f.witness_mem hn.no_three_collinear _ yf⟩
  have clear (z) := (show (p,z)∉boundaryEdges L.faces sides ∧ (z,p)∉boundaryEdges L.faces sides by
    rw [L.boundary_eq]; exact no_vertex L.small L.inner L.ne)
  obtain ⟨g,hg,pg,yg⟩ := edge_inside hn L.faces L.inner L.member clear near
  exact no_jump hn L.faces yp.symm (clear y).1 (clear y).2 pg yg pf yf hg

theorem LeafPatch.restricted {x p : Fin 28} (L : LeafPatch h15 x p) :
    L.r.val<2 := by
  have inside := Finset.mem_sdiff.mpr (And.intro L.member (off_perimeter L.small L.inner L.ne
    (a:=L.a) (h15:=h15)))
  have pos := Finset.card_pos.mpr ⟨p,inside⟩
  have w : ∀ r : DiskCovering.N28.Lower.B15.CapPrices.Row,r.val<3 → 0 < interiorLimit r → r.val<2 := by decide
  exact w L.r L.small (lt_of_lt_of_le pos L.limit)

theorem LeafPatch.leaf {x p : Fin 28} (L : LeafPatch h15 x p) (hn : NormalizedCover d upperRadius)
    {w : Fin 28} (wo : w∉unitBoundaryCells d) (edge : VoronoiAdjacent d p w) : w=x := by
  have wF := neighbors_inside hn L.faces L.inner L.member (fun y => by
    rw [L.boundary_eq]; exact no_vertex L.small L.inner L.ne) edge
  by_contra neq
  let B := Minimality.ThreeChain.vertices (boundary h15 L.a L.r x x)
  let U := Minimality.ThreeChain.sites L.faces \ B
  have pm : p∈U := Finset.mem_sdiff.mpr ⟨L.member,off_perimeter L.small L.inner L.ne⟩
  have wm : w∈U := Finset.mem_sdiff.mpr ⟨wF,off_perimeter L.small wo neq⟩
  have low := (show ∀ r : DiskCovering.N28.Lower.B15.CapPrices.Row,r.val<3 → DiskCovering.N28.Lower.B15.CapFaces.interiorLimit r≤1 by decide) L.r L.small
  exact edge.1 (Finset.card_le_one.mp (show U.card≤1 from L.limit.trans low) _ pm _ wm)

/-- Any nonowner strictly between two owner entries in the true exterior
link is a leaf of the original interior graph. In particular the statement
applies with intervening owners still present in the link. -/
theorem ordered_patch (i : Fin A.rim.size) (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    (l j u : Fin (A.star i).length) (lj : l.val<j.val) (ju : j.val<u.val)
    (ul : u.val+1<(A.star i).length) (lo : (A.star i).vertex l∈unitBoundaryCells d)
    (uo : (A.star i).vertex u∈unitBoundaryCells d) (jo : (A.star i).vertex j∉unitBoundaryCells d)
    : ∃ L : LeafPatch h15 (A.rim.vertex i) ((A.star i).vertex j),
      (A.star i).vertex l=ow h15 L.a 0 ∧
      (A.star i).vertex u=ow h15 L.a (endIndex (width L.r)) := by
  let P := A.star i
  let v := A.rim.vertex i
  let p := P.vertex j
  change u.val + 1 < P.length at ul
  have vo : v∉unitBoundaryCells d :=
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  obtain ⟨b,hb⟩ := (C.owner_range (P.vertex l)).mp lo
  obtain ⟨c,hc⟩ := (C.owner_range (P.vertex u)).mp uo
  have bc : b≠c := by
    intro eq
    have equal := congrArg Fin.val (P.vertex.injective (hb.symm.trans ((congrArg C.owner eq).trans hc)))
    omega
  have adj (z : Fin P.length) (hlt : z.val+1<P.length) : VoronoiAdjacent d v (P.vertex z) := by
    let k : Fin (P.length-1) := ⟨z.val,by omega⟩
    let f := P.face k
    exact ⟨(P.vertex_ne _).symm,f.witness,
      f.witness_mem hn.no_three_collinear _ (by dsimp [f]; rw [P.face_vertices]; simp [v]),
      f.witness_mem hn.no_three_collinear _ (by dsimp [f]; rw [P.face_vertices]; simp [k])⟩
  have opts := DiskCovering.N28.Lower.B15.OriginalCaps.two hn h15 bc vo (by rw [hb]; exact (adj l (by omega)).symm)
    (by rw [hc]; exact adj u ul)
  rcases opts with ⟨a,r,small,first,last,F,bd,cap,lim⟩|⟨a,r,small,first,last,F,bd,cap,lim⟩
  · change r.val<3 at small
    have start : P.vertex l=ow h15 a 0 := hb.symm.trans (congrArg C.owner first.symm)
    have finish : P.vertex u=ow h15 a (endIndex (width r)) := hc.symm.trans (congrArg C.owner last.symm)
    let k : Fin (P.length-1) := ⟨j.val,by omega⟩
    have ok := on_path A i small bd start finish k (by dsimp [k]; omega) (by
      intro t h ht eq; have te := congrArg Fin.val eq; dsimp [k] at ht; omega)
    have onF : p∈Minimality.ThreeChain.sites F := Finset.mem_biUnion.mpr
      ⟨P.face k,ok,by rw [P.face_vertices]; simp [p,k]⟩
    exact ⟨⟨a,r,small,F,bd,cap,lim,jo,P.vertex_ne j,onF,start ▸ (adj l (by omega)).symm,
      finish ▸ adj u ul⟩,start,finish⟩
  · change r.val<3 at small
    have start : P.vertex u=ow h15 a 0 := hc.symm.trans (congrArg C.owner first.symm)
    have finish : P.vertex l=ow h15 a (endIndex (width r)) := hb.symm.trans (congrArg C.owner last.symm)
    let k : Fin (P.length-1) := ⟨P.length-2,by have := P.length_ge_two; omega⟩
    have ok := on_path A i small bd start finish k (by dsimp [k]; omega) (by
      intro t ht _ eq; have he := congrArg Fin.val eq; omega)
    have lastFace' := Classification.ActualCentral.lastFace A i k (by
      change P.length - 2 + 2 = P.length
      have := P.length_ge_two
      omega)
    exact (off_shell_edge A small F bd cap i (lastFace' ▸ ok)).elim

theorem patch_between (i : Fin A.rim.size) (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    (l j u : Fin (A.star i).length) (lj : l.val<j.val) (ju : j.val<u.val)
    (ul : u.val+1<(A.star i).length) (lo : (A.star i).vertex l∈unitBoundaryCells d)
    (uo : (A.star i).vertex u∈unitBoundaryCells d) (jo : (A.star i).vertex j∉unitBoundaryCells d)
    : Nonempty (LeafPatch h15 (A.rim.vertex i) ((A.star i).vertex j)) := by
  obtain ⟨L,_,_⟩ := ordered_patch A i hn h15 l j u lj ju ul lo uo jo
  exact ⟨L⟩

/-- Any nonowner strictly between two owner entries in the true exterior
link is a leaf of the original interior graph. In particular the statement
applies with intervening owners still present in the link. -/
theorem leaf_between (i : Fin A.rim.size) (hn : NormalizedCover d upperRadius) (h15 : C.count=15)
    (l j u : Fin (A.star i).length) (lj : l.val<j.val) (ju : j.val<u.val)
    (ul : u.val+1<(A.star i).length) (lo : (A.star i).vertex l∈unitBoundaryCells d)
    (uo : (A.star i).vertex u∈unitBoundaryCells d) (jo : (A.star i).vertex j∉unitBoundaryCells d)
    {w : Fin 28} (wo : w∉unitBoundaryCells d) (edge : VoronoiAdjacent d ((A.star i).vertex j) w) :
    w=A.rim.vertex i := by
  obtain ⟨L⟩ := patch_between A i hn h15 l j u lj ju ul lo uo jo
  exact L.leaf hn wo edge

theorem support_labels (i : Fin A.rim.size) :
    (A.star i).vertex ⟨1,by have := A.star_three i; omega⟩=A.rim.support (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) ∧
    (A.star i).vertex ⟨(A.star i).length-2,by have := A.star_three i; omega⟩=A.rim.support i := by
  let P := A.star i
  let prev := Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  have length3 : 3≤P.length := A.star_three i
  have first (z : Fin P.length) (hz : z.val=1) : P.vertex z=A.rim.support prev := by
    let k : Fin (P.length-1) := ⟨0,by omega⟩
    have hz' : (⟨k.val+1,by have := k.isLt; omega⟩ : Fin P.length)=z := Fin.ext hz.symm
    have h : P.vertex z∈(A.rim.outsideFace prev).val := by
      rw [←firstFace A i k rfl,P.face_vertices,←hz']; simp
    rw [A.rim.outside_vertices,Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous] at h
    have d₀ : P.vertex z≠A.rim.vertex prev := fun eq =>
      (by have e := congrArg Fin.val (P.vertex.injective (eq.trans P.first_eq.symm)); dsimp at e; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact (h.resolve_left d₀).resolve_left (P.vertex_ne z)
  have last (z : Fin P.length) (hz : z.val=P.length-2) : P.vertex z=A.rim.support i := by
    let k : Fin (P.length-1) := ⟨P.length-2,by omega⟩
    have hk : k.val+2=P.length := by dsimp [k]; omega
    have hz' : (⟨k.val,by have := k.isLt; omega⟩ : Fin P.length)=z := Fin.ext hz.symm
    have h : P.vertex z∈(A.rim.outsideFace i).val := by
      rw [←lastFace A i k hk,P.face_vertices,←hz']; simp
    rw [A.rim.outside_vertices] at h
    have d₁ : P.vertex z≠A.rim.vertex (finRotate _ i) := by
      intro eq
      have h := congrArg Fin.val (P.vertex.injective (eq.trans P.last_eq.symm))
      dsimp at h
      omega
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact (h.resolve_left (P.vertex_ne z)).resolve_left d₁
  exact ⟨first _ rfl,last _ rfl⟩

private theorem supports (i : Fin A.rim.size) :
    (A.star i).vertex ⟨1,by have := A.star_three i; omega⟩∈unitBoundaryCells d ∧
    (A.star i).vertex ⟨(A.star i).length-2,by have := A.star_three i; omega⟩∈unitBoundaryCells d := by
  obtain ⟨first,last⟩ := support_labels A i
  exact ⟨first.symm ▸ A.rim.support_outer _,last.symm ▸ A.rim.support_outer _⟩

/-- Every original exterior interior site that touches the central block is
a leaf of the full original interior graph. Its only possible interior
neighbor is the specific original shell site at which it attaches. -/
theorem attached_patch (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    {z p : Fin 28} (hz : z∈originalBlock A.root) (outside : p∉originalBlock A.root)
    (inside : p∉unitBoundaryCells d) (zp : VoronoiAdjacent d z p)
    : Nonempty (LeafPatch h15 z p) := by
  have shell : z∈Geometry.CentralPatch.CentralBarrier.shellSites d := by
    by_contra h
    exact outside (block_deep_neighbors A.root (deep_bypass A.diagram.normalized) hz h zp)
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (A.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨hz,shell⟩)
  subst z
  let P := A.star i
  have zI := mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  obtain ⟨f,zi,pi⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face hn zI (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr zp)
  obtain ⟨j,hj⟩ := Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index P f (fun h => outside (h pi)) zi pi zp.1.symm
  have exclude (k : Fin A.rim.size) : P.vertex j≠A.rim.vertex k :=
    fun eq => outside ((eq.symm.trans hj) ▸ (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)
  obtain ⟨pos,last⟩ := Geometry.UnitDiskVoronoi.VoronoiStarCut.index_internal P j (exclude _) (exclude _)
  have len : 3≤P.length := A.star_three i
  let l : Fin P.length := ⟨1,by omega⟩
  let u : Fin P.length := ⟨P.length-2,by omega⟩
  have support := supports A i
  have inn : P.vertex j∉unitBoundaryCells d := hj.symm ▸ inside
  have jl : j≠l := fun eq => inn (eq.symm ▸ support.1)
  have ju : j≠u := fun eq => inn (eq.symm ▸ support.2)
  have lt : l.val < j.val := by
    change 1 < j.val
    have ne : j.val ≠ 1 := fun h => jl (Fin.ext h)
    omega
  have gt : j.val < u.val := by
    change j.val < P.length - 2
    have ne : j.val ≠ P.length - 2 := fun h => ju (Fin.ext h)
    omega
  have ul : u.val + 1 < (A.star i).length := by
    change P.length - 2 + 1 < P.length
    omega
  exact hj ▸ patch_between A i hn h15 l j u lt gt ul support.1 support.2 inn

theorem attached (h15 : C.count=15) (hn : NormalizedCover d upperRadius)
    {z p : Fin 28} (hz : z∈originalBlock A.root) (outside : p∉originalBlock A.root)
    (inside : p∉unitBoundaryCells d) (zp : VoronoiAdjacent d z p)
    {w : Fin 28} (hw : w∉unitBoundaryCells d) (pw : VoronoiAdjacent d p w) : w=z := by
  obtain ⟨L⟩ := attached_patch A h15 hn hz outside inside zp
  exact L.leaf hn hw pw

end
end DiskCovering.N28.Lower.B15.CapSeparation
