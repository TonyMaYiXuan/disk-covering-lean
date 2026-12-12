module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarCut
public import DiskCovering.N28.Lower.B17.Sectors.Attachment
public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.Support

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.TwoSideCapacity Minimality.ThreeChain Minimality.FiveStar
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N28.Lower.B17.FanSpan
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem boundary_owners {a : Fin C.count} {m : Nat} {x u v : Fin 28}
    (edge : (u,v)∈boundary a m x) : u∈unitBoundaryCells d ∨ v∈unitBoundaryCells d :=by
  rcases Finset.mem_union.mp edge with arc|leg
  · obtain ⟨j,_,eq⟩:=Finset.mem_image.mp arc
    have hu : C.owner (visit a j) = u := congrArg Prod.fst eq
    exact Or.inl (hu ▸ C.owner_boundary _)
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at leg
    exact leg.elim (fun eq=>Or.inl (eq.1.symm ▸ C.owner_boundary _)) (fun eq=>Or.inr (eq.2.symm ▸ C.owner_boundary _))

theorem endpoints {a : Fin C.count} {m : Nat} {x y : Fin 28} (hx : x∉unitBoundaryCells d)
    (e : (x,y)∈boundary a m x ∨ (y,x)∈boundary a m x) : y=C.owner a ∨ y=C.owner (visit a m) :=by
  rcases e with e|e <;> rcases Finset.mem_union.mp e with arc|cut
  · obtain ⟨j,_,eq⟩:=Finset.mem_image.mp arc
    have hu : C.owner (visit a j) = x := congrArg Prod.fst eq
    exact (hx (hu ▸ C.owner_boundary _)).elim
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
    exact cut.elim (fun eq=>(hx (eq.1.symm ▸ C.owner_boundary _)).elim) (fun eq=>Or.inl eq.2)
  · obtain ⟨j,_,eq⟩:=Finset.mem_image.mp arc
    have hu : C.owner (visit a (j+1)) = x := congrArg Prod.snd eq
    exact (hx (hu ▸ C.owner_boundary _)).elim
  · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
    exact cut.elim (fun eq=>Or.inr eq.1) (fun eq=>(hx (eq.2.symm ▸ C.owner_boundary _)).elim)

private theorem on_path (i : Fin A.rim.size) {F : Finset (VoronoiFace d)}
    {a : Fin C.count} {m : Nat} (bd : boundaryEdges F sides=boundary a m (A.rim.vertex i))
    {l u : Fin (A.star i).length} (start : (A.star i).vertex l=C.owner a)
    (finish : (A.star i).vertex u=C.owner (visit a m))
    (k : Fin ((A.star i).length-1)) (lk : l.val≤k.val)
    (avoids : ∀ j : Fin (A.star i).length,l.val<j.val → j.val≤k.val → j≠u) :
    (A.star i).face k∈F := by
  let P := A.star i
  let v := A.rim.vertex i
  have klt : k.val < P.length - 1 := k.isLt
  have first : (v,P.vertex l) ∈ boundaryEdges F sides := by
    rw [bd, start]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have vo : v∉unitBoundaryCells d := mem_interiorSites.mp
    (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  have along (t : Nat) (lt : l.val≤t) (tk : t≤k.val) :
      P.face ⟨t,by omega⟩∈F := by
    induction t with
    | zero =>
      have ll : l.val=0 := by omega
      let z : Fin (P.length-1) := ⟨0,by omega⟩
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp first).1
      have hdir := P.face_direction z
      have idx : (⟨z.val,by have := z.isLt; omega⟩:Fin P.length)=l := Fin.ext ll.symm
      rw [idx] at hdir
      exact directed_edge_unique A.diagram.normalized f _ _ he hdir ▸ hf
    | succ t ih =>
      by_cases eq : l.val=t+1
      · let z : Fin (P.length-1) := ⟨t+1,by omega⟩
        obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp first).1
        have hdir := P.face_direction z
        have idx : (⟨z.val,by have := z.isLt; omega⟩:Fin P.length)=l := Fin.ext eq.symm
        rw [idx] at hdir
        exact directed_edge_unique A.diagram.normalized f _ _ he hdir ▸ hf
      · let b : Fin P.length := ⟨t+1,by omega⟩
        let s : Fin (P.length-1) := ⟨t,by omega⟩
        let e : Fin (P.length-1) := ⟨t+1,by omega⟩
        have el : P.vertex b≠C.owner a := fun E => eq (congrArg Fin.val (P.vertex.injective (start.trans E.symm)))
        have eu : P.vertex b≠C.owner (visit a m) := fun E =>
          avoids b (by dsimp [b]; omega) tk (P.vertex.injective (E.trans finish.symm))
        have none : ¬ ((v,P.vertex b)∈boundaryEdges F sides ∨ (P.vertex b,v)∈boundaryEdges F sides) := by
          rw [bd]; exact fun h => (endpoints vo h).elim el eu
        exact B15.CapSeparation.no_jump A.diagram.normalized F (P.vertex_ne b).symm
          (fun h => none (Or.inl h)) (fun h => none (Or.inr h))
          (by rw [P.face_vertices s]; simp) (by rw [P.face_vertices s]; simp [b,s])
          (by rw [P.face_vertices e]; simp) (by rw [P.face_vertices e]; simp [b,e])
          (ih (by omega) (by omega))
  exact along k.val lk le_rfl

structure LeafSector (A : Frame d σ C) where
  shell : Fin A.rim.size
  start : Fin C.count
  width : Nat
  two : 2≤width
  five : width≤5
  left : C.owner start=A.rim.support (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim shell)
  right : C.owner (visit start width)=A.rim.support shell
  faces : Finset (VoronoiFace d)
  edges : boundaryEdges faces sides=boundary start width (A.rim.vertex shell)
  count : width+2≤faces.card
  small : faces.card≤7
  rest : (∑ f∈Finset.univ \ faces,value f)=outside start width (A.rim.vertex shell)

private theorem neighbor_gap (i : Fin A.rim.size) {l u : Fin (A.star i).length}
    (a : Fin C.count) (hp : PrivateWitnesses d σ)
    (s : (A.star i).vertex l=C.owner a) (t : (A.star i).vertex u=C.owner (C.next a))
    (left : VoronoiAdjacent d (A.rim.vertex i) (C.owner a))
    (right : VoronoiAdjacent d (A.rim.vertex i) (C.owner (C.next a))) : u.val≤l.val+1 :=by
  let P:=A.star i
  have near:=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by have:=C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half;omega) a
  obtain ⟨f,shape⟩:=Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp left near right.symm
  have q : ¬(f.val ⊆ originalBlock A.root) := by
    intro sub
    exact (mem_interiorSites.mp (originalBlock_subset A.root (sub (show C.owner a∈f.val by rw [shape];simp)))) (C.owner_boundary _)
  obtain ⟨k,rfl⟩:=P.face_complete f q (by rw [shape];simp)
  have eq (j : Fin P.length) (jm:P.vertex j∈(P.face k).val) : j.val=k.val ∨ j.val=k.val+1:=by
    rcases Geometry.UnitDiskVoronoi.VoronoiStarCut.face_other_vertices P k jm (P.vertex_ne _) with e|e <;>
      first | exact Or.inl (congrArg Fin.val (P.vertex.injective e)) | exact Or.inr (congrArg Fin.val (P.vertex.injective e))
  have l':=eq l (by rw [s,shape];simp)
  have u':=eq u (by rw [t,shape];simp)
  omega

theorem original (h17 : C.count=17) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (missing : originalBlock A.root≠interiorSites d) : Nonempty (LeafSector A) :=by
  obtain ⟨p,pi,out,z,zq,zp⟩:=touches A h17 hn hp missing
  have shell : z∈Geometry.CentralPatch.CentralBarrier.shellSites d:=by
    by_contra no
    exact out (block_deep_neighbors A.root (deep_bypass A.diagram.normalized) zq no zp)
  obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (A.rim.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨zq,shell⟩)
  subst z
  let P:=A.star i
  let x:=A.rim.vertex i
  let z:=Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i
  let a:=A.supportOwner z
  let b:=A.supportOwner i
  have xi : x∉unitBoundaryCells d:=mem_interiorSites.mp (originalBlock_subset A.root zq)
  obtain ⟨f,xf,pf⟩:=Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbor_has_face hn xi (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr zp)
  obtain ⟨j,hj⟩:=Geometry.UnitDiskVoronoi.VoronoiStarCut.vertex_index P f (fun H=>out (H pf)) xf pf zp.1.symm
  have notRim (k : Fin A.rim.size) : P.vertex j≠A.rim.vertex k:=fun e=>out ((e.symm.trans hj) ▸ (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)
  obtain ⟨pos,last⟩:=Geometry.UnitDiskVoronoi.VoronoiStarCut.index_internal P j (notRim _) (notRim _)
  have len : 3≤P.length:=A.star_three i
  let l : Fin P.length:=⟨1,by omega⟩
  let u : Fin P.length:=⟨P.length-2,by omega⟩
  have supp:=B15.CapSeparation.support_labels A i
  have L:P.vertex l=C.owner a:=supp.1.trans (A.supportOwner_eq z).symm
  have R:P.vertex u=C.owner b:=supp.2.trans (A.supportOwner_eq i).symm
  have inner:P.vertex j∉unitBoundaryCells d:=hj.symm ▸ mem_interiorSites.mp pi
  have lj:l.val<j.val:=by
    have ne : j≠l:=fun eq=>inner (eq.symm ▸ (L.symm ▸ C.owner_boundary a))
    have neq : j.val≠l.val:=fun e=>ne (Fin.ext e)
    dsimp only [l] at *;omega
  have ju:j.val<u.val:=by
    have ne:j≠u:=fun eq=>inner (eq.symm ▸ (R.symm ▸ C.owner_boundary b))
    have neq : j.val≠u.val:=fun e=>ne (Fin.ext e)
    dsimp only [u] at *;omega
  have ab:a≠b:=by
    intro e
    have eq:=congrArg Fin.val (P.vertex.injective (L.trans ((congrArg C.owner e).trans R.symm)))
    omega
  have adj (k : Fin P.length) (small : k.val+1<P.length) : VoronoiAdjacent d x (P.vertex k):=by
    let v : Fin (P.length-1):=⟨k.val,by omega⟩
    let f:=P.face v
    exact ⟨(P.vertex_ne _).symm,f.witness,f.witness_mem hn.no_three_collinear _ (by dsimp [f];rw [P.face_vertices];simp [x]),
      f.witness_mem hn.no_three_collinear _ (by dsimp [f];rw [P.face_vertices];simp [v])⟩
  have left:= L ▸ adj l (by dsimp [l];omega)
  have right:= R ▸ adj u (by dsimp [u];omega)
  obtain ⟨m,lo,hi,move⟩:=short_side hn h17 ab left.symm right.symm
  let v : Fin 5:=⟨m-1,by omega⟩
  have width:v.val+1=m:=by dsimp [v];omega
  rcases move with move|move
  · obtain ⟨F,bd,_,small,rest,extra⟩:=filled hn h17 a v x xi left.symm (by rw [width, move]; exact right.symm)
    rw [width] at bd rest
    let k : Fin (P.length-1):=⟨j.val,by omega⟩
    have inc:=on_path A i bd L (move.symm ▸ R) k (by dsimp [k];omega) (by
      intro t lo hi eq;have et:=congrArg Fin.val eq;dsimp [k] at hi;omega)
    have site : P.vertex j∈sites F:=Finset.mem_biUnion.mpr ⟨P.face k,inc,by rw [P.face_vertices];simp [k]⟩
    have min:=extra _ site (P.vertex_ne _) inner
    have two : 2≤m:=by
      by_contra! one
      rw [show m=1 by omega] at move
      have nxt : C.next a=b:=move
      have limit:=neighbor_gap A i a hp L (nxt.symm ▸ R) left (nxt.symm ▸ right)
      omega
    exact ⟨⟨i,a,m,two,hi,A.supportOwner_eq z,move.symm ▸ A.supportOwner_eq i,F,bd,by omega,small,rest⟩⟩
  · obtain ⟨F,bd,_,small,_,_⟩:=filled hn h17 b v x xi right.symm (by rw [width, move]; exact left.symm)
    rw [width] at bd
    let k : Fin (P.length-1):=⟨P.length-2,by omega⟩
    have inc:=on_path A i bd R (move.symm ▸ L) k (show u.val≤k.val from le_rfl) (by
      intro t lo hi eq; dsimp [u,k] at lo hi;omega)
    have lastF:=Classification.ActualCentral.lastFace A i k (by change P.length - 2 + 2 = P.length; omega)
    exact (B16.LowDegree.Exterior.outside_clear A F small (fun s t e=>boundary_owners (bd ▸ e)) i (lastF ▸ inc)).elim

end
end DiskCovering.N28.Lower.B17.Sectors
