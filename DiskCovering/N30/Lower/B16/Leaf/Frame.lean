module

public import DiskCovering.N30.Lower.Classification.ShortCapsLeafParent
public import DiskCovering.N30.Lower.Classification.FourStar.Payment
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def ownerAt (i : Fin D.B) (j : ℕ) := D.boundary.owner (path D i j)

/-- The two leaf SOOs, the two faces on the parent spoke, and the two
original flank faces after that complete star has been removed. -/
structure Frame (p x : Fin D.m) where
  start : Fin D.B
  wing : Fin 2→Fin D.m
  inside : ∀ j,wing j∈D.interiorSites
  faces : Fin 6→D.Face
  vertices : (faces 0).val={x,ownerAt D start 0,ownerAt D start 1} ∧
    (faces 1).val={x,ownerAt D start 1,ownerAt D start 2} ∧
    (faces 2).val={p,x,ownerAt D start 0} ∧ (faces 3).val={p,x,ownerAt D start 2} ∧
    (faces 4).val={p,ownerAt D start 0,wing 0} ∧ (faces 5).val={p,ownerAt D start 2,wing 1}
  separate : Function.Injective faces
  leaf : PhysicalLeaf D p x
  degree : (neighbors D.center x).card=4
  no_ear : ∀ f : D.Face,¬IsOwnerFace D f

private theorem flank {p x : Fin D.m} {i : Fin D.B} (P : Bridge D i (path D i 2))
    (L : PhysicalLeaf D p x) (hit : x∈insideSites D P)
    (parent : ∀ t : D.Face,p∈t.val → ∀ a b : Fin D.B,
      D.boundary.owner a∈t.val → D.boundary.owner b∈t.val → a=b)
    (j : Fin D.B) (f : D.Face) (outside : f∈outsideFaces D P) (pf : p∈f.val)
    (oface : D.boundary.owner j∈f.val) :
    ∃ z∈D.interiorSites,z≠x ∧ z≠p ∧ f.val={p,D.boundary.owner j,z} := by
  have distinct : p≠D.boundary.owner j:=fun e=>(Finset.mem_sdiff.mp L.parent_mem).2 (e ▸ D.boundary.owner_boundary j)
  obtain ⟨z,hz,zp,zo⟩:=face_exists_third_label f p (D.boundary.owner j)
  have interior : z∈D.interiorSites:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro outer
    obtain ⟨k,eq⟩:=(D.boundary.owner_range z).mp outer
    have same:=parent f pf j k oface (eq ▸ hz)
    exact zo ((congrArg D.boundary.owner same).trans eq).symm
  refine ⟨z,interior,?_,zp,f.eq_three_members distinct zp.symm zo.symm pf oface hz⟩
  intro eqn
  exact (Finset.mem_sdiff.mp outside).2 (inside_star D P hit f (eqn ▸ hz))

theorem frame {p x : Fin D.m} (L : PhysicalLeaf D p x) (hb : D.B=16)
    (hn : D.m≤30) (hU : D.rho<upperRadius) : Nonempty (Frame D p x) := by
  obtain ⟨degree,noEar,i,P,hm,hx,adj⟩:=Classification.ShortCaps.LeafEar.sixteen_leaf D L hb hn hU
  obtain ⟨_,_,parent⟩:=Classification.ShortCaps.LeafEar.parent_ports D L hb hn hU
  have inside : x∈insideSites D P:=by rw [hx];simp
  let o:=ownerAt D i
  have toLeaf (j : ℕ) (hj : j<3) : VoronoiAdjacent D.center x (o j):=by
    apply mem_neighbors.mp
    rw [adj]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩,rfl⟩)
  have step (j : ℕ) : VoronoiAdjacent D.center (o j) (o (j+1)):=by
    dsimp [o,ownerAt]
    rw [path_step]
    exact ⟨D.boundary.neighbor_labels_ne (by change 2 ≤ D.B; omega) _,D.boundary.switch _,
      (D.boundary.switch_cells _).1,(D.boundary.switch_cells _).2⟩
  have tri {a b c : Fin D.m} (ab : VoronoiAdjacent D.center a b)
      (bc : VoronoiAdjacent D.center b c) (ca : VoronoiAdjacent D.center c a) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points ab bc ca
  obtain ⟨f0,h0⟩:=tri (toLeaf 0 (by decide)) (step 0) (toLeaf 1 (by decide)).symm
  obtain ⟨f1,h1⟩:=tri (toLeaf 1 (by decide)) (step 1) (toLeaf 2 (by decide)).symm
  obtain ⟨f2,h2⟩:=tri L.spoke (toLeaf 0 (by decide)) (show VoronoiAdjacent D.center (o 0) p from hm ▸ P.left)
  obtain ⟨f3,h3⟩:=tri L.spoke (toLeaf 2 (by decide)) (show VoronoiAdjacent D.center (o 2) p from hm ▸ P.right.symm)
  obtain ⟨⟨a,ac,ap,ao⟩,⟨b,bc,bp,bo⟩⟩:=side_faces D P (by decide) (by omega)
  obtain ⟨u,ui,ux,up,au⟩:=flank D P L inside parent i a ac (hm ▸ ap) ao
  obtain ⟨v,vi,vx,vp,bv⟩:=flank D P L inside parent (path D i 2) b bc (hm ▸ bp) bo
  have ox {s : Fin D.m} (hi : s∈D.interiorSites) (j : ℕ) : s≠o j:=fun eq=>(Finset.mem_sdiff.mp hi).2 (eq ▸ D.boundary.owner_boundary _)
  have o01 : o 0≠o 1:=(step 0).1
  have o12 : o 1≠o 2:=(step 1).1
  have o02 : o 0≠o 2:=by
    intro eq
    have h:=congrArg Fin.val (D.boundary.owner_injective eq)
    simp only [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb] at h
    have iv:=i.isLt
    omega
  change a.val={p,o 0,u} at au
  change b.val={p,o 2,v} at bv
  let F : Fin 6→D.Face:=![f0,f1,f2,f3,a,b]
  let key (f : D.Face) : ℕ:=(if x∈f.val then 8 else 0)+(if p∈f.val then 4 else 0)+
    (if o 0∈f.val then 2 else 0)+(if o 2∈f.val then 1 else 0)
  let tags : Fin 6→ℕ:=![10,9,14,13,6,5]
  have keys (j : Fin 6) : key (F j)=tags j := by
    have px:=L.spoke.1
    have hp:=ox L.parent_mem
    have hx':=ox L.leaf_mem
    have rev (s : Fin D.m) (h : s∈D.interiorSites) (k : ℕ) : o k≠s:=(ox h k).symm
    fin_cases j <;> simp [F,tags,key,h0,h1,h2,h3,au,bv,o01,o12.symm,o02,o02.symm,
      hp,hx',rev _ L.parent_mem,rev _ L.leaf_mem,rev _ ui,rev _ vi,px,px.symm,ux.symm,vx.symm]
  have inject : Function.Injective tags:=by decide +kernel
  have differ : Function.Injective F:=fun j k h=>inject ((keys j).symm.trans ((congrArg key h).trans (keys k)))
  refine ⟨⟨i,![u,v],?_,![f0,f1,f2,f3,a,b],⟨h0,h1,h2,h3,au,bv⟩,differ,L,degree,noEar⟩⟩
  intro j;fin_cases j <;> first | exact ui | exact vi

end
end DiskCovering.N30.Lower.B16.Leaf
