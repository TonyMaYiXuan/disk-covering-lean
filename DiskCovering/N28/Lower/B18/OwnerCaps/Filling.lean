module

public import DiskCovering.N28.Lower.B18.OwnerCaps.Arc
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross vsmul)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax Minimality.ThreeChain
open B16.OwnerCaps.RadialChain Classification.EarFanLedger Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}
abbrev Size:=Fin 3
def width (m : Size):=m.val+3
def atIndex (m : Size) (j : Fin (width m+1)) : Fin 18:=⟨j.val,by have:=j.isLt;have:=m.isLt;unfold width at *;omega⟩
def vtx (h18 : C.count=18) (a : Fin C.count) (m : Size) : Fin (width m+1) ↪ Fin 28 where
  toFun j:=C.owner (DiskCovering.N28.Lower.B18.FourFan.rotate h18 a (atIndex m j))
  inj' :=fun _ _ h=>Fin.ext (congrArg (fun j : Fin 18 => j.val) ((DiskCovering.N28.Lower.B18.FourFan.rotate h18 a).injective (C.owner_injective h)))

theorem vtx_eq (h18 : C.count=18) (a : Fin C.count) (m : Size) (j : Fin (width m+1)) :
    vtx h18 a m j=C.owner (visit a j.val):=congrArg C.owner (OneEar.Subfan.visit_eq h18 a (atIndex m j)).symm

private theorem ord_next (m : Size) (i : Fin (width m)) : finRotate _ i.castSucc=i.succ :=by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Fin.val_castSucc, Fin.val_succ]
  exact Nat.mod_eq_of_lt i.succ.isLt
private theorem fixed : ∀ (m : Size) (j : Fin (width m+1)),finRotate _ (finRotate _ j)≠j :=by decide +kernel
private theorem last_next : ∀ m : Size,finRotate _ (Fin.last (width m))=0:=by decide +kernel

theorem fill (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (a : Fin C.count) (m : Size)
    (adj : VoronoiAdjacent d (C.owner a) (C.owner (visit a (width m)))) :
    ∃ F : Finset (VoronoiFace d),width m+1≤(sites F).card ∧ width m-1≤F.card ∧
      boundaryEdges F sides=Finset.univ.image (fun j=>(vtx h18 a m j,vtx h18 a m (finRotate _ j))) :=by
  let v:=vtx h18 a m
  have hf : upperRadius<1/2:=by norm_num [upperRadius,upperRadiusQ]
  have next (j):VoronoiAdjacent d (v j) (v (finRotate _ j)):=by
    induction j using Fin.lastCases with
    | last =>
      rw [last_next m]
      simpa only [v, vtx_eq, Fin.val_last, Fin.val_zero, visit, Function.iterate_zero_apply]
        using adj.symm
    | cast j=>
      rw [ord_next m j]; simp only [v,vtx_eq,Fin.val_castSucc,Fin.val_succ,visit_succ]
      exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) _
  have free:(v (finRotate _ 0),v 0)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    have i : finRotate (width m+1) 0=1 :=(by decide : ∀ m:Size,finRotate (width m+1) 0=1) m
    rw [i]
    have h : (C.owner a,C.owner (C.next a))∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides :=by
      rw [full_boundary_eq_outer C hn hf]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    have first : v 0 = C.owner a := by
      change vtx h18 a m 0 = _
      rw [vtx_eq]
      rfl
    have second : v 1=C.owner (C.next a):=by
      change vtx h18 a m 1 = _
      rw [vtx_eq]
      have n:(1:Fin (width m+1)).val=1:=(by decide : ∀ m:Size,(1:Fin (width m+1)).val=1) m
      rw [n];rfl
    rw [first,second]; exact (Finset.mem_filter.mp h).2
  obtain ⟨F,hF⟩:=original_cycle hn v next (fixed m) free
  have sub : Finset.univ.image v⊆sites F:=by
    intro y hy
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
    have edge : (v j,v (finRotate _ j))∈boundaryEdges F sides:=by rw [hF]; exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp edge).1
    obtain ⟨_,_,mem,_,_,_,_,_⟩:=directed_edge_owners hn f he
    exact Finset.mem_biUnion.mpr ⟨f,hf,mem⟩
  have hc:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ v.injective,Finset.card_univ,Fintype.card_fin] at hc
  have chi:=Minimality.ThreeChain.OriginalPatch.bound F v hn hF
  exact ⟨F,hc,by omega,hF⟩

theorem rim_price (hn : NormalizedCover d upperRadius) (a : Fin C.count) :
    paidEdge C upperRadius (C.owner a,C.owner (C.next a))=edgePrice upperRadius (d (C.owner a)) (d (C.owner (C.next a))) :=by
  have h : (C.owner a,C.owner (C.next a))∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have yes : (C.owner a,C.owner (C.next a))∈outerEdges C:=Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have no : (C.owner (C.next a),C.owner a)∉outerEdges C:=by
    rw [←full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
    exact fun he=>(Finset.mem_filter.mp h).2 (Finset.mem_filter.mp he).1
  simp [paidEdge,edgePrice,boundaryTax,yes,no]

private theorem not_rim (h18 : C.count=18) (a : Fin C.count) (m : Size) :
    let b:=visit a (width m)
    (C.owner a,C.owner b)∉outerEdges C ∧ (C.owner b,C.owner a)∉outerEdges C :=by
  let e:=DiskCovering.N28.Lower.B18.FourFan.rotate h18 a
  let j:=atIndex m (Fin.last _)
  have start:e 0=a:=DiskCovering.N28.Lower.B18.FourFan.rotate_zero h18 a
  have stop:e j=visit a (width m):=(OneEar.Subfan.visit_eq h18 a j).symm
  have no (u v : Fin 18) (bad : u+1≠v) : (C.owner (e u),C.owner (e v))∉outerEdges C:=by
    intro inRim
    obtain ⟨k,_,p⟩:=Finset.mem_image.mp inRim
    have s:=C.owner_injective (congrArg Prod.fst p)
    have t:=C.owner_injective (congrArg Prod.snd p)
    change k=e u at s
    change C.next k=e v at t
    rw [s,DiskCovering.N28.Lower.B18.FourFan.rotated_next] at t
    exact bad (e.injective t)
  have sep : (0:Fin 18)+1≠j ∧ j+1≠0 :=by
    have h : ∀ u:Size,(0:Fin 18)+1≠atIndex u (Fin.last _) ∧ atIndex u (Fin.last _)+1≠0:=by decide
    exact h m
  simpa only [start,stop] using And.intro (no 0 j sep.1) (no j 0 sep.2)

def bill (a : Fin C.count) (i : Nat):=edgePrice upperRadius (d (C.owner (visit a i))) (d (C.owner (visit a (i+1))))

theorem receipt (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (a : Fin C.count) (m : Size)
    (F : Finset (VoronoiFace d))
    (inc : boundaryEdges F sides=Finset.univ.image (fun j=>(vtx h18 a m j,vtx h18 a m (finRotate _ j)))) :
    (∑ f∈F,paidFace C upperRadius f)=(∑ i∈Finset.range (width m),bill a i)-cross (node a 0) (node a (width m))/2 :=by
  let v:=vtx h18 a m
  have sum:=sum_faces_eq_boundary F sides (paidEdge C upperRadius)
    (fun f _ g _ i l r=>directed_edge_unique hn f g i l r)
    (fun e _=>by dsimp only [paidEdge,Prod.swap,Prod.swap_swap,cross]; ring)
  change (∑ f∈F,paidFace C upperRadius f)=_ at sum
  rw [sum,inc,Finset.sum_image (fun i _ j _ eq=>v.injective (congrArg Prod.fst eq)),Fin.sum_univ_castSucc]
  have ordinary (i : Fin (width m)) :
      paidEdge C upperRadius (v i.castSucc,v (finRotate _ i.castSucc))=bill a i.val:=by
    rw [ord_next m i]
    simp only [v,vtx_eq,Fin.val_castSucc,Fin.val_succ,visit_succ,bill,rim_price hn]
  have cut := not_rim h18 a m
  have back : paidEdge C upperRadius (v (Fin.last _),v (finRotate _ (Fin.last _)))=
      -cross (node a 0) (node a (width m))/2 :=by
    rw [last_next m]
    simp only [v,vtx_eq,Fin.val_last,Fin.val_zero]
    change paidEdge C upperRadius (C.owner (visit a (width m)),C.owner a)=_
    simp only [paidEdge,boundaryTax,cut.1,cut.2,ite_false,add_zero,sub_zero,Prod.swap]
    simp only [node, visit, Function.iterate_zero_apply, point, scaled, vsmul, cross]
    ring
  change (∑ i : Fin (width m), paidEdge C upperRadius (v i.castSucc, v (finRotate _ i.castSucc))) +
    paidEdge C upperRadius (v (Fin.last _), v (finRotate _ (Fin.last _))) = _
  simp_rw [ordinary]
  rw [back, Fin.sum_univ_eq_sum_range]
  ring
end
end DiskCovering.N28.Lower.B18.OwnerCaps
