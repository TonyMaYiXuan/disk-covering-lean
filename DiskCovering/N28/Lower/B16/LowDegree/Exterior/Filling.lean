module

public import DiskCovering.N28.Lower.B16.LowDegree.Exterior.SmallCaps
public import DiskCovering.N28.Lower.B15.CapSeparation

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.Exterior
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Minimality.ThreeChain Minimality.TwoSideCapacity
open Minimality.FiveStar Minimality.OwnerEdgeTax Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock OwnerCaps.RadialChain DiskCovering.N28.Lower.B16.OwnerCaps DiskCovering.N28.Lower.B16.LowDegree.FourStep
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d}

abbrev Role := Option (Fin 16)
def tip (m : Fin 4) : Fin 16 := Fin.ofNat 16 (m.val+1)
def slot (m : Fin 4) (i : Fin (m.val+3)) : Role := if i.val≤m.val+1 then some (Fin.ofNat 16 i.val) else none
def side (m : Fin 4) (i : Fin (m.val+3)) := (slot m i,slot m (finRotate _ i))
def arcRole (j : Nat) : Role×Role := (some (Fin.ofNat 16 j),some (Fin.ofNat 16 (j+1)))
private theorem slots (m : Fin 4) :
    (∀ ⦃i j⦄,slot m i=slot m j→i=j) ∧ (∀ i : Fin (m.val+3),finRotate _ (finRotate _ i)≠i) ∧
    side m 0=arcRole 0 ∧ Finset.univ.image (side m)=
    (Finset.range (m.val+1)).image arcRole ∪ {(some (tip m),none),(none,some 0)} := by
  fin_cases m <;> decide

def boundary (a : Fin C.count) (m : Nat) (x : Fin 28) :=
  (Finset.range m).image (fun j=>(C.owner (visit a j),C.owner (visit a (j+1)))) ∪
    {(C.owner (visit a m),x),(x,C.owner a)}

theorem filled (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count) (m : Fin 4)
    (x : Fin 28) (hx : x∉unitBoundaryCells d)
    (left : VoronoiAdjacent d (C.owner a) x) (right : VoronoiAdjacent d (C.owner (visit a (m.val+1))) x) :
    ∃ F : Finset (VoronoiFace d),boundaryEdges F sides=boundary a (m.val+1) x ∧
      m.val+1≤F.card ∧ (m.val+1=4 → False) ∧ F.card≤7 := by
  let ow (j : Fin 16):=C.owner (rotate h16 a j)
  let pick : Role→Fin 28:=fun j=>j.elim x ow
  let pair (e : Role×Role):=(pick e.1,pick e.2)
  have inj : Function.Injective pick:=by
    rintro (_|i) (_|j) eq
    · rfl
    · change x = ow j at eq
      exact (hx (eq.symm ▸ C.owner_boundary _)).elim
    · change ow i = x at eq
      exact (hx (eq ▸ C.owner_boundary _)).elim
    · exact congrArg some ((rotate h16 a).injective (C.owner_injective eq))
  let V : Fin (m.val+3) ↪ Fin 28:=⟨pick ∘ slot m,inj.comp (slots m).1⟩
  have site (j : Nat) (small : j<16) : pick (some (Fin.ofNat 16 j))=C.owner (visit a j) := by
    let i : Fin 16:=⟨j,small⟩
    have eq : Fin.ofNat 16 j=i:=Fin.ext (Nat.mod_eq_of_lt small)
    rw [eq];exact congrArg C.owner (visit_eq h16 a i).symm
  have last : pick (some (tip m))=C.owner (visit a (m.val+1)):=site _ (by omega)
  have first : pick (some 0)=C.owner a:=congrArg C.owner (rotate_zero h16 a)
  let ordinary (j : Nat):=(C.owner (visit a j),C.owner (visit a (j+1)))
  have expressed : Finset.univ.image (fun i=>(V i,V (finRotate _ i)))=boundary a (m.val+1) x := by
    change Finset.univ.image (pair ∘ side m)=_
    rw [←Finset.image_image,(slots m).2.2.2,Finset.image_union,Finset.image_image]
    unfold boundary
    apply congrArg₂ (fun u v : Finset (Fin 28 × Fin 28) => u ∪ v)
    · apply Finset.image_congr
      intro j hj
      have small:=Finset.mem_range.mp hj
      exact Prod.ext (site j (by omega)) (site (j+1) (by omega))
    · simp only [Finset.image_insert,Finset.image_singleton,pair,last,first];rfl
  have adj (i : Fin (m.val+3)) : VoronoiAdjacent d (V i) (V (finRotate _ i)):=by
    have inc : (V i,V (finRotate _ i))∈boundary a (m.val+1) x:=by
      rw [←expressed];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rcases Finset.mem_union.mp inc with arc|cut
    · obtain ⟨j,_,eq⟩:=Finset.mem_image.mp arc
      have h:=(Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) (visit a j)
      rw [←visit_succ] at h
      exact (congrArg (fun v : Fin 28×Fin 28=>VoronoiAdjacent d v.1 v.2) eq) ▸ h
    · simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at cut
      rcases cut with h|h <;> rw [h.1,h.2]
      · exact right
      · exact left.symm
  have start : (V 0,V (finRotate _ 0))=(C.owner a,C.owner (C.next a)):=by
    have e:=congrArg pair (slots m).2.2.1
    change (V 0,V (finRotate _ 0))=(pick (some 0),pick (some 1)) at e
    rw [first,show pick (some 1)=C.owner (C.next a) from site 1 (by decide)] at e
    exact e
  have clear : (V (finRotate _ 0),V 0)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    have p : (C.owner a,C.owner (C.next a))∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
      rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    have reverse : (V (finRotate _ 0),V 0) = (C.owner (C.next a),C.owner a) := congrArg Prod.swap start
    rw [reverse]
    exact (Finset.mem_filter.mp p).2
  obtain ⟨F,hF⟩:=original_cycle hn V adj (slots m).2.1 clear
  have bd:=hF.trans expressed
  have vertices_in : Finset.univ.image V ⊆ sites F:=by
    rintro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
    have inc : (V i,V (finRotate _ i))∈boundaryEdges F sides:=by
      rw [hF];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨f,hf,edge⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp inc).1
    obtain ⟨_,_,mem,_,_,_,_,_⟩:=directed_edge_owners hn f edge
    exact Finset.mem_biUnion.mpr ⟨f,hf,mem⟩
  have vertices:=Finset.card_le_card vertices_in
  rw [Finset.card_image_of_injective _ V.injective,Finset.card_univ,Fintype.card_fin] at vertices
  have chi:=Minimality.ThreeChain.OriginalPatch.bound F V hn hF
  have min_faces : m.val+1≤F.card:=by omega
  let v (z : Fin 28×Fin 28):=cross (point (d z.1)) (point (d z.2))/2
  let b:=visit a (m.val+1)
  have sep : Disjoint ((Finset.range (m.val+1)).image ordinary) {(C.owner b,x),(x,C.owner a)}:=by
    apply Finset.disjoint_left.mpr
    intro e h j
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,ordinary] at j
    exact j.elim (fun eq=>hx (eq.2 ▸ C.owner_boundary _)) (fun eq=>hx (eq.1 ▸ C.owner_boundary _))
  have ord : Set.InjOn ordinary ↑(Finset.range (m.val+1)) := by
    intro u hu s hs eq
    have uv:=Finset.mem_range.mp hu;have sv:=Finset.mem_range.mp hs
    let i : Fin 16:=⟨u,by omega⟩;let j : Fin 16:=⟨s,by omega⟩
    have eq':visit a u=visit a s:=C.owner_injective (congrArg Prod.fst eq)
    exact congrArg Fin.val ((rotate h16 a).injective ((visit_eq h16 a i).symm.trans (eq'.trans (visit_eq h16 a j))))
  have sum:=sum_faces_eq_boundary F sides v (fun f _ g _ z u w=>directed_edge_unique hn f g z u w)
    (fun z _=>by dsimp [v,cross];ring)
  have inner (f : VoronoiFace d) : (∑z∈sides f,v z)=value f:=by
    simp only [v,scale_cross,value,area2,←Finset.sum_div,←Finset.mul_sum];ring
  simp_rw [inner] at sum
  rw [bd] at sum
  change _=∑z∈((Finset.range _).image ordinary ∪ {(C.owner b,x),(x,C.owner a)}),v z at sum
  have ne : (C.owner b,x)≠(x,C.owner a) := by
    intro eq
    have same : C.owner b = x := congrArg Prod.fst eq
    exact hx (same ▸ C.owner_boundary b)
  rw [Finset.sum_union sep,Finset.sum_image ord,Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),Finset.sum_singleton] at sum
  have cost (j : Nat) : v (ordinary j)=ownerCost C (visit a j):=by dsimp [ordinary,v,ownerCost];rw [visit_succ]
  simp_rw [cost] at sum
  have complement : (∑f∈Finset.univ \ F,value f)=outside a (m.val+1) x:=by
    have part:=Finset.sum_sdiff (Finset.subset_univ F) (f:=value)
    rw [←total_fee hn h16 a] at part
    have split:=(splits a (m.val+1) (16-(m.val+1))).1
    rw [Nat.add_sub_of_le (by omega)] at split
    change (∑f∈F,value f)=fee a (m.val+1)+(v (C.owner b,x)+v (x,C.owner a)) at sum
    rw [split,sum] at part
    dsimp only [outside,edge,b,v,faceArea,cross] at part ⊢
    linarith only [part]
  have bound := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _=>face_max hn f)
  rw [complement,Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,face_count16 hn h16,nsmul_eq_mul] at bound
  have count : F.card≤38:=by simpa only [Finset.card_univ,face_count16 hn h16] using Finset.card_le_univ F
  rw [Nat.cast_sub count] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have positive : 0<Minimality.OwnerEdgeTax.A:=by unfold Minimality.OwnerEdgeTax.A;positivity
  have four : m.val+1=4 → False:=by
    intro eq
    rw [eq] at bound right min_faces
    have h:=outside_four hn h16 a x left right
    have r : (4:ℝ)≤F.card:=by exact_mod_cast min_faces
    nlinarith only [h,bound,mul_le_mul_of_nonneg_right r positive.le]
  have m4 : m.val+1≠4:=four
  have h:=outside_three hn h16 a x (m.val+1) (by omega) (by have lim:=m.isLt;omega) left right
  refine ⟨F,bd,min_faces,four,?_⟩
  by_contra! hi
  have n8 : 8≤F.card:=by omega
  have r : (8:ℝ)≤F.card:=by exact_mod_cast n8
  nlinarith only [h,bound,mul_le_mul_of_nonneg_right r positive.le]

end
end DiskCovering.N28.Lower.B16.LowDegree.Exterior
