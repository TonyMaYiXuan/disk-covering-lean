module

public import DiskCovering.N28.Lower.Minimality.FourFan16
public import DiskCovering.N28.Lower.Minimality.Central27
public import DiskCovering.N28.Lower.Minimality.EarPayment16
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock
open Geometry.Radial.BoundaryFaceOrientation Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d}

private theorem successor (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) {u v : Fin C.count} {f : VoronoiFace d}
    (he : (C.owner u,C.owner v)∈sides f) : v=C.next u := by
  obtain ⟨_,_,hu,hv,hne,_,_,_⟩ := directed_edge_owners hn f he
  rcases DiskCovering.N28.Lower.Minimality.EarPayment16.consecutive hn hs hp h16 (fun h => hne (congrArg C.owner h)) f hu hv with h | h
  · exact h
  · have rev := boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) v f hv (h ▸ hu)
    exact (Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse hn f he (h.symm ▸ rev)).elim

/-- Read a short path of directed owner sides in its actual cyclic order. -/
private theorem read_path {k : Nat} (hk : k+1≤16) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (h16 : C.count=16) (v : Fin (k+1) → Fin 27) (hO : ∀ j,v j∈unitBoundaryCells d)
    (edge : ∀ j : Fin k, ∃ f : VoronoiFace d,(v j.castSucc,v j.succ)∈sides f) :
    ∃ a : Fin 16, ∀ j : Fin (k+1), owner h16 a ⟨j.val,by omega⟩=v j := by
  choose o ho using fun j => (C.owner_range (v j)).mp (hO j)
  let e := finCongr h16.symm
  let a := e.symm (o 0)
  have run (j : Fin (k+1)) : shifted h16 a ⟨j.val,by omega⟩=o j := by
    induction j using Fin.induction with
    | zero =>
      change e (a + (0 : Fin 16)) = o 0
      rw [add_zero]
      exact e.apply_symm_apply _
    | succ j ih =>
      obtain ⟨f,hf⟩ := edge j
      rw [←ho,←ho] at hf
      have h := successor hn hs hp h16 hf
      have add : (⟨j.succ.val,by omega⟩:Fin 16)=(⟨j.castSucc.val,by omega⟩:Fin 16)+1 := by
        apply Fin.ext
        change j.val+1=(j.val+1)%16
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [add,←next_shift,ih,h]
  exact ⟨a,fun j => (congrArg C.owner (run j)).trans (ho j)⟩

private theorem fan_angle_sum (f : Fin 16 → ℝ) :
    (∑ j∈arc true,f j)=f 0+f 1+f 2 := by
  have h : arc true=({0,1,2}:Finset (Fin 16)) := by decide
  have h₀ : (0 : Fin 16) ∉ ({1,2} : Finset (Fin 16)) := by decide
  have h₁ : (1 : Fin 16) ∉ ({2} : Finset (Fin 16)) := by decide
  simp only [h, Finset.sum_insert h₀, Finset.sum_insert h₁, Finset.sum_singleton, add_assoc]

private structure Link (d : Fin 27 → Point) (z : Fin 27) (k : Nat) [NeZero k] where
  vertex : Fin k → Fin 27
  face : Fin k ↪ VoronoiFace d
  corner (j) : Corner (face j) z (vertex j) (vertex (j+1))
  adjacent (j) : VoronoiAdjacent d z (vertex j)

/-- Rotate the actual complete positive link so that its only possible interior
neighbor lies at slot zero. Each directed face keeps its original site labels. -/
private theorem rooted_link {k : ℕ} [NeZero k] (hk : 5≤k) (hn : NormalizedCover d upperRadius)
    {z a : Fin 27} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=k)
    (others : ∀ j, VoronoiAdjacent d z j → j≠a → j∈unitBoundaryCells d) :
    ∃ S : Link d z k, ∀ j, j≠0 → S.vertex j∈unitBoundaryCells d := by
  obtain ⟨v,F,cyc⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle hn hz hd
  have inj : Function.Injective (fun t => (v t).val) := by
    intro i j he
    apply F.injective
    rw [(cyc i).2,(cyc j).2,show v i=v j from Subtype.ext he]
  have start : ∃ t : Fin k, ∀ j, (v j).val=a → j=t := by
    by_cases hit : ∃ j, (v j).val=a
    · obtain ⟨j,hj⟩ := hit
      exact ⟨j,fun i hi => inj (hi.trans hj.symm)⟩
    · exact ⟨0,fun j hj => (hit ⟨j,hj⟩).elim⟩
  obtain ⟨t,ht⟩ := start
  let e := Equiv.addLeft t
  let V (j : Fin k) := (v (e j)).val
  let faces : Fin k ↪ VoronoiFace d :=
    (e.trans F).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have next (j : Fin k) : (step hn hz (v (e j))).next = v (e (j+1)) := by
    rw [(cyc _).1,finRotate_apply]
    exact congrArg v (add_assoc t j 1)
  have corners (j : Fin k) : Corner (faces j) z (V j) (V (j+1)) := by
    have neq : V j≠V (j+1) := by
      intro h
      have e0 := e.injective (inj h)
      have e1 : (0:Fin k)=1 := add_left_cancel (show j+0=j+1 by simpa using e0)
      have val := congrArg Fin.val e1
      change 0=1%k at val
      rw [Nat.mod_eq_of_lt (by omega)] at val
      omega
    refine ⟨(v (e j)).prop.1,(v (e (j+1))).prop.1,neq,?_,?_⟩
    · change (F (e j)).val.val=_
      rw [(cyc _).2,(step hn hz (v (e j))).complete_faces,next]
    · change directedEdges (positiveTriangle (F (e j)).val)=_
      rw [(cyc _).2,Geometry.UnitDiskVoronoi.VoronoiFullStar.step_edges,next]
  refine ⟨⟨V,faces,corners,fun j => (v (e j)).prop⟩,?_⟩
  intro j hj
  apply others _ (v (e j)).prop
  intro hit
  apply hj
  exact e.injective (show e j=e 0 from (ht _ hit).trans (by simp [e]))

private theorem five_with_four {x : Fin 27} (S : Link d x 5) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (h16 : C.count=16) (ho : ∀ j : Fin 4,S.vertex j.succ∈unitBoundaryCells d) : False := by
  let v (j : Fin 4) := S.vertex j.succ
  have side (j : Fin 3) : ∃ f : VoronoiFace d,(v j.castSucc,v j.succ)∈sides f := by
    let k : Fin 5 := j.castSucc.succ
    refine ⟨S.face k,?_⟩
    rw [(S.corner k).edges]
    have hj : j.succ.succ=k+1 := by fin_cases j <;> decide
    dsimp [v]; rw [hj]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨a,ha⟩ := read_path (k:=3) (by decide) hn hs hp h16 v ho side
  let p := pa h16 a
  let w := point (d (S.vertex 0))
  let u := point (d x)
  have eq (j : Fin 4) : point (d (S.vertex j.succ))=p ⟨j.val,by omega⟩ :=
    congrArg (fun k => point (d k)) (ha j).symm
  have e₀ : point (d (S.vertex 1))=p 0 := eq 0
  have e₁ : point (d (S.vertex 2))=p 1 := eq 1
  have e₂ : point (d (S.vertex 3))=p 2 := eq 2
  have e₃ : point (d (S.vertex 4))=p 3 := eq 3
  let D : Cut true h16 a := {
    site := w
    faces := S.face
    left := by
      change sqDist (p 0) w≤4; rw [←e₀]
      apply scaled_side (f:=S.face 0) hn
      · rw [(S.corner 0).vertices]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [(S.corner 0).vertices]; simp
    right := by
      change sqDist (p 3) w≤4; rw [←e₃]
      apply scaled_side (f:=S.face 4) hn
      · rw [(S.corner 4).vertices]; simp
      · rw [(S.corner 4).vertices]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    area := by
      change (∑ j : Fin 5, value (S.face j)) = _
      rw [fan_angle_sum, Fin.sum_univ_five, scaled_area (S.corner 0), scaled_area (S.corner 1),
        scaled_area (S.corner 2), scaled_area (S.corner 3), scaled_area (S.corner 4)]
      simp_rw [owner_cost]
      change faceArea u w (point (d (S.vertex 1)))+faceArea u (point (d (S.vertex 1))) (point (d (S.vertex 2)))+
        faceArea u (point (d (S.vertex 2))) (point (d (S.vertex 3)))+faceArea u (point (d (S.vertex 3))) (point (d (S.vertex 4)))+
        faceArea u (point (d (S.vertex 4))) w = cross (p 0) (p 1)/2+cross (p 1) (p 2)/2+
          cross (p 2) (p 3)/2-cross (p 0) (p 3)/2+faceArea (p 0) (p 3) w
      rw [e₀,e₁,e₂,e₃]; dsimp only [faceArea,cross]; ring }
  exact D.excluded hn
/-- For a five-neighbor link use the three-step cut. For larger degree the
first five boundary neighbors give four consecutive original faces. -/
private theorem cannot_attach (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (h16 : C.count=16) {z a : Fin 27} (hz : z∉unitBoundaryCells d)
    (others : ∀ j, VoronoiAdjacent d z j → j≠a → j∈unitBoundaryCells d) : False := by
  have low := DiskCovering.N28.Lower.Minimality.FourStar16.five_le C hn hs hp h16 hz
  by_cases five : (neighbors d z).card=5
  · obtain ⟨S,order⟩ := rooted_link (by decide : 5≤5) hn hz five others
    exact five_with_four S hn hs hp h16 (fun j => order j.succ (Fin.succ_ne_zero _))
  · let k := (neighbors d z).card
    have six : 6≤k := by dsimp [k]; omega
    let : NeZero k := ⟨by omega⟩
    obtain ⟨S,order⟩ := rooted_link (k:=k) (by omega) hn hz rfl others
    let slot (j : Fin 5) : Fin k := ⟨j.val+1,by omega⟩
    have next (j : Fin 4) : slot j.succ=slot j.castSucc+1 := by
      apply Fin.ext
      rw [Fin.val_add]
      change j.val + 1 + 1 = (j.val + 1 + 1 % k) % k
      rw [Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt (show j.val + 1 + 1 < k by omega)]
    let V (j : Fin 5) := S.vertex (slot j)
    have boundary (j : Fin 5) : V j∈unitBoundaryCells d :=
      order (slot j) (fun eq => by have h:=congrArg Fin.val eq; change j.val+1=0 at h; omega)
    have edges (j : Fin 4) : ∃ f : VoronoiFace d,(V j.castSucc,V j.succ)∈sides f := by
      refine ⟨S.face (slot j.castSucc),?_⟩
      simp only [V,next,(S.corner _).edges,Finset.mem_insert,Finset.mem_singleton]
      tauto
    obtain ⟨start,run⟩ := read_path (by decide : 5≤16) hn hs hp h16 V boundary edges
    apply no_four hn hs hp h16 start hz
    intro j
    rw [show owner h16 start (fanOwnerIndex j)=V j from run j]
    exact S.adjacent (slot j)

/-- All eleven non-owner sites belong to the original central block.
An outside neighbor can see at most one block vertex, by the defining
maximality of the actual original block. -/
theorem central_full (A : Frame d σ C) (hn : NormalizedCover d upperRadius)
    (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (h16 : C.count=16) :
    originalBlock A.root=interiorSites d := by
  rcases DiskCovering.N28.Lower.Minimality.Central27.attachments16 A h16 with ⟨_,hJ⟩|⟨hQ,_⟩
  · exfalso
    let Q := originalBlock A.root
    let I := interiorSites d
    have hcard : (I \ Q).card = 1 := hJ
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (I \ Q).card by omega)
    obtain ⟨xin,xout⟩ := Finset.mem_sdiff.mp hx
    have xn := mem_interiorSites.mp xin
    let v : InteriorVertex d := ⟨x,xin⟩
    have vout : v∉Combinatorics.RootBlock.block (adj d) A.root :=
      fun hh => xout ((mem_originalBlock A.root v).mpr hh)
    have singleton : ∀ {a b}, a ∈ I \ Q → b ∈ I \ Q → a = b :=
      Finset.card_le_one_iff.mp hcard.le
    have inblock {i : Fin 27} (hi : i∈I) (ha : VoronoiAdjacent d x i) : i∈Q := by
      by_contra ho
      exact ha.1 (singleton hx (Finset.mem_sdiff.mpr ⟨hi,ho⟩))
    have unique {i j : Fin 27} (hi : i∈I) (hj : j∈I) (ha : VoronoiAdjacent d x i) (hb : VoronoiAdjacent d x j) : i=j := by
      let u : InteriorVertex d := ⟨i,hi⟩
      let w : InteriorVertex d := ⟨j,hj⟩
      have h : u=w := Combinatorics.RootBlock.outside_neighbor_unique (adj d) (adj_symm d) vout
        ((mem_originalBlock A.root u).mp (inblock hi ha)) ((mem_originalBlock A.root w).mp (inblock hj hb)) ha hb
      exact congrArg Subtype.val h
    by_cases has : ∃ i∈I,VoronoiAdjacent d x i
    · obtain ⟨a,hi,ha⟩ := has
      apply cannot_attach (a:=a) hn hs hp h16 xn
      intro j hb hne
      by_contra hnb
      exact hne (unique (mem_interiorSites.mpr hnb) hi hb ha)
    · obtain ⟨z,hz⟩ := (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.cell_frontier_connected hn x).nonempty
      obtain ⟨a,ha,_⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.frontier_has_neighbor xn hz
      apply cannot_attach (a:=a) hn hs hp h16 xn
      intro j hb _
      by_contra hnb
      exact has ⟨j,mem_interiorSites.mpr hnb,hb⟩
  · exact hQ

end
end DiskCovering.N28.Lower.Minimality.TwoSideCapacity
