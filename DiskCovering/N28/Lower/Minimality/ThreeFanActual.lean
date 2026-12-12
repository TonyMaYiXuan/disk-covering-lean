module

public import DiskCovering.N28.Lower.Minimality.ThreeFanCut

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeFan
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerCycleRotation (shifted next_shift)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {σ : ℝ} {C : BoundaryCycle d} {h16 : C.count=16}
variable (A : Frame d σ C)

structure Perimeter (C : BoundaryCycle d) {N : Nat} (hB : C.count=N) where
  face : Fin N ↪ VoronoiFace d
  edge (j) : (C.owner (finCongr hB.symm j),C.owner (C.next (finCongr hB.symm j)))∈sides (face j)

def perimeter (hn : NormalizedCover d upperRadius) (h16 : C.count=16)
    (no : IsEmpty (OwnerFace d)) : Perimeter C h16 where
  face := (finCongr h16.symm).toEmbedding.trans
    ⟨Classification.ActualCentral.ordinary A, ordinary_inj A no⟩
  edge j := by
    let q := finCongr h16.symm j
    apply boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ])
    · exact ordinary_pair A q (Finset.mem_insert_self _ _)
    · exact ordinary_pair A q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def incoming (i : Fin A.rim.size) := Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i

def shift3 (a : Fin 16) : Fin 3 ↪ Fin 16 :=
  ⟨fun j => a+Fin.ofNat 16 j.val,by
    intro i j h
    have h' := congrArg Fin.val (add_left_cancel h)
    apply Fin.ext
    simpa only [Fin.ofNat,Nat.mod_eq_of_lt (i.isLt.trans (by decide : 3<16)),
      Nat.mod_eq_of_lt (j.isLt.trans (by decide : 3<16))] using h'⟩

def chain (a : Fin 16) := Finset.univ.map (shift3 a)

structure Original (R : Perimeter C h16) (i : Fin A.rim.size) where
  a : Fin 16
  cap : Cap h16 a
  center : cap.site=A.rim.vertex i
  faces (j : Fin 3) : cap.face j=R.face (shift3 a j)
  left : cap.left=A.rim.outsideFace (incoming A i)
  right : cap.right=A.rim.outsideFace i

theorem original (R : Perimeter C h16) (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ)
    (hp : PrivateWitnesses d σ) (Q : originalBlock A.root=interiorSites d) (no : IsEmpty (OwnerFace d))
    (i : Fin A.rim.size) (g3 : A.advance i=3) : Nonempty (Original A R i) := by
  let x := A.rim.vertex i
  let q := finCongr h16.symm
  let start := q.symm (A.ownerAt Q i 0)
  let e := shifted h16 start
  let tag (j : Fin 4) : Fin (A.advance i+1) := ⟨j.val,by omega⟩
  have nth (j : Fin 4) : e (Fin.ofNat 16 j.val)=A.ownerAt Q i (tag j) := by
    induction j using Fin.induction with
    | zero => simp [e,shifted,start,tag,q]
    | succ j ih =>
      have step : Fin.ofNat 16 j.succ.val=Fin.ofNat 16 j.castSucc.val+1 := by
        fin_cases j <;> rfl
      rw [step,←next_shift,ih]
      exact (A.ownerAt_next Q no i ⟨j.val,by omega⟩).symm
  have n (j : Fin 4) : VoronoiAdjacent d x (owner h16 start (Fin.ofNat 16 j.val)) := by
    have hit : C.owner (e (Fin.ofNat 16 j.val)) ∈
        Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d := by
      rw [(B16.Classification.ActualCentral.Frame.owner_neighbors A) Q i]
      exact Finset.mem_image.mpr ⟨tag j,Finset.mem_univ _,congrArg C.owner (nth j).symm⟩
    exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hit).1
  have xin : x∉unitBoundaryCells d := mem_interiorSites.mp
    (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)
  have cc (j : Fin 3) : Corner (R.face (shift3 start j)) (owner h16 start (Fin.ofNat 16 j.val))
      (owner h16 start (Fin.ofNat 16 (j.val+1))) x := by
    have add : Fin.ofNat 16 j.val+1=Fin.ofNat 16 (j.val+1) := by fin_cases j <;> rfl
    obtain ⟨f,K⟩ := ordered_triangle hn hs hp x xin (Fin.ofNat 16 j.val) (n j.castSucc) (add.symm ▸ n j.succ)
    rw [add] at K
    have L := R.edge (shift3 start j)
    change (owner h16 start (Fin.ofNat 16 j.val),C.owner (C.next (e (Fin.ofNat 16 j.val))))∈_ at L
    rw [next_shift,add] at L
    have E := directed_edge_unique hn _ _ _ L
      (show (owner h16 start (Fin.ofNat 16 j.val),owner h16 start (Fin.ofNat 16 (j.val+1)))∈sides f by
        rw [K.edges]; simp)
    exact E.symm ▸ K
  have first : owner h16 start 0=A.rim.support (incoming A i) := by
    change C.owner (e 0)=_
    rw [show e 0=A.ownerAt Q i 0 from nth 0,A.ownerAt_first,A.supportOwner_eq]
    rfl
  have last : owner h16 start 3=A.rim.support i := by
    have f := nth 3
    have eq : tag 3=Fin.last (A.advance i) := Fin.ext (by change 3=A.advance i; omega)
    change e 3=A.ownerAt Q i (tag 3) at f
    rw [eq,A.ownerAt_last] at f
    change C.owner (e 3)=_
    rw [f,A.supportOwner_eq]
  let cap : Cap h16 start := {
    site := x
    inner := xin
    face := fun j => R.face (shift3 start j)
    corner := cc
    left := A.rim.outsideFace (incoming A i)
    right := A.rim.outsideFace i
    lsite := by
      rw [A.rim.outside_vertices, incoming, Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rsite := by rw [A.rim.outside_vertices]; simp [x]
    lend := by rw [first,A.rim.outside_vertices]; simp
    rend := by rw [last,A.rim.outside_vertices]; simp }
  exact ⟨⟨start,cap,rfl,fun _ => rfl,rfl,rfl⟩⟩

theorem Original.disjoint {R : Perimeter C h16} {i j : Fin A.rim.size} (F : Original A R i)
    (G : Original A R j) (hn : i≠j) : Disjoint (chain F.a) (chain G.a) := by
  apply Finset.disjoint_left.mpr
  intro a hi hj
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hi
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hj
  have E : F.cap.face u=G.cap.face v := (F.faces u).trans ((congrArg R.face (hu.trans hv.symm)).trans (G.faces v).symm)
  have mem : G.cap.site∈(F.cap.face u).val := by rw [E,(G.cap.corner v).vertices]; simp
  have no (k : Fin 16) : G.cap.site≠owner h16 F.a k := fun he => G.cap.inner (he.symm ▸ C.owner_boundary _)
  rw [(F.cap.corner u).vertices] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  have same := (mem.resolve_left (no _)).resolve_left (no _)
  rw [F.center,G.center] at same
  exact hn (A.rim.vertex.injective same.symm)

theorem cost_bound (R : Perimeter C h16) (hn : NormalizedCover d upperRadius) :
    (∑ j : Fin 16, (ownerCost C (finCongr h16.symm j)-value (R.face j)))+
      (∑ i,loss (A.rim.outsideFace i))≤20*DiskCovering.N28.Lower.Minimality.OwnerEdgeTax.A := by
  let E : Fin 16 ⊕ Fin A.rim.size → VoronoiFace d := Sum.elim R.face A.rim.outsideFace
  have no (j : Fin 16) (i : Fin A.rim.size) : R.face j≠A.rim.outsideFace i := by
    intro eq
    obtain ⟨v,T⟩ := corner_of_edge hn _ (R.edge j)
    let O := finCongr h16.symm j
    have bound : ((R.face j).val∩interiorSites d)⊆{v} := by
      intro z hz
      obtain ⟨h,hz⟩ := Finset.mem_inter.mp hz
      rw [T.vertices] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      exact (h.resolve_left (fun hl => mem_interiorSites.mp hz (hl.symm ▸ C.owner_boundary O))).resolve_left
        (fun hl => mem_interiorSites.mp hz (hl.symm ▸ C.owner_boundary (C.next O)))
    have h1 := Finset.card_le_card bound
    rw [eq,A.outer_two_shell,Finset.card_pair (A.rim.consecutive_ne A.diagram.normalized i),Finset.card_singleton] at h1
    omega
  have inj : Function.Injective E := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (R.face.injective eq)
    · exact (no i j eq).elim
    · exact (no j i eq.symm).elim
    · exact congrArg Sum.inr (A.rimFace_injective eq)
  have H := excess hn (⟨E,inj⟩ : _ ↪ VoronoiFace d)
  have cnt := face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have f36 : (voronoiFaces d).card=36 := by omega
  simp only [Fintype.sum_sum_type,E,Sum.elim_inl,Sum.elim_inr,Function.Embedding.coeFn_mk,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,f36,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at H
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,(finCongr h16.symm).sum_comp (ownerCost C),total C hn]
  linarith only [H]

end
end DiskCovering.N28.Lower.Minimality.ThreeFan
