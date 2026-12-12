module

public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Geometry
public import DiskCovering.N28.Lower.Classification.ActualWord

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.FourStep
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Minimality.TwoSideCapacity Minimality.OwnerEdgeTax Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}
variable (A : Frame d σ C)

theorem excludes (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count)
    (F : Fin 4 ↪ VoronoiFace d) (y : Fin 28)
    (four : ∀ j : Fin 4,let i:=rotate h16 a (Fin.ofNat 16 j.val)
      Corner (F j) (C.owner i) (C.owner (C.next i)) y) : False := by
  let e:=rotate h16 a
  let p:=fun i=>point (d (C.owner (e i)))
  let y':=point (d y)
  let cost (i : Fin 16):=ownerCost C (e i)
  have step (i : Fin 16) : C.next (e i)=e (i+1) := rotated_next h16 a i
  have zero : Fin.ofNat 16 ((0 : Fin 4).val)=0 := by decide +kernel
  have three : Fin.ofNat 16 ((3 : Fin 4).val)=3 := by decide +kernel
  have last : (3 : Fin 16)+1=4 := by decide +kernel
  have near0 : sqDist (p 0) y'≤4 := by
    have v := (four 0).vertices
    change (F 0).val={C.owner (e (Fin.ofNat 16 ((0:Fin 4).val))),
      C.owner (C.next (e (Fin.ofNat 16 ((0:Fin 4).val)))),y} at v
    rw [zero] at v
    exact Minimality.TwoSideCapacity.scaled_side (f:=F 0) hn (by rw [v]; simp) (by rw [v]; simp)
  have near4 : sqDist (p 4) y'≤4 := by
    have v := (four 3).vertices
    change (F 3).val={C.owner (e (Fin.ofNat 16 ((3:Fin 4).val))),
      C.owner (C.next (e (Fin.ofNat 16 ((3:Fin 4).val)))),y} at v
    rw [three,step,last] at v
    exact Minimality.TwoSideCapacity.scaled_side (f:=F 3) hn (by rw [v]; simp) (by rw [v]; simp)
  have high:=cut_cost hn h16 a y' near0 near4
  have one (j : Fin 4) : value (F j)=faceArea (p (Fin.ofNat 16 j.val)) (p (Fin.ofNat 16 (j.val+1))) y' := by
    have nx : Fin.ofNat 16 j.val+1=Fin.ofNat 16 (j.val+1) := by fin_cases j <;> rfl
    have value := Minimality.TwoSideCapacity.scaled_area (four j)
    change _=faceArea (p (Fin.ofNat 16 j.val))
      (point (d (C.owner (C.next (e (Fin.ofNat 16 j.val)))))) y' at value
    rw [step,nx] at value
    exact value
  have relation : (∑ j,value (F j))=head4 cost-cross (p 0) (p 4)/2+faceArea (p 0) (p 4) y' := by
    have costAt (j : Fin 16) : cost j = cross (p j) (p (j+1))/2 := by
      change cross (p j) (point (d (C.owner (C.next (e j)))))/2 = _
      rw [step]
    have a0 : value (F 0)=faceArea (p 0) (p 1) y' := by
      simpa only [zero,show Fin.ofNat 16 ((0:Fin 4).val+1)=1 by decide +kernel] using one 0
    have a1 : value (F 1)=faceArea (p 1) (p 2) y' := one 1
    have a2 : value (F 2)=faceArea (p 2) (p 3) y' := one 2
    have a3 : value (F 3)=faceArea (p 3) (p 4) y' := one 3
    simp only [Fin.sum_univ_four,a0,a1,a2,a3,head4,costAt]
    have add0 : (0:Fin 16)+1=1 := by decide +kernel
    have add1 : (1:Fin 16)+1=2 := by decide +kernel
    have add2 : (2:Fin 16)+1=3 := by decide +kernel
    rw [add0,add1,add2,last]
    unfold faceArea cross
    ring
  have cap:=excess hn F
  have card : (voronoiFaces d).card=38:=by
    have h:=face_count C hn (show upperRadius<1/2 by norm_num [upperRadius,upperRadiusQ]); omega
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,card,nsmul_eq_mul] at cap
  have total : (∑ j,cost j)=∑ f : VoronoiFace d,value f:=(e.sum_comp (ownerCost C)).trans (Minimality.TwoSideCapacity.total C hn)
  rw [split16] at total
  change 34*Minimality.OwnerEdgeTax.A+1<out cost+cross (p 0) (p 4)/2-faceArea (p 0) (p 4) y' at high
  push_cast at cap
  linarith only [high,cap,relation,total]

theorem at_most_three (h16 : C.count=16) (hn : NormalizedCover d upperRadius) (ho : IsEmpty (OwnerFace d))
    (Q : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) : A.advance i≤3 := by
  by_contra! long
  let g:=A.advance i
  let start:=A.ownerAt Q i 0
  let e:=rotate h16 start
  let slot (j : Fin 5) : Fin (g+1) := ⟨j.val,by dsimp [g]; omega⟩
  have nth (j : Fin 5) : e (Fin.ofNat 16 j.val)=A.ownerAt Q i (slot j) := by
    induction j using Fin.induction with
    | zero =>
      change rotate h16 start (0 : Fin 16)=_
      exact rotate_zero h16 start
    | succ j ih =>
      have st : Fin.ofNat 16 j.succ.val=Fin.ofNat 16 j.castSucc.val+1 := by fin_cases j <;> rfl
      rw [st,←rotated_next,ih]
      exact (A.ownerAt_next Q ho i ⟨j.val,by have :=j.isLt; omega⟩).symm
  let F : Fin C.count ↪ VoronoiFace d := ⟨ordinary A, ordinary_inj A ho⟩
  have E (a : Fin C.count) : (C.owner a,C.owner (C.next a))∈sides (F a) :=
    boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) a (F a)
      (ordinary_pair A a (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))
      (ordinary_pair A a (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))
  let idx : Fin 4 ↪ Fin 16:=⟨fun j=>Fin.ofNat 16 j.val,fun i j h=>by
    apply Fin.ext
    have hi:=i.isLt; have hj:=j.isLt
    simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (show i.val<16 by omega),Nat.mod_eq_of_lt (show j.val<16 by omega)] using congrArg Fin.val h⟩
  let G:=(idx.trans e.toEmbedding).trans F
  apply excludes hn h16 start G (A.rim.vertex i)
  intro j
  let t : Fin (A.advance i) := ⟨j.val,by have :=j.isLt; omega⟩
  let a:=e (Fin.ofNat 16 j.val)
  let f:=A.middleFace i t
  have raw : f.val={A.rim.vertex i,C.owner (A.ownerAt Q i t.castSucc),C.owner (A.ownerAt Q i t.succ)} := by
    simp only [A.ownerAt_eq]
    exact (A.star i).face_vertices _
  have b : C.next a=A.ownerAt Q i t.succ := by
    rw [A.ownerAt_next Q ho i t]
    exact congrArg C.next (nth j.castSucc)
  have hv : f.val={A.rim.vertex i,C.owner a,C.owner (C.next a)} := by
    have first : a=A.ownerAt Q i t.castSucc := nth j.castSucc
    rw [raw,b,first]
  have dir := boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) a f
    (by rw [hv]; simp) (by rw [hv]; simp)
  have eq:=directed_edge_unique hn _ _ _ (E a) dir
  obtain ⟨w,K⟩:=corner_of_edge hn f dir
  have mem : w∈f.val := by rw [K.vertices]; simp
  rw [hv] at mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  have shell := mem.resolve_right (fun h => h.elim K.ib.symm K.ab.symm)
  exact eq.symm ▸ (shell ▸ K)

end
end DiskCovering.N28.Lower.B16.LowDegree.FourStep
