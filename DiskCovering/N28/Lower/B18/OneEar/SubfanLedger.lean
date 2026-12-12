module

public import DiskCovering.N28.Lower.B18.OneEar.Subfan

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Subfan
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier B16.OwnerCaps.RadialChain Classification.EarFanLedger
open DiskCovering.N28.Lower.B18.FourFan (rotate rotated_next rotate_zero)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open B17.FourCut (row row_edge)
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

def coord (h18 : C.count=18) (a : Fin C.count) : Fin 18 := (rotate h18 T.start).symm a
theorem next_coord (h18 : C.count=18) (a : Fin C.count) : coord T h18 (C.next a)=coord T h18 a+1 :=by
  apply (rotate h18 T.start).injective
  simp only [coord,Equiv.apply_symm_apply,←rotated_next]

theorem relative (h18 : C.count=18) (a : Fin C.count) (n : Nat) :
    coord T h18 (visit a n)=coord T h18 a+(n:Fin 18) :=by
  induction n with
  | zero=>simp [visit]
  | succ n ih=>rw [visit_succ,next_coord,ih,Nat.cast_succ,add_assoc]

theorem ordinary_face (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (s : Classification.OuterEar.Steps A) (ne : s≠T.cut) :
    let a:=A.ownerAt Q s.1 s.2.castSucc
    let j:=coord T h18 a
    j≠0 ∧ j≠1 ∧ DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn j=A.middleFace s.1 s.2 :=by
  let a:=A.ownerAt Q s.1 s.2.castSucc
  let f:=A.middleFace s.1 s.2
  let j:=coord T h18 a
  have side : (C.owner a,C.owner (C.next a))∈sides f:=by
    have k:=Classification.OuterEar.middle_directed A Q s
    simpa only [T.ordinary s ne] using k
  have distinct (u : Fin C.count) (e : a=u) (l : C.owner u∈E.val.val) (r : C.owner (C.next u)∈E.val.val) : False:=by
    have ear:=boundary_face_directed C hn (by norm_num [upperRadius,upperRadiusQ]) u E.val l r
    rw [←e] at ear
    have same:=directed_edge_unique hn _ _ _ side ear
    have filled : f.val ⊆ unitBoundaryCells d := same.symm ▸ E.property
    exact Classification.OuterEar.not_all A Q s filled
  have undo : rotate h18 T.start j=a :=Equiv.apply_symm_apply _ _
  have o : j≠0:=by
    intro hh
    have e:=undo.symm.trans ((congrArg (rotate h18 T.start) hh).trans (rotate_zero h18 T.start))
    exact distinct _ e (by rw [T.ear];simp) (by rw [T.ear];simp)
  have t : j≠1:=by
    intro hh
    have at1 : rotate h18 T.start 1=C.next T.start :=
      (rotated_next h18 T.start 0).symm.trans (congrArg C.next (rotate_zero h18 T.start))
    have e:=undo.symm.trans ((congrArg (rotate h18 T.start) hh).trans at1)
    exact distinct _ e (by rw [T.ear];simp) (by rw [T.ear];simp)
  refine ⟨o,t,?_⟩
  change DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn j=f
  simp only [DiskCovering.N28.Lower.B18.OneEar.Budget.face,o,t,ite_false,undo]
  exact directed_edge_unique hn _ _ _ (row_edge hn a) side

theorem ear_pair (h18 : C.count=18) (hn : NormalizedCover d upperRadius) :
    coord T h18 T.start=0 ∧ DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn 0=E.val ∧ DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn 1=DiskCovering.N28.Lower.B18.OneEar.Budget.seam T :=by
  refine ⟨(rotate h18 T.start).injective ?_,rfl,by simp [DiskCovering.N28.Lower.B18.OneEar.Budget.face]⟩
  simp only [coord,Equiv.apply_symm_apply,rotate_zero]

/-- Each prefix is read in the original eighteen labelled faces. At the
seam one retained step consumes the ear and the incident SOO together. -/
theorem prefix_faces (h18 : C.count=18) (hn : NormalizedCover d upperRadius)
    (i : Fin A.rim.size) (n : Nat) (bound : n≤A.advance i) :
    let j:=coord T h18 (base A i)
    (∑ t∈Finset.range (T.ownerPrefix i n),value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn (j+(t:Fin 18))))=
      (∑ t∈Finset.range n,middle A i t)+(if i=T.cut.1 ∧ T.cut.2.val<n then value E.val else 0) :=by
  let j:=coord T h18 (base A i)
  let f:=fun (v : Fin 18)=>value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn v)
  change (∑ t∈Finset.range (T.ownerPrefix i n),f (j+(t:Fin 18)))=_
  induction n with
  | zero=>simp [Classification.OuterEar.Reading.ownerPrefix]
  | succ n ih=>
    have prev:=ih (by omega)
    let t : Fin (A.advance i):=⟨n,by omega⟩
    let s : Classification.OuterEar.Steps A:=⟨i,t⟩
    have first : coord T h18 (A.ownerAt Q i t.castSucc)=j+(T.ownerPrefix i n:Fin 18):=by
      rw [T.owner_at]; exact relative T h18 _ _
    have mid : middle A i n=value (A.middleFace i t):=by simp [middle,t,show n<A.advance i by omega]
    by_cases cut:s=T.cut
    · have eq:=(Classification.OuterEar.Reading.step_eq s T.cut).mp cut
      have eq1:i=T.cut.1:=eq.1
      have eq2:n=T.cut.2.val:=eq.2
      have a : A.ownerAt Q i t.castSucc=T.start:=
        (congrArg (fun u : Classification.OuterEar.Steps A=>A.ownerAt Q u.1 u.2.castSucc) cut).trans T.first
      have m : A.middleFace i t=DiskCovering.N28.Lower.B18.OneEar.Budget.seam T:=congrArg (fun u : Classification.OuterEar.Steps A=>A.middleFace u.1 u.2) cut
      obtain ⟨at0,f0,f1⟩:=ear_pair T h18 hn
      rw [a,at0] at first
      have pre:T.ownerPrefix i n=n:=by simp [Classification.OuterEar.Reading.ownerPrefix,eq1,eq2]
      have end':T.ownerPrefix i (n+1)=n+2:=by simp [Classification.OuterEar.Reading.ownerPrefix,eq1,eq2]
      rw [pre] at first prev
      rw [end',Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ _ n,prev,mid,m]
      simp only [Nat.cast_succ,←add_assoc,←first,zero_add,f,f0,f1,eq1,←eq2,
        lt_self_iff_false,Nat.lt_succ_self,and_self,ite_false,ite_true,and_false,add_zero]
      ring
    · have e:=ordinary_face T h18 hn s cut
      have here:f (j+(T.ownerPrefix i n:Fin 18))=middle A i n :=by
        rw [←first,mid]; exact congrArg value e.2.2
      have off : ¬(i=T.cut.1 ∧ T.cut.2.val=n):=fun h=>cut ((Classification.OuterEar.Reading.step_eq s T.cut).mpr ⟨h.1,h.2.symm⟩)
      have next : T.ownerPrefix i (n+1)=T.ownerPrefix i n+1:=by unfold Classification.OuterEar.Reading.ownerPrefix; split_ifs <;> omega
      have same:(i=T.cut.1 ∧ T.cut.2.val<n+1) ↔ (i=T.cut.1 ∧ T.cut.2.val<n):=by omega
      rw [next,Finset.sum_range_succ,Finset.sum_range_succ _ n,prev,here,if_congr same rfl rfl]
      ring

theorem physical_area (h18 : C.count=18) (hn : NormalizedCover d upperRadius)
    {i : Fin A.rim.size} (W : Window T i) :
    (∑ t∈Finset.range 4,value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn (coord T h18 (start T W)+(t:Fin 18))))=
      ∑ t∈Finset.range 4,triangles (start T W) (point (d (A.rim.vertex i))) t :=by
  let b:=base A i
  let p:=T.ownerPrefix i W.first.val
  let s:=point (d (A.rim.vertex i))
  have full (k : Fin (A.advance i+1)) :=
    (prefix_faces T h18 hn i k.val (by omega)).trans (prefix_polygon A T i k.val (by omega)).symm
  have left:=full W.first
  have right:=full W.last
  rw [W.span,Finset.sum_range_add,Finset.sum_range_add] at right
  have j : coord T h18 (start T W)=coord T h18 b+(p:Fin 18):=by
    rw [start,T.owner_at]; exact relative T h18 b p
  have jump (n) : node b (p+n)=node (start T W) n :=by
    unfold node visit start
    rw [Nat.add_comm p n,Function.iterate_add_apply,T.owner_at]
    rfl
  have tr (n) : triangles b s (p+n)=triangles (start T W) s n :=by
    simp only [triangles,Nat.add_assoc,jump]
  simp only [Nat.cast_add,←add_assoc] at right
  rw [left] at right
  apply add_left_cancel at right
  change (∑ t ∈ Finset.range 4, value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn (coord T h18 b + (p : Fin 18) + (t : Fin 18)))) =
    ∑ t ∈ Finset.range 4, triangles b s (p+t) at right
  rw [j]
  simpa only [tr] using right

end
end DiskCovering.N28.Lower.B18.OneEar.Subfan
