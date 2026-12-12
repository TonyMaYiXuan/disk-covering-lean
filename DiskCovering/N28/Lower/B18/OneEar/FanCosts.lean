module

public import DiskCovering.N28.Lower.B18.OneEar.FourPrices
public import DiskCovering.N28.Lower.B18.FourFanCut

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Subfan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier B16.OwnerCaps.RadialChain Classification.EarFanLedger
open DiskCovering.N28.Lower.B18.FourFan (rotate rotated_next rotate_zero rad)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.Radial.BoundaryCenterWinding Geometry.Radial.BoundaryFaceOrientation
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
  {i : Fin A.rim.size} (W : Window T i)

theorem visit_eq (h18 : C.count=18) (a : Fin C.count) (j : Fin 18) : visit a j.val=rotate h18 a j :=by
  induction j using Fin.induction with
  | zero=>simpa only [visit,Fin.val_zero,Function.iterate_zero_apply] using (rotate_zero h18 a).symm
  | succ j ih =>
    rw [Fin.val_succ,visit_succ,show j.val=j.castSucc.val from rfl,ih,rotated_next]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
    omega

def price (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (j : Fin 18) :=
  ownerCost C (rotate h18 T.start j)+Minimality.OwnerEdgeTax.A-value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn j)
def deltaAt (h18 : C.count=18) (j : Fin 18):=delta C (rotate h18 T.start j)
def offset (h18 : C.count=18) :=coord T h18 (start T W)
def win (c : Fin 18) (f : Fin 18→ℝ) :=DiskCovering.N28.Lower.B18.FourFan.head4 (fun j=>f (c+j))
def tail (c : Fin 18) : Finset (Fin 18):=Finset.univ.filter (fun j=>4≤(j-c).val)

theorem finite_sum (c : Fin 18) (f : Fin 18→ℝ) : (∑ j,f j)=win c f+∑ j∈tail c,f j :=by
  let e:=Equiv.addLeft c
  let core:=Finset.univ.filter (fun j:Fin 18=>j.val<4)
  have split:=Finset.sum_filter_add_sum_filter_not Finset.univ (fun j:Fin 18=>j.val<4) (fun j=>f (e j))
  rw [show (∑ j, f (e j)) = ∑ j, f j from Equiv.sum_comp e f] at split
  have packed:(∑ j∈core,f (e j))=win c f:=by
    have small : core={0,1,2,3}:=by decide
    simp [small,e,win,DiskCovering.N28.Lower.B18.FourFan.head4,add_assoc]
  have outside : (∑ j ∈ Finset.univ.filter (fun j : Fin 18 => ¬ j.val < 4), f (e j)) = ∑ j ∈ tail c, f j :=
    Finset.sum_bij' (s:=Finset.univ.filter (fun j:Fin 18=>¬j.val<4)) (t:=tail c)
    (fun j _=>e j) (fun j _=>e.symm j)
    (fun j h=>by simpa [e,tail,not_lt] using h)
    (fun j h=>by simpa [e,tail,not_lt,sub_eq_add_neg,add_comm] using h)
    (fun j _=>e.symm_apply_apply j) (fun j _=>e.apply_symm_apply j) (fun _ _ => rfl)
  change (∑ j∈core,f (e j))+_= _ at split
  rw [packed,outside] at split
  exact split.symm

theorem budget (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    (∑ j,price T h18 hn j)≤36*Minimality.OwnerEdgeTax.A :=by
  let g:=fun j:Fin 18=>DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn j
  have cap:=excess hn (⟨g,DiskCovering.N28.Lower.B18.OneEar.Budget.family T h18 one hn⟩ : Fin 18 ↪ VoronoiFace d)
  have sz : Fintype.card (VoronoiFace d)=36:=by
    rw [Fintype.card_coe]; have H:=face_count C hn (by norm_num [upperRadius,upperRadiusQ]); omega
  simp only [price,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,(rotate h18 T.start).sum_comp (ownerCost C),total C hn]
  simp only [Function.Embedding.coeFn_mk,g,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,sz,nsmul_eq_mul] at cap
  norm_num only [Nat.cast_ofNat] at cap ⊢
  linarith only [cap]

theorem turns (h18 : C.count=18) (hn : NormalizedCover d upperRadius): (∑ j,deltaAt T h18 j)=2*Real.pi :=by
  unfold deltaAt
  rw [(rotate h18 T.start).sum_comp]
  simp only [delta,←Finset.mul_sum]
  have turns : (∑ i, Classification.OwnerJensen.edgeTurn C i) = 1 :=
    boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
  rw [turns, mul_one]

theorem readAt (h18 : C.count=18) (j : Fin 18) :
    rotate h18 T.start (offset T W h18+j)=rotate h18 (start T W) j:=by
  rw [←visit_eq h18 (start T W) j]
  have eq:=relative T h18 (start T W) j.val
  rw [Fin.cast_val_eq_self] at eq
  exact (congrArg (rotate h18 T.start) eq.symm).trans (Equiv.apply_symm_apply _ _)

theorem four_turn (h18 : C.count=18): win (offset T W h18) (deltaAt T h18)=turn (start T W) 4 :=by
  have j (k : Fin 18):deltaAt T h18 (offset T W h18+k)=delta C (visit (start T W) k.val):=by
    unfold deltaAt; rw [readAt,visit_eq h18]
  unfold win DiskCovering.N28.Lower.B18.FourFan.head4 turn
  simp only [j,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  rfl

theorem window_cost (h18 : C.count=18) (hn : NormalizedCover d upperRadius) :
    let a:=start T W
    let s:=point (d (A.rim.vertex i))
    win (offset T W h18) (price T h18 hn)=4*Minimality.OwnerEdgeTax.A+
      cross (node a 0) (node a 4)/2-faceArea (node a 0) (node a 4) s :=by
  let c:=offset T W h18
  let a:=start T W
  let s:=point (d (A.rim.vertex i))
  let g:=fun j:Fin 18=>value (DiskCovering.N28.Lower.B18.OneEar.Budget.face T h18 hn (c+j))
  have pay:=physical_area T h18 hn W
  change (∑ t∈Finset.range 4,g (t:Fin 18))=∑ t∈Finset.range 4,triangles a s t at pay
  have edge (j : Fin 18) : ownerCost C (rotate h18 T.start (c+j))=cross (node a j.val) (node a (j.val+1))/2:=by
    rw [readAt,←visit_eq]
    unfold ownerCost node
    rw [visit_succ]
  change DiskCovering.N28.Lower.B18.FourFan.head4 (fun j=>price T h18 hn (c+j))=_
  simp only [DiskCovering.N28.Lower.B18.FourFan.head4,price,edge]
  change _-g 0+(_-g 1)+(_-g 2)+(_-g 3)=
    4 * Minimality.OwnerEdgeTax.A + cross (node a 0) (node a 4) / 2 - faceArea (node a 0) (node a 4) s
  simp only [show ((0 : Fin 18) : Nat) = 0 from rfl, show ((1 : Fin 18) : Nat) = 1 from rfl,
    show ((2 : Fin 18) : Nat) = 2 from rfl, show ((3 : Fin 18) : Nat) = 3 from rfl]
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.cast_succ,Nat.cast_zero] at pay
  norm_num only [Fin.isValue,Nat.reduceAdd,Fin.reduceAdd] at pay ⊢
  dsimp only [triangles,faceArea,cross] at pay ⊢
  linarith only [pay]

end
end DiskCovering.N28.Lower.B18.OneEar.Subfan
