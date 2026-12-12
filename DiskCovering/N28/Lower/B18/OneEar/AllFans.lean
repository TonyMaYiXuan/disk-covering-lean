module

public import DiskCovering.N28.Lower.B18.OneEar.FanBounds

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Subfan
open Root (upperRadius)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier B16.OwnerCaps.RadialChain Classification.EarFanLedger
open DiskCovering.N28.Lower.B18.FourFan (rotate rotated_next rotate_zero)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open FourFan.Grid (P)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem retained (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (s : Classification.OuterEar.Steps A) :
    coord T h18 (A.ownerAt Q s.1 s.2.castSucc)≠1 ∧ coord T h18 (A.ownerAt Q s.1 s.2.succ)≠1 :=by
  by_cases cut:s=T.cut
  · subst s
    have a0:=(ear_pair T h18 hn).1
    rw [T.first,T.last,next_coord,next_coord,a0]
    decide
  obtain ⟨left,right,_⟩:=ordinary_face T h18 hn s cut
  rw [T.ordinary s cut,next_coord]
  exact ⟨right,(by decide : ∀ t:Fin 18,t≠0 → t+1≠1) _ left⟩

private def rest (c : Fin 18):=((tail c).erase 0).erase 1
private theorem positions : ∀ c : Fin 18,c≠1 → c+4≠1 →
    (∀ j:Fin 18,4≤j.val → c+j≠0 ∧ c+j≠1) ∨
      (tail c=insert 0 (insert 1 (rest c)) ∧ (rest c).card=12) :=by decide +kernel

variable {i : Fin A.rim.size} (W : Window T i)
include W in
theorem exclude (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) : False :=by
  let c:=offset T W h18
  let a:=start T W
  let v:=price T h18 hn
  let f:=cost T h18 hn
  have ord : W.first.val<W.last.val :=by
    by_contra! no
    have eq : W.first=W.last:=Fin.ext (Nat.le_antisymm W.ordered no)
    have bad:=W.span
    rw [eq] at bad
    omega
  let l : Fin (A.advance i):=⟨W.first.val,by have:=W.last.isLt; omega⟩
  let r : Fin (A.advance i):=⟨W.last.val-1,by have:=W.last.isLt; omega⟩
  have ls:l.castSucc=W.first:=Fin.ext rfl
  have rs:r.succ=W.last:=Fin.ext (by change W.last.val-1+1=W.last.val; omega)
  have c0 : c≠1 :=by
    have x:=(retained T h18 hn ⟨i,l⟩).1
    change coord T h18 (A.ownerAt Q i l.castSucc) ≠ 1 at x
    rw [ls] at x
    exact x
  have c4 : c+4≠1 :=by
    have x:=(retained T h18 hn ⟨i,r⟩).2
    change coord T h18 (A.ownerAt Q i r.succ)≠1 at x
    rw [rs,original_end T W,relative] at x
    exact x
  rcases positions c c0 c4 with inner|⟨decomp,size⟩
  · let e:=rotate h18 a
    have cap:=window_cost T W h18 hn
    obtain ⟨n0,n4⟩:=rods T W hn
    have init : rotate h18 a 0=visit a 0:= (visit_eq h18 a 0).symm
    have last : rotate h18 a 4=visit a 4:= (visit_eq h18 a 4).symm
    apply DiskCovering.N28.Lower.B18.FourFan.impossible hn h18 a (A.rim.vertex i) (fun j=>v (c+j))
    · intro j high
      have p:=inner j high
      refine ⟨B17.FourCut.row hn (e j),B17.FourCut.row_edge hn (e j),?_⟩
      simp only [v,price,DiskCovering.N28.Lower.B18.OneEar.Budget.face,p.1,p.2,ite_false]
      rw [readAt T W h18 j]
    · exact
        (Equiv.sum_comp (Equiv.addLeft c) v).le.trans (budget T h18 one hn)
    · simpa only [win,init,last,node] using cap
    · simpa only [node,init] using n0
    · simpa only [node,last] using n4
  · have a0:0∉rest c:=by simp [rest]
    have a1:1∉rest c:=by simp [rest]
    have paid : (-(12:ℝ)*(474/1000))≤∑ j∈rest c,f j :=by
      have h:=Finset.sum_le_sum (s:=rest c) (fun j hj=>ordinary_lower T h18 hn j
        (fun same=>a0 (same ▸ hj)) (fun same=>a1 (same ▸ hj)))
      simpa [size,f,nsmul_eq_mul] using h
    have eq : (∑ j∈tail c,f j)=f 0+f 1+∑ j∈rest c,f j :=by
      rw [decomp,Finset.sum_insert (by simp [a0]),Finset.sum_insert a1,add_assoc]
    have win' : 4*Minimality.OwnerEdgeTax.A-578/100<win c f:=fan_lower T W h18 hn
    have seam' : Minimality.OwnerEdgeTax.A-161/100≤f 0+f 1:=seam_lower T h18 hn
    have total := budget T h18 one hn
    have turns' := turns T h18 hn
    have whole:(∑ j,f j)=(∑ j,v j)-(P:ℝ)*∑ j,deltaAt T h18 j :=by
      simp only [f,v,cost,Finset.sum_sub_distrib,Finset.mul_sum]
    have F:=finite_sum c f
    rw [eq,whole,turns'] at F
    have large:=DiskCovering.N28.Lower.B18.OneEar.FourPrices.incompatible (regular:=∑ j∈rest c,f j)
      (cut:=f 0+f 1-Minimality.OwnerEdgeTax.A) (cap:=win c f-4*Minimality.OwnerEdgeTax.A)
      paid (by linarith only [seam']) (by linarith only [win']) rfl
    linarith only [F,total,large]

theorem max_three (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    ∀ i,T.advances i≤3 :=by
  intro i
  by_contra! long
  obtain ⟨W⟩:=choose T i long
  exact exclude T W h18 one hn

include T in
theorem no_nine (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (h9 : A.rim.size=9)
    (hd : (deepSites d).card=1) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) : False :=by
  exact DiskCovering.N28.Lower.B18.OneEar.Actual.excluded A h18 h9 hd one hu hn T (max_three T h18 one hn) (DiskCovering.N28.Lower.B18.OneEar.Budget.degree T h18 one hn h9 hd)
end
end DiskCovering.N28.Lower.B18.OneEar.Subfan
