module

public import DiskCovering.N29.Lower.B15.Four.TracedAnnulus
public import DiskCovering.N29.Lower.B15.Four.AnnulusFirst
meta import DiskCovering.N29.Lower.B15.Four.TracedAnnulus
meta import DiskCovering.N29.Lower.B15.Four.AnnulusFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Reading area total)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S index)
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open scoped BigOperators Classical
noncomputable section

theorem polygon_order (u : S→Point) (s : Bool) (a : S) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon (fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient s (u (shift s a i)))=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon u:=by
  let h:=if s then a-1 else a
  let e:=eqv s h
  have each (i : S) :
      cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient s (u (shift s a i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient s (u (shift s a (i+1))))=cross (u (e i)) (u (e i+1)):=by
    change _=cross (u (shift s h i)) (u (shift s h i+1))
    cases s
    · simp [h,shift,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,add_assoc]
    · have pair := (by decide : ∀ (a i : S),shift true (a-1) i+1=shift true a i ∧
          shift true (a-1) i=shift true a (i+1)) a i
      change _=cross (u (shift true (a-1) i)) (u (shift true (a-1) i+1))
      rw [pair.1,pair.2]
      simp only [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,ite_true,cross]
      ring
  unfold DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon
  simp_rw [each]
  rw [e.sum_comp (fun i=>cross (u i) (u (i+1)))]

theorem area_of_rods (z : V→Point) {r : ℝ}
    (h : ∀ e : Rod,sqDist (z (co (labelAt e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon (fun i=>z (shellSite i))≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap:ℝ)*r^2:=by
  have index : ∀ (j : Fin 16) (x : Fin 14),x∈faceAt j → ∃ e : Rod,labelAt e=x ∧ e.val/3=j.val:=by native_decide
  let y:=z ∘ co
  have source (t) (ht : t∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.centralRows) : ∃ w,∀ x∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes t,sqDist (y x) w≤r^2:=by
    obtain ⟨j,eq⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.core_table.2.1 _ ht
    refine ⟨z (witnessId j),?_⟩
    intro x hm
    obtain ⟨e,id,which⟩:=index j x (eq ▸ hm)
    have yes : (⟨e.val/3,by omega⟩:Fin 16)=j:=Fin.ext which
    simpa only [y,Function.comp_apply,id,yes] using h e
  have bound:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.triangle_bill y _ source
  have total:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.cancel_sum y (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.centralRows.flatMap DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.rim shellId true) []
  rw [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.core_table.2.2] at total
  have add (a b : List (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14)) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y (a++b)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y a+DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y b:=by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral]
  simp only [add,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary_value,ite_true,show DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y []=0 from rfl,add_zero] at total
  rw [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.core_table.1] at bound
  change DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon (y∘shellId)≤_
  norm_num only [Nat.cast_ofNat,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap,Rat.cast_mul,Rat.cast_ofNat] at bound ⊢
  linarith only [bound,total]

/-- All four homogeneous bounds and their original joint certificate may be
used on the same outer chart. Each physical rod uses a witness of its face. -/
theorem invoice {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {v : S→Fin n} (M : CappedMinimum 29 n r d) (B : Census.Index.Reading 6131 D Q)
    (u : S→Point) (s t f : Bool) (a b : S) (src : ∀ i,B.site (shellId i)=v (shift s a i))
    (ann : ∀ i,u i=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (shift t b i)))) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon u≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap:ℝ)*r^2 ∧
    (∀ k,checked k=true → raw k u≤(den.get k:ℝ)*r^2) ∧
    ∀ k,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCheck k=true →
      (∑ i : PortIndex,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k i:ℝ)/(den.get i:ℝ)*raw i u)≤(∑ i : PortIndex,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k i:ℝ))*r^2:=by
  obtain ⟨z,terms,⟨rev,start,aligned⟩,legs⟩:=same_shell B M s t f a b src u ann
  have area:=area_of_rods z legs
  simp_rw [aligned] at area
  rw [polygon_order] at area
  exact ⟨area,fun k ok=>(terms k) ▸ upper k ok z legs,fun k ok=>DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.liftedBudget k ok z u terms legs⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
