module

public import DiskCovering.N29.Lower.B15.K10.ExtendedPort
meta import DiskCovering.N29.Lower.B15.K10.ExtendedPort

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Extended
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (area total)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (Edge boundary central faces graph outer shellId witness)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port (PortIndex Rod V bonds co den faceAt form labelAt mass shellSite shellTerms shift sums witnessId)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S address index)
open Geometry.Basic (dot vsub)
open Geometry.Rod (orient)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Twelve.Receiver.BridgeLeaf
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped Classical BigOperators
noncomputable section
theorem grounded (I : Disk) (k : PortIndex) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt I e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    let z' := fun i=>vsub (z i) (z (shellSite 0))
    z' (shellSite 0)=(0,0) ∧ value z' (bonds I k)≤(mass I k:ℝ)*r^2 ∧
    value z' (shellTerms k)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k (fun i=>z (shellSite i)) := by
  let p:=z (shellSite 0)
  let z' := fun i=>vsub (z i) p
  have pin : z' (shellSite 0)=(0,0) := by ext <;> simp [z',p,vsub]
  have lengths (i j : V) : sqDist (z' i) (z' j)=sqDist (z i) (z j) := by dsimp [z',vsub,sqDist];ring
  have star : value z' (bonds I k)≤(mass I k:ℝ)*r^2 := by
    simp only [bonds,value_all,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_natCast,lengths]
    simp only [mass,Nat.cast_sum,Finset.sum_mul]
    exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left (legs e) (Nat.cast_nonneg _))
  have term : value z' (shellTerms k)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k (fun i=>z (shellSite i)) := by
    simp only [shellTerms,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_intCast,Rat.cast_neg,
      neg_mul,←sub_eq_add_neg]
    exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shift k (fun i=>z (shellSite i)) p
  exact ⟨pin,star,term⟩

theorem upper (I : Disk) (k : PortIndex) (z : V→Point) {r : ℝ}
    (legs : ∀ e : Rod,sqDist (z (co (labelAt I e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k (fun i=>z (shellSite i))≤(den.get k:ℝ)*r^2 := by
  let z':=fun i=>vsub (z i) (z (shellSite 0))
  obtain ⟨pin,star,term⟩:=grounded I k z legs
  have hk := (of_decide_eq_true (all_disks I)).2.2.2.2 k
  have non:=DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.nonnegative (L:=form I k) hk.2 z'
  change z' (shellSite 0)=(0,0) at pin
  change value z' (shellTerms k)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k (fun i=>z (shellSite i)) at term
  simp only [form,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin,term,Rat.cast_neg,Rat.cast_natCast] at non
  have zero : dot (0,0) (0,0)=0 := by norm_num [dot]
  rw [zero,add_zero] at non
  have cash:=mul_le_mul_of_nonneg_left star (Nat.cast_nonneg (den.get k) : 0≤(den.get k:ℝ))
  have positive : 0<(mass I k:ℝ) := by exact_mod_cast hk.1
  apply (mul_le_mul_iff_left₀ positive).mp
  nlinarith only [non,cash]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
theorem lift (I : Disk) (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (address I))) (M : CappedMinimum 29 n r d) (τ : Point→Point)
    (isom : ∀ a b,sqDist (τ a) (τ b)=sqDist a b) :
    ∃ z : V→Point,(∀ i,z (shellSite i)=τ (d (B.site (shellId i)))) ∧
      ∀ e : Rod,sqDist (z (co (labelAt I e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2:=by
  have realFace (i : Fin 16) : (faceAt I i).image B.site∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q:=
    B.faces ▸ Finset.mem_image_of_mem _ ((labelled I) ▸ Finset.mem_image_of_mem (faceAt I) (Finset.mem_univ i))
  have source (i : Fin 16):=D.face_rods M.covering (Finset.mem_filter.mp (realFace i)).1
  choose witness _ cost using source
  let z : V→Point:=fun i=>if h : i.val<14 then τ (d (B.site ⟨i.val,h⟩)) else τ (witness ⟨i.val-14,by omega⟩)
  have src (i) : z (co i)=τ (d (B.site i)):=by simp [z,co,i.isLt]
  have endpt (i) : z (witnessId i)=τ (witness i):=by simp [z,witnessId]
  refine ⟨z,fun i=>src _,?_⟩
  intro e
  let h : Fin 16:=⟨e.val/3,by omega⟩
  have sel : labelAt I e∈faceAt I h:=by dsimp [labelAt,faceAt,face,h];split_ifs <;> simp
  rw [src,endpt,isom]
  exact (cost h _ (Finset.mem_image_of_mem B.site sel)).1

/-- Separate cyclic starts and both directions are retained on the actual annulus
and the central graph. Reflecting the *entire* central chart preserves its
48 rods and compensates for reversing the skew signed coefficient. -/
theorem same_shell (I : Disk) {v : S→Fin n} (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (address I))) (M : CappedMinimum 29 n r d)
    (s t f : Bool) (a b : S) (source : ∀ i,B.site (shellId i)=v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift s a i))
    (u : S→Point) (outer : ∀ i,u i=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t b i)))) :
    ∃ z : V→Point,(∀ k,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k (fun i=>z (shellSite i))=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw k u) ∧
      (∃ rev : Bool,∃ start : S,∀ i,z (shellSite i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (u (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift rev start i))) ∧
      ∀ e : Rod,sqDist (z (co (labelAt I e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2:=by
  have compose : ∀ (s t : Bool) (a b : S),∃ rev : Bool,∃ start : S,∀ i,
      DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift s a i=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t b (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift rev start i):=by native_decide
  obtain ⟨rev,start,eq⟩:=compose s t a b
  obtain ⟨z,shell,legs⟩:=lift I B M (fun x=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f x)) (fun x y=>by rw [dist_orient,dist_orient])
  have aligned (i) : z (shellSite i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (u (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift rev start i)):=by rw [shell,source,eq,outer]
  exact ⟨z,fun k=>by simpa only [aligned] using DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.covariant k u rev start,⟨rev,start,aligned⟩,legs⟩

theorem area_of_rods (I : Disk) (z : V→Point) {r : ℝ}
    (h : ∀ e : Rod,sqDist (z (co (labelAt I e))) (z (witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon (fun i=>z (shellSite i))≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap:ℝ)*r^2:=by
  have index : ∀ (j : Fin 16) (x : Fin 14),x∈faceAt I j → ∃ e : Rod,labelAt I e=x ∧ e.val/3=j.val:=(of_decide_eq_true (all_disks I)).2.2.2.1
  let y:=z ∘ co
  have source (t) (ht : t∈(rows I)) : ∃ w,∀ x∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.nodes t,sqDist (y x) w≤r^2:=by
    obtain ⟨j,eq⟩:=(of_decide_eq_true (all_disks I)).2.1 _ ht
    refine ⟨z (witnessId j),?_⟩
    intro x hm
    obtain ⟨e,id,which⟩:=index j x (eq ▸ hm)
    have yes : (⟨e.val/3,by omega⟩:Fin 16)=j:=Fin.ext which
    simpa only [y,Function.comp_apply,id,yes] using h e
  have bound:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.triangle_bill y _ source
  have total:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.cancel_sum y ((rows I).flatMap DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary++DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.rim shellId true) []
  rw [(of_decide_eq_true (all_disks I)).2.2.1] at total
  have add (a b : List (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Edge 14)) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y (a++b)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y a+DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y b:=by simp [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral]
  simp only [add,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.boundary_value,ite_true,show DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.integral y []=0 from rfl,add_zero] at total
  rw [(of_decide_eq_true (all_disks I)).1] at bound
  change DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon (y∘shellId)≤_
  norm_num only [Nat.cast_ofNat,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap,Rat.cast_mul,Rat.cast_ofNat] at bound ⊢
  linarith only [bound,total]

theorem invoice (I : Disk) {v : S→Fin n} (M : CappedMinimum 29 n r d) (B : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph (address I)))
    (u : S→Point) (s t f : Bool) (a b : S) (src : ∀ i,B.site (shellId i)=v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift s a i))
    (ann : ∀ i,u i=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.shift t b i)))) :
    DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.polygon u≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coreCap:ℝ)*r^2 ∧
    ∀ k : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Key, (∑ j : PortIndex,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k j:ℝ)/(den.get j:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw j u)≤(∑ j : PortIndex,(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k j:ℝ))*r^2:=by
  obtain ⟨z,terms,⟨rev,start,aligned⟩,legs⟩:=same_shell I B M s t f a b src u ann
  have area:=area_of_rods I z legs
  simp_rw [aligned] at area
  rw [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align.polygon_order] at area
  refine ⟨area,?_⟩
  intro k
  have pay (j : PortIndex) : (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k j:ℝ)/(den.get j:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw j u ≤ (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k j:ℝ)*r^2 := by
    have cap := upper I j z legs
    rw [terms j] at cap
    have nn : 0≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin k j:ℝ) := by unfold DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.portCoin DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.coin; positivity
    have hd : 0 < (den.get j:ℝ) := by exact_mod_cast (sums j).2.1
    have h:=mul_le_mul_of_nonneg_left cap (div_nonneg nn hd.le)
    convert h using 1; field_simp [hd.ne']
  simpa only [Finset.sum_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay j)

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Extended
