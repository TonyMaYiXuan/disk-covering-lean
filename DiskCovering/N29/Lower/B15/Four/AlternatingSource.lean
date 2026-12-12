module

public import DiskCovering.N29.Lower.B15.Four.AlternatingChart

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O Reading ownerAt parity read)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside offset oldOwner outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S gAt table)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open Port.Align (shift)
open Fin.NatCast
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : S→Fin n}

theorem chart (q14 : Q.card=14) (label : Fin 14 ↪ Fin n)
    (rim : ∀ j,label (shellId j)∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.shellSet D Q) (deep : ∀ j,label (deepId j)∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.deepSet D Q)
    {U : Placement (gAt 59) r} (C : Drawing D Q U) (s t : Bool) (a l : S)
    (src : ∀ i,label (shellId i)=v (shift s a i))
    (ann : ∀ i,U.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (shift t l i)))) :
    ∃ (b : Bit) (f : Bool) (h : S),scan s t a l f h b=true ∧ ∃ (W : Placement (gAt 59) r)
      (E : Drawing D Q W),E.label=(embed b).trans label:=by
  obtain ⟨f,h,b,ok⟩:=full s t a l
  obtain ⟨old,g⟩:=of_decide_eq_true ok
  obtain ⟨W,ins,out⟩:=anew U f h old
  let τ :=(embed b).trans label
  have lo (j : S) : τ (shellId j)=label (shellId (j-(b.val:S))):=by simp [τ,embed,back,shellId,j.isLt]
  have hi (j : Fin 4) : τ (deepId j)=label (deepId j):=by simp [τ,embed,back,deepId]
  have all : Finset.univ.image τ=Q:=by
    apply Finset.eq_of_subset_of_card_le _ (by simp [q14,Finset.card_image_of_injective _ τ.injective])
    intro z mem
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
    by_cases sh : j.val<10
    · let i : S:=⟨j.val,sh⟩
      have j0 : j=shellId i:=Fin.ext rfl
      rw [j0,lo];exact (Finset.mem_filter.mp (rim _)).1
    · let i : Fin 4:=⟨j.val-10,by omega⟩
      have j0 : j=deepId i:=Fin.ext (by dsimp [deepId,i];omega)
      rw [j0,hi];exact (Finset.mem_sdiff.mp (deep _)).1
  let f' := Bool.xor f C.reflection
  have parity (x : Point) : Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection x)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f' x:=by
    dsimp [f'];cases f <;> cases C.reflection <;> simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror]
  have site (j) : W.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f' (d (τ (shellId j))):=by
    rw [ins,ann,lo,src,g,parity]
  obtain ⟨hb,c,own⟩:=C.owners
  have ownerLaw : ∀ (e f : Bool) (c a : O),∃ w : O,∀ i,
      (if e then c-oldOwner a f i else c+oldOwner a f i)=
        (if Bool.xor f e then w-i else w+i):=by decide
  obtain ⟨w,ownEq⟩:=ownerLaw C.reflection f c (offset 59 f h)
  have outside (i) : W.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f' (d (ownerAt D hb (if f' then w-i else w+i))):=by
    rw [out,own,ownEq,parity]
  let E : Drawing D Q W:=⟨τ,f',all,site,⟨hb,w,outside⟩,fun i=>(hi i).symm ▸ deep i⟩
  exact ⟨b,f,h,ok,W,E,rfl⟩

theorem pair (q14 : Q.card=14) {k : TypeId} (B : Census.Index.Reading (row k) D Q)
    {U : Placement (gAt 59) r} (C : Drawing D Q U) (s t : Bool) (a l : S)
    (src : ∀ i,B.site (shellId i)=v (shift s a i))
    (ann : ∀ i,U.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (shift t l i)))) :
    ∃ (b : Bit) (f : Bool) (h : S),scan s t a l f h b=true ∧ ∃ (W : Placement (gAt 59) r)
      (E : Drawing D Q W),Matches E (unitId k b):=by
  obtain ⟨b,f,h,ok,W,E,label⟩:=chart q14 B.site B.rim B.deep C s t a l src ann
  refine ⟨b,f,h,ok,W,E,?_⟩
  intro z central
  have read:=Finset.mem_image_of_mem (fun x : Finset (Fin 14)=>x.image B.site) (atlas k b z central)
  rw [B.faces] at read
  change (verts (table (unitId k b) z)).image (fun i=>E.label (coreAt i))∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q
  rw [label]
  change (verts (table (unitId k b) z)).image (fun i=>B.site (back b (coreAt i)))∈DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.central D Q
  simpa only [Finset.image_image,Function.comp_def] using read

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
