module

public import DiskCovering.N29.Lower.B15.Four.PortAlignment
meta import DiskCovering.N29.Lower.B15.Four.PortAlignment

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame ownerAt)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement coord inside offset oldOwner oldShell oldSite outside placement)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Rod (orient)
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : S→Fin n}

/-- Both presentations remember their rotations as permutations of one actual
cyclic shell, including the chart used for all fifteen owners. -/
theorem traced {hb : (positiveOwners d).card=15} {A : Full D Q v o} {T : Frame 10}
    (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (q14 : Q.card=14) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) :
    ∃ (idx : Id) (U : Placement (gAt idx) r) (C : Drawing D Q U) (t : Bool) (a : S),
      price idx=(-1) ∧ ∀ i,U.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (shift t a i))):=by
  obtain ⟨_,P,B,shell,outer,hand,src⟩:=H
  obtain ⟨idx,f,a,cls,g⟩:=src rfl
  obtain ⟨U,center,_⟩:=placement B idx f a g
  rcases cls with rest|pos
  case inr=>exact (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.exclude U idx rfl (K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain.paid idx pos) hr hu).elim
  have composition : ∀ (b f : Bool) (c a : S),∃ t : Bool,∃ l : S,∀ i,
      DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.point c b (oldShell f a i).val=shift t l i:=by native_decide
  obtain ⟨t,l,order⟩:=composition P.flip f (T.side P.start) a
  let labels : S→Fin n:=v ∘ shift t l
  have image : Finset.univ.image (shift t l)=Finset.univ:=by
    ext i
    simp only [Finset.mem_univ,iff_true]
    obtain ⟨j,rfl⟩:=(bij t l).2 i
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have all : Finset.univ.image labels=DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1:=by
    unfold labels;rw [←Finset.image_image,image,L.2.1]
  have mem (i) : labels i∈Q:=by
    exact (Finset.mem_filter.mp (all ▸ Finset.mem_image_of_mem labels (Finset.mem_univ i))).1
  obtain ⟨z,w,lo,hi⟩:=number (L.1.comp (bij t l).1) mem all q14
  have hi' (i) : U.center (inside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (labels i)):=by
    have cs : K10.Classification.OwnerAnnulus.Fifteen.Ten.code (inside i)=.inl i:=by simp [K10.Classification.OwnerAnnulus.Fifteen.Ten.code,inside,i.isLt]
    have cs' : K10.Classification.OwnerAnnulus.Fifteen.Ten.code (inside (oldShell f a i))=.inl (oldShell f a i):=by simp [K10.Classification.OwnerAnnulus.Fifteen.Ten.code,inside,(oldShell f a i).isLt]
    have h:=congrFun center (inside i)
    simpa only [oldSite,cs,Sum.elim_inl,coord,cs',shell,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site,order,labels,Function.comp_apply] using h
  have oc : ∀ i,K10.Classification.OwnerAnnulus.Fifteen.Ten.code (outside i)=.inr i:=by decide
  have owners (i) : U.center (outside i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (ownerAt D hb
      (if f then (P.start+offset idx f a)-i else (P.start+offset idx f a)+i))):=by
    have eq : P.start+oldOwner (offset idx f a) f i=
        (if f then (P.start+offset idx f a)-i else (P.start+offset idx f a)+i):=by
      cases f <;> simp [oldOwner] <;> abel
    rw [center];simp only [oldSite,oc,Sum.elim_inr,coord,outer,eq]
  let C : Drawing D Q U:=⟨z,f,w,fun i=>by rw [lo];exact hi' i,⟨hb,P.start+offset idx f a,owners⟩,hi⟩
  exact ⟨idx,U,C,t,l,rest,hi'⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
