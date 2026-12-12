module

public import DiskCovering.N29.Lower.B16.K11.PriceCheck
meta import DiskCovering.N29.Lower.B16.K11.PriceCheck

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)

open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle Edge nodes boundary rim cancel integral polygon cancel_sum boundary_value)
open scoped BigOperators

def triangle (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (back : Bool) (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : Triangle 13 :=
  let t := Annular.CoreMesh.sites s f
  if flip s f != back then (t.1,t.2.2,t.2.1) else t

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem atlas : ∀ (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool),
    (∀ f,nodes (triangle s b f)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f) ∧
      cancel ((List.ofFn (triangle s b)).flatMap boundary ++ rim shellSite (!b)) []=[] := by native_decide

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 11→Fin n}

def area (x : Fin 13→Point) (f : Triangle 13) := Geometry.Rod.orient (x f.1) (x f.2.1) (x f.2.2)/2

theorem spin (u : Fin 11→Point) (a : Fin 11) (b : Bool) :
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (fun j => u (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j)) = if b then -DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly u else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly u := by
  cases b with
  | false =>
    let e := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin a false
    have step (i : Fin 11) : e (i+1)=e i+1 := by simp [e,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin,add_assoc]
    change (∑ i,cross (u (e i)) (u (e (i+1)))/2)=_
    simp_rw [step]
    exact e.sum_comp (fun j => cross (u j) (u (j+1))/2)
  | true =>
    let e := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin (a-1) true
    have rev (i : Fin 11) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin true a i=e i+1 ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin true a (i+1)=e i := by
      constructor <;> simp [e,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin] <;> abel
    have each (i : Fin 11) : cross (u (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin true a i)) (u (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin true a (i+1)))/2 =
        -(cross (u (e i)) (u (e i+1))/2) := by rw [(rev i).1,(rev i).2];dsimp [cross];ring
    unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly
    simp_rw [each]
    rw [Finset.sum_neg_distrib,e.sum_comp (fun j => cross (u j) (u (j+1))/2)]; rfl

theorem sourceSum (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (x : Fin 13→Point) :
    (∑ f,area x (triangle s b f)) = if b then -DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘shellSite) else DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘shellSite) := by
  have add (l k : List (Edge 13)) : integral x (l++k)=integral x l+integral x k := by simp [integral]
  have sum (ts : List (Triangle 13)) : integral x (ts.flatMap boundary) = (ts.map (area x)).sum := by
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.flatMap_cons,add,List.map_cons,List.sum_cons,ih]
      congr 1
      simp [area,integral,boundary,B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.edgeValue,Geometry.Rod.orient,cross,vsub]; ring
  have eq := cancel_sum x ((List.ofFn (triangle s b)).flatMap boundary++rim shellSite (!b)) []
  rw [(atlas s b).2] at eq
  simp only [add,show integral x []=0 from rfl,add_zero,sum,List.map_ofFn,List.sum_ofFn,boundary_value] at eq
  have P : polygon (x∘shellSite)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (x∘shellSite) := by simp only [polygon,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div]
  cases b <;> simp [P] at eq ⊢ <;> linarith only [eq]

def wallet (B : Attached D Q v rfl) (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) :=
  area (d∘B.label) (triangle B.index B.backwards f)

def Physical (B : Attached D Q v rfl) : Prop :=
  (∑ f,wallet B f)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v) ∧
  (∀ f,0<wallet B f ∧ wallet B f≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2)

theorem physical (B : Attached D Q v rfl) (M : CappedMinimum 29 n r d)
    (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) : Physical B := by
  let s := B.index
  let x := d∘B.label
  let faces := fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f).map B.label
  have rimId : d∘v = fun j => (x∘shellSite) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin B.backwards B.start j) := by
    funext j
    exact congrArg d (B.shell j)
  have chain : (∑ f,wallet B f)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v) := by
    rw [rimId,spin]
    exact sourceSum s B.backwards x
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have image : Finset.univ.image faces=onBlock D.labels.1 Q := by
    rw [←B.faces,←(Annular.Discount.atlas s).2.2.2,Finset.image_image]; rfl
  have injective : Function.Injective faces := (Finset.map_injective B.label).comp (Annular.Discount.atlas s).2.2.1
  have member (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : faces f ∈ D.labels.1 := by
    have hf : faces f∈onBlock D.labels.1 Q := by rw [←image];exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
    exact (Finset.mem_filter.mp hf).1
  let mass := fun f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face => DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f)
  have signed (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : |wallet B f|=mass f := by
    let t:=triangle s B.backwards f
    have known : faces f={B.label t.1,B.label t.2.1,B.label t.2.2} := by
      simp [faces,←(atlas s B.backwards).1 f,nodes,t]
    have hf := member f
    rw [known] at hf
    change |Geometry.Rod.orient _ _ _ / 2|=DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f)
    rw [known,DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos hf,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; rfl
  have bill : (∑ f,mass f)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v) := by
    have st := identity T
    have rot : ∀ i : Fin 11,finRotate 11 i=i+1 := by decide
    unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
    simp_rw [rot] at st
    unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly
    simp only [Function.comp_apply,←Finset.sum_div]
    rw [st,Finset.sum_div,←image,Finset.sum_image injective.injOn]
    apply Finset.sum_congr rfl
    intro f _
    simp only [mass,DiskCovering.N29.Lower.Classification.BlockStokes.mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (member f),abs_of_pos (pos ⟨_,member f⟩)]
  have each (f : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : 0≤mass f-wallet B f := sub_nonneg.mpr ((le_abs_self _).trans (signed f).le)
  refine ⟨chain,?_⟩
  intro f
  have refund := Finset.single_le_sum (f:=fun f => mass f-wallet B f) (fun i _ => each i) (Finset.mem_univ f)
  rw [Finset.sum_sub_distrib,bill,chain,sub_self] at refund
  have eq : wallet B f=mass f := by linarith only [refund,each f]
  rw [eq]
  refine ⟨?_,DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap T M.covering (member f)⟩
  simp only [mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (member f)]
  exact div_pos (pos _) (by norm_num)

theorem cap (B : Attached D Q v rfl) (fees : Physical B) (F : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) :
    0 ≤ ∑ f∈F,wallet B f ∧ (∑ f∈F,wallet B f) ≤ (F.card:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 ∧
      DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v)-(∑ f∈F,wallet B f) ≤ ((13:ℝ)-F.card)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  have subset : F⊆(Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) := Finset.subset_univ _
  have upper (G : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) : (∑ f∈G,wallet B f) ≤ (G.card:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using
      (Finset.sum_le_sum (s:=G) (fun f _ => (fees.2 f).2))
  have comp := upper (Finset.univ \ F)
  have total := Finset.sum_sdiff (f:=wallet B) subset
  have count : (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card:ℝ)+(F.card:ℝ)=13 := by
    exact_mod_cast (show ((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card+F.card=13 from
      (Finset.card_sdiff_add_card_eq_card subset).trans (by simp))
  rw [fees.1] at total
  rw [show (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ F).card:ℝ)=13-F.card by linarith only [count]] at comp
  exact ⟨Finset.sum_nonneg (fun f _ => (fees.2 f).1.le),upper F,by linarith only [comp,total]⟩

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
