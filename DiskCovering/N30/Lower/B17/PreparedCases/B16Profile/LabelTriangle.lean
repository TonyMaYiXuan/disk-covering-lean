module

public import DiskCovering.N30.Lower.Classification.B16Profile.LabelLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile.LabelLedger
open DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger (Double Joint collar_sum core_sum group_sum single_value totalBill two_value zero_pairing)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def Triple (w : Fin D.m→ℝ) (x y z : Fin D.m) (cap : ℝ) : Prop :=
  ∀ f : D.Face,x∈f.val → y∈f.val → z∈f.val →
    area f upperRadius+w x*angleAt x f+w y*angleAt y f+w z*angleAt z f≤cap

def triangleBill (A : Fin D.m→ℝ) (x y z : Fin D.m) (Dxy Dyz Dzx C : ℝ) :=
  (((neighbors D.center x).card-3:ℕ):ℝ)*A x+(((neighbors D.center y).card-3:ℕ):ℝ)*A y+
    (((neighbors D.center z).card-3:ℕ):ℝ)*A z+Dxy+Dyz+Dzx+C

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

theorem one_pairing_price (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (U : OnePairing M P W)
    (w A : Fin M.diagram.m→ℝ) (joint : Joint M.diagram w A) (S : Fin M.diagram.m→ℝ) (delta : ℝ)
    (single : ∀ v∈deepSites M.diagram.center,∀ θ∈Set.Icc 0 Real.pi,faceSupport θ+w v*θ≤S v)
    (maxDelta : ∀ v∈deepSites M.diagram.center,S v-A v≤delta) :
    totalBill M.diagram w≤(∑ i,A (W.apex i))+(∑ f∈residue M P W,core M.diagram w f)+delta+1.946+0.687 := by
  let D:=M.diagram
  let I:=(Finset.univ : Finset (Index M P)).erase U.base
  let V:=I.image Subtype.val
  let collar:=fun j : Fin P.size=>DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer D (P.outsideFace j)
  let fee:=fun i : Index M P=>A (W.apex i)
  let c:=core D w
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have paid:=Finset.sum_le_sum (s:=I) (fun i hi=>DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger.paired M P W whole w A joint i (U.ordinary _ (Finset.mem_erase.mp hi).1))
  change (∑ i∈I,(c (W.inner i)+collar i.val))≤∑ i∈I,fee i at paid
  rw [Finset.sum_add_distrib] at paid
  have splitI:=Finset.sum_erase_add (Finset.univ : Finset (Index M P)) (fun i=>c (W.inner i)) (Finset.mem_univ U.base)
  have splitF:=Finset.sum_erase_add (Finset.univ : Finset (Index M P)) fee (Finset.mem_univ U.base)
  change (∑ i∈I,c (W.inner i))+c (W.inner U.base)=∑ i,c (W.inner i) at splitI
  change (∑ i∈I,fee i)+fee U.base=∑ i,fee i at splitF
  have bt : U.base.val≠U.tip:=fun h=>U.base.property (Eq.mp (congrArg (fun S=>U.base.val∈S) U.tip_set.symm) (Finset.mem_singleton.mpr h))
  have splitO:=Finset.sum_sdiff (f:=collar) (Finset.subset_univ V)
  change (∑ j∈Finset.univ\V,collar j)+(∑ j∈V,collar j)=∑ j,collar j at splitO
  rw [U.outer_remainder,Finset.sum_pair bt] at splitO
  dsimp only [V] at splitO
  rw [Finset.sum_image Subtype.val_injective.injOn] at splitO
  have pure : P.insideFace U.base.val∈shellTriangles D:=by rw [U.ear]; simp
  have empty : (P.insideFace U.base.val).val∩deepSites D.center=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
    intro v hv
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).2 ((Finset.mem_filter.mp pure).2 (Finset.mem_inter.mp hv).1))
  have ep : c (P.insideFace U.base.val)+collar U.base.val≤1.946:=by
    have e:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.ear M P whole U.base.val pure
    change area _ upperRadius+0.6*sector D (deepSites D.center) _+collar U.base.val≤_ at e
    change core D w _+collar U.base.val≤_
    rw [sector_on,empty,Finset.sum_empty,mul_zero,add_zero] at e
    simpa only [on_face,empty,Finset.sum_empty,add_zero] using e
  have gc : P.outsideFace U.tip∈layer D (Q D) 2:=Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,whole ▸ (two_iff_rim M P whole _).mpr ⟨U.tip,rfl⟩⟩
  have cp : collar U.tip≤0.687:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.collar D hU _ gc
  have sp : c (W.inner U.base)≤S (W.apex U.base):=by
    change core D w _≤_
    rw [single_value M P W w U.base]
    exact DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D _ _ (single _ (W.depth _)) hU _ (by rw [inner_deep M P W U.base,Finset.card_singleton])
  have changeFee : S (W.apex U.base)-fee U.base≤delta:=maxDelta _ (W.depth _)
  unfold totalBill
  rw [core_sum M P W hk,U.ear,Finset.sum_singleton,collar_sum M P whole]
  change (∑ f∈residue M P W,c f)+c (P.insideFace U.base.val)+(∑ i,c (W.inner i))+(∑ j,collar j)≤
    (∑ i,fee i)+(∑ f∈residue M P W,c f)+delta+1.946+0.687
  linarith only [paid,splitI,splitF,splitO,ep,cp,sp,changeFee]

theorem triangle_price_of_four (fourFaces : (residue M P W).card=4) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (K : DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz Dzx C : ℝ)
    (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz)
    (billZX : Double M.diagram w z x Dzx) (billXYZ : Triple M.diagram w x y z C) :
    (∑ i,A (W.apex i))+(∑ f∈residue M P W,core M.diagram w f)≤triangleBill M.diagram A x y z Dxy Dyz Dzx C := by
  let D:=M.diagram
  obtain ⟨partition,tl,tm,tr,lm,lr,mr⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.triangle_of_four M P W fourFaces xy xz yz Z K
  have freq (a : Fin D.m) (h : a∈deepSites D.center) : (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W a).card=(neighbors D.center a).card-3:=by
    dsimp only [D]
    have n:=triangle_frequency_of_four M P W fourFaces hk xy xz yz Z K h
    omega
  have zy : deepSites D.center={y,z,x}:=by rw [Z]; ext a; simp [or_left_comm,or_comm]
  have zx : deepSites D.center={z,x,y}:=by rw [Z]; ext a; simp [or_left_comm,or_comm]
  have tx : x∈K.t.val:=by rw [K.central]; simp
  have ty : y∈K.t.val:=by rw [K.central]; simp
  have tz : z∈K.t.val:=by rw [K.central]; simp
  have central : core D w K.t≤C:=by
    simpa [core,D,Z,xy,xz,yz,add_assoc] using billXYZ K.t tx ty tz
  have left : core D w K.l≤Dxy:=by
    rw [two_value D w Z xy xz yz K.left.2.2]
    exact billXY _ K.left.1 K.left.2.1
  have middle : core D w K.m≤Dzx:=by
    rw [two_value D w zx xz.symm yz.symm xy K.middle.2.2]
    exact billZX _ K.middle.2.1 K.middle.1
  have right : core D w K.r≤Dyz:=by
    rw [two_value D w zy yz xy.symm xz.symm K.right.2.2]
    exact billYZ _ K.right.1 K.right.2.1
  rw [group_sum M P W A Z xy xz yz,freq x (by rw [Z]; simp),freq y (by rw [Z]; simp),
    freq z (by rw [Z]; simp),partition]
  simp only [Finset.sum_insert (by simp [tl,tm,tr] : K.t∉({K.l,K.m,K.r}:Finset _)),
    Finset.sum_insert (by simp [lm,lr] : K.l∉({K.m,K.r}:Finset _)),Finset.sum_pair mr]
  unfold triangleBill
  linarith only [central,left,middle,right]

theorem triangle_price (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (K : DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz Dzx C : ℝ)
    (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz)
    (billZX : Double M.diagram w z x Dzx) (billXYZ : Triple M.diagram w x y z C) :
    (∑ i,A (W.apex i))+(∑ f∈residue M P W,core M.diagram w f)≤triangleBill M.diagram A x y z Dxy Dyz Dzx C :=
  triangle_price_of_four M P W (four M P W hn hb whole hk) hk Z xy xz yz K w A Dxy Dyz Dzx C billXY billYZ billZX billXYZ

theorem zero_triangle (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (zero : shellTriangles M.diagram=∅)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (t : M.diagram.Face) (dt : t.val=deepSites M.diagram.center) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz Dzx C : ℝ)
    (joint : Joint M.diagram w A) (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz)
    (billZX : Double M.diagram w z x Dzx) (billXYZ : Triple M.diagram w x y z C) :
    totalBill M.diagram w≤triangleBill M.diagram A x y z Dxy Dyz Dzx C := by
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  obtain ⟨K⟩:=DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile.patch M.diagram xy xz yz Z t (dt.trans Z)
  exact (zero_pairing M P W hn hb whole hk zero w A joint).trans
    (triangle_price M P W hn hb whole hk Z xy xz yz K w A Dxy Dyz Dzx C billXY billYZ billZX billXYZ)

theorem one_triangle (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (one : (shellTriangles M.diagram).card=1)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (t : M.diagram.Face) (dt : t.val=deepSites M.diagram.center) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz Dzx C : ℝ)
    (joint : Joint M.diagram w A) (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz)
    (billZX : Double M.diagram w z x Dzx) (billXYZ : Triple M.diagram w x y z C)
    (S : Fin M.diagram.m→ℝ) (delta : ℝ) (single : ∀ v∈deepSites M.diagram.center,∀ θ∈Set.Icc 0 Real.pi,faceSupport θ+w v*θ≤S v)
    (maxDelta : ∀ v∈deepSites M.diagram.center,S v-A v≤delta) :
    totalBill M.diagram w≤triangleBill M.diagram A x y z Dxy Dyz Dzx C+delta+1.946+0.687 := by
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  obtain ⟨U⟩:=one_pairing M P W hn hb whole hk one
  obtain ⟨K⟩:=DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile.patch M.diagram xy xz yz Z t (dt.trans Z)
  have q:=triangle_price M P W hn hb whole hk Z xy xz yz K w A Dxy Dyz Dzx C billXY billYZ billZX billXYZ
  have p:=one_pairing_price M P W whole hk U w A joint S delta single maxDelta
  linarith only [p,q]

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile.LabelLedger
