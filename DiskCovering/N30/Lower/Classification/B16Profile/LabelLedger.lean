module

public import DiskCovering.N30.Lower.Classification.B16Profile.FanTrace
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelBalance

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def totalBill (w : Fin D.m→ℝ) :=
  (∑ f∈layer D (Q D) 3,core D w f)+(∑ f∈layer D (Q D) 2,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer D f)

def Joint (w A : Fin D.m→ℝ) : Prop :=
  ∀ v∈deepSites D.center,∀ d : ℝ,0≤d → d≤1 → chordCapacity (w v) d+chordCapacity (-0.664) d≤A v

def Double (w : Fin D.m→ℝ) (x y : Fin D.m) (cap : ℝ) : Prop :=
  ∀ f : D.Face,x∈f.val → y∈f.val →
    area f upperRadius+w x*angleAt x f+w y*angleAt y f≤cap

theorem two_value (w : Fin D.m→ℝ) {x y z : Fin D.m} (deep : deepSites D.center={x,y,z})
    (xy : x≠y) (xz : x≠z) (yz : y≠z) {f : D.Face} (no : z∉f.val) :
    core D w f=area f upperRadius+w x*angleAt x f+w y*angleAt y f := by
  have zero : angleAt z f=0:=by simp [angleAt,no]
  simp [core,deep,xy,xz,yz,zero,add_assoc]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

theorem single_value (w : Fin M.diagram.m→ℝ) (i : Index M P) :
    core M.diagram w (W.inner i)=area (W.inner i) upperRadius+
      w (W.apex i)*sector M.diagram (deepSites M.diagram.center) (W.inner i) := by
  rw [on_face,sector_on,inner_deep M P W i,Finset.sum_singleton,Finset.sum_singleton]

theorem paired (whole : originalBlock M.root=Q M.diagram) (w A : Fin M.diagram.m→ℝ)
    (joint : Joint M.diagram w A) (i : Index M P) (reg : W.inner i=P.insideFace i.val) :
    core M.diagram w (W.inner i)+DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer M.diagram (P.outsideFace i.val)≤A (W.apex i) := by
  have count : ((P.insideFace i.val).val∩deepSites M.diagram.center).card=1:=by
    rw [←reg,inner_deep M P W i,Finset.card_singleton]
  have off (j : Fin P.size) : P.vertex j∉deepSites M.diagram.center:=
    fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  rw [single_value M P W w i,reg]
  exact B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i.val (deepSites M.diagram.center) (p:=0.664) (q:=w (W.apex i))
    (off _) (off _) count (joint _ (W.depth i))

theorem collar_sum (whole : originalBlock M.root=Q M.diagram) :
    (∑ f∈layer M.diagram (Q M.diagram) 2,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer M.diagram f)=
      ∑ i,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer M.diagram (P.outsideFace i) := by
  have setEq : layer M.diagram (Q M.diagram) 2=Finset.univ.image P.outsideFace:=by
    ext f; simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]; rw [←whole]
    exact (two_iff_rim M P whole f).trans (by simp [eq_comm])
  rw [setEq,Finset.sum_image (rim_faces_injective M P).injOn]

theorem core_sum (hk : P.size=10) (w : Fin M.diagram.m→ℝ) :
    (∑ f∈layer M.diagram (Q M.diagram) 3,core M.diagram w f)=
      (∑ f∈residue M P W,core M.diagram w f)+
      (∑ f∈shellTriangles M.diagram,core M.diagram w f)+(∑ i,core M.diagram w (W.inner i)) := by
  have used:=Finset.sum_sdiff (f:=core M.diagram w) (used_subset M P W)
  change (∑ f∈residue M P W,core M.diagram w f)+
    (∑ f∈(shellTriangles M.diagram∪fans M P W),core M.diagram w f)=_ at used
  rw [Finset.sum_union (separated M P W),fans,Finset.sum_image (inner_injective M P W hk).injOn] at used
  rw [add_assoc]; exact used.symm

theorem group_sum (A : Fin M.diagram.m→ℝ) {x y z : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (∑ i,A (W.apex i))=(DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W x).card*A x+(DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W y).card*A y+
      (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W z).card*A z := by
  have eq:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=deepSites M.diagram.center) (g:=W.apex)
    (fun i _=>W.depth i) A
  rw [deep] at eq
  simpa [DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber,xy,xz,yz,Finset.sum_const,nsmul_eq_mul,add_assoc] using eq.symm

theorem zero_pairing (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (zero : shellTriangles M.diagram=∅)
    (w A : Fin M.diagram.m→ℝ) (joint : Joint M.diagram w A) :
    totalBill M.diagram w≤(∑ i,A (W.apex i))+(∑ f∈residue M P W,core M.diagram w f) := by
  let D:=M.diagram
  have tips : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P=∅:=Finset.card_eq_zero.mp ((DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.count M P hn hb whole hk).1.trans (by rw [zero,Finset.card_empty]))
  have reg (i : Index M P) : W.inner i=P.insideFace i.val:=W.regular i (Finset.eq_empty_iff_forall_notMem.mp tips _)
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>paired M P W whole w A joint i (reg i))
  rw [Finset.sum_add_distrib] at paid
  let f:=fun i : Fin P.size=>DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer D (P.outsideFace i)
  have image : Finset.univ.image (Subtype.val : Index M P→Fin P.size)=Finset.univ:=by
    ext j; simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact ⟨⟨j,by simp [tips]⟩,rfl⟩
  have collar : (∑ j,f j)=∑ i : Index M P,f i.val:=by
    conv_lhs => rw [←image,Finset.sum_image Subtype.val_injective.injOn]
  change (∑ i,core D w (W.inner i))+(∑ i : Index M P,f i.val)≤_ at paid
  unfold totalBill
  rw [core_sum M P W hk,zero,Finset.sum_empty,collar_sum M P whole,show (∑ i,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer D (P.outsideFace i))=∑ i : Index M P,f i.val from collar]
  linarith only [paid]

/-- Pay two actual original faces on each edge of the deep path. The two endpoints
are nonadjacent, so no face carries all three deep labels. -/
theorem zero_path (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (zero : shellTriangles M.diagram=∅)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz : ℝ)
    (joint : Joint M.diagram w A) (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz) :
    totalBill M.diagram w≤(((neighbors M.diagram.center x).card-2:ℕ):ℝ)*A x+
      (((neighbors M.diagram.center y).card-4:ℕ):ℝ)*A y+(((neighbors M.diagram.center z).card-2:ℕ):ℝ)*A z+2*Dxy+2*Dyz := by
  let D:=M.diagram
  obtain ⟨W⟩:=exists_word M P hn hb whole hk
  have dx : x∈deepSites D.center:=by rw [Z]; simp
  have dy : y∈deepSites D.center:=by rw [Z]; simp
  have dz : z∈deepSites D.center:=by rw [Z]; simp
  obtain ⟨part,dis,ca,cb⟩:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.path M P W hn hb whole hk dx dy dz xy yz xz no
  have paid:=zero_pairing M P W hn hb whole hk zero w A joint
  obtain ⟨fx,fy,fz⟩:=path_frequency M P W hn hb whole hk dx dy dz xy yz xz no
  have cx : (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W x).card=(neighbors D.center x).card-2:=by dsimp only [D]; omega
  have cy : (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W y).card=(neighbors D.center y).card-4:=by dsimp only [D]; omega
  have cz : (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.fiber M P W z).card=(neighbors D.center z).card-2:=by dsimp only [D]; omega
  rw [group_sum M P W A Z xy.1 xz yz.1,cx,cy,cz,part,Finset.sum_union dis] at paid
  have other : deepSites D.center={y,z,x}:=by rw [Z]; ext a; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  have first (f : D.Face) (hf : f∈DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.pair D x y) : core D w f≤Dxy:=by
    obtain ⟨xf,yf⟩:=(Finset.mem_filter.mp hf).2
    rw [two_value D w Z xy.1 xz yz.1 (fun zf=>no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz xf zf))]
    exact billXY f xf yf
  have second (f : D.Face) (hf : f∈DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.pair D y z) : core D w f≤Dyz:=by
    obtain ⟨yf,zf⟩:=(Finset.mem_filter.mp hf).2
    rw [two_value D w other yz.1 xy.1.symm xz.symm (fun xf=>no (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xz xf zf))]
    exact billYZ f yf zf
  have lhs:=Finset.sum_le_sum first
  have rhs:=Finset.sum_le_sum second
  rw [Finset.sum_const,ca,nsmul_eq_mul,Nat.cast_ofNat] at lhs
  rw [Finset.sum_const,cb,nsmul_eq_mul,Nat.cast_ofNat] at rhs
  linarith only [paid,lhs,rhs]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger
