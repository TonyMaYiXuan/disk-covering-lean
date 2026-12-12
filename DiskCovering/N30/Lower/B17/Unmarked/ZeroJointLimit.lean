module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
public import DiskCovering.N30.Lower.B18.OriginalEarsShortPrice
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas
meta import DiskCovering.N30.Lower.B18.OriginalEarsShortPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps Classification.ShortSeparator
open B18.OriginalEars B18.TwoEars Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open scoped BigOperators
noncomputable section

def plain : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨9.52,1.901,0⟩
private theorem plain_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=plain) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def boundaryBill (v : ℝ) : Prop:=v+(∑f∈layer D (Q D) 1,dueAt D 0 f)+
  (∑f∈layer D (Q D) 0,area f upperRadius)≤∑f : D.Face,area f upperRadius

theorem zero (D : RadialStrictVoronoiCover n Root.radius) (hm : D.m≤30) (hb : D.B=17) (no : ears D=0) :
    boundaryBill D (9.52*(2*Real.pi)-17*1.901):=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have single:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm hb no hU
  have each (i : Fin D.B) : 9.52*edgeTurn D i-1.901≤edgeCross D i/(2*upperRadius^2)-dueAt D 0 (face D i):=by
    have f : face D i∈layer D (Q D) 1:=single ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    rw [dueAt,chord_of_pair D (Finset.mem_filter.mp f).2 ne a b (out D _) (out D _) upperRadius]
    have pay:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true plain (by norm_num [plain]) (by norm_num [plain]) plain_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
    simpa only [plain,Rat.cast_ofScientific,Rat.cast_zero,edgeTurn,edgeCross,O,N] using pay
  have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>each i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div] at all
  rw [show (D.B : ℝ) = 17 by exact_mod_cast hb] at all
  unfold boundaryBill
  rw [←single,Finset.sum_image (Classification.ThreeEdge.no_ears_injective D no).injOn,
    show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp no,Finset.sum_empty,Classification.B17Profile.Outer.SeventeenProfile.total]
  change _ ≤ Classification.OwnerAreaBudget.flux D / (2 * upperRadius ^ 2) - _ at all
  linarith only [all]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def jointSet {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) := Finset.univ.filter
  (fun f : D.Face=>2≤(f.val∩Q D).card)

theorem headroom (hm : M.diagram.m=30) (hb : M.diagram.B=17) (full : originalBlock M.root=Q M.diagram)
    (shape : Classification.OriginalShape.Shape M P) (v : ℝ) (bill : boundaryBill M.diagram v) :
    (∑f∈jointSet M.diagram,B16.TwoFiveStars.tax M.diagram.rho f)+v≤24*1.2990382:=by
  let D:=M.diagram;let H:=jointSet D
  let S:=layer D (Q D) 1;let O:=layer D (Q D) 0;let L:=layer D (Q D) 2;let F:=layer D (Q D) 3
  have eq : H=L∪F:=by
    ext f
    simp only [H,jointSet,L,F,layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    have h:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
    omega
  have dis : Disjoint L F:=by
    apply Finset.disjoint_left.mpr;intro f a b
    have x:=(Finset.mem_filter.mp a).2;have y:=(Finset.mem_filter.mp b).2;omega
  have own:=owner_partition D
  have block : (originalBlock M.root).card=13:=by
    rw [full]; change D.B+(Q D).card=D.m at own; dsimp only [D] at own; omega
  have lf : L.card=P.size:=by unfold L layer; simpa only [full] using two_count M P full
  have ct : H.card=24:=by
    have shapeEq:=shape.faces
    change (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock M.root)).card+P.size+2=2*(originalBlock M.root).card at shapeEq
    rw [eq,Finset.card_union_of_disjoint dis,lf]
    change P.size+(layer D (Q D) 3).card=24
    rw [core_card,←full];omega
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have pos:=Classification.OwnerAreaBudget.positive_radius D
  have upper:=D.rho_lt.trans radius_lt_upperRadius
  have per (f : D.Face) : B16.TwoFiveStars.tax D.rho f+area f upperRadius≤1.2990382:=by
    have scaled : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by have p:=pow_le_pow_left₀ D.radius_nonneg upper.le 2;linarith only [p])
    have rt : Real.sqrt 3≤1.7320509:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)];norm_num
    unfold B16.TwoFiveStars.tax B16.TwoFiveStars.maximumArea
    linarith only [scaled,rt]
  have ceiling:=Finset.sum_le_sum (s:=H) (fun f _=>per f)
  simp only [Finset.sum_add_distrib,Finset.sum_const,ct,nsmul_eq_mul,Nat.cast_ofNat] at ceiling
  have prices:=Finset.sum_le_sum (s:=S) (fun f hf=>one_face D 0 hu upper.le hf)
  change (∑f∈S,(area f upperRadius+0*sector D (Q D) f))≤∑f∈S,dueAt D 0 f at prices
  simp only [zero_mul,add_zero] at prices
  change v+(∑f∈S,dueAt D 0 f)+(∑f∈O,area f upperRadius)≤_ at bill
  have add : (∑f∈H,area f upperRadius)=(∑f∈L,area f upperRadius)+(∑f∈F,area f upperRadius):=by rw [eq,Finset.sum_union dis]
  linarith only [ceiling,prices,bill,add,layers D (fun f=>area f upperRadius)]

theorem paidCollar_subset_jointSet (whole : originalBlock M.root=Q M.diagram) :
    DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P⊆jointSet M.diagram:=by
  let D:=M.diagram
  intro f mem
  apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
  rcases Finset.mem_union.mp mem with inside|rim
  · have all:f.val⊆Q D:=whole ▸ (Finset.mem_filter.mp inside).2
    rw [Finset.inter_eq_left.mpr all,f.card];decide
  · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp rim
    rw [←whole,rim_pair M P,Finset.card_pair (P.consecutive_ne D.normalizedCover i)]

theorem actual (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0) :
    (∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f)<3.68:=by
  let D:=M.diagram
  have sub:=paidCollar_subset_jointSet M P whole
  have upper:=headroom M P hm hb whole shape _ (zero D hm.le hb none)
  have sum:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.increase D _ _ sub
  linarith only [sum,upper,Real.pi_gt_d6]

theorem excluded {k : ℕ} [NeZero k] (hk : P.size=k) (p : Rings.RingMesh.Motion k)
    {fs : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside) (a : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.TrueAtlas k fs) (size : k≤13)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (shape : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    (large : 368/100≤DiskCovering.N30.Lower.B17.BareCollar.joint (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find k fs)) : False:=by
  have paid:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N a size).2
  have big:((368/100:ℚ):ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.joint (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.find k fs):ℝ):=by exact_mod_cast large
  norm_num at big
  linarith only [paid,big,actual M P hm hb whole shape none]

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroJointLimit
