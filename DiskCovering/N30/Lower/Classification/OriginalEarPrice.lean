module

public import DiskCovering.N30.Lower.Classification.OriginalEarRows
public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Core

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OriginalEarPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg sqNorm vsub)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def fund (p : Tariff) (i : Fin D.B) :=
  cross (D.center (O D i)) (D.center (O D (N D i)))-(p.slope:ℝ)*DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+(p.intercept:ℝ)
def slack (f : D.Face) := (DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-faceFlux D f

private theorem fund_nonneg {p : Tariff} (ok : check p=true) (hU : D.rho<upperRadius) (i : Fin D.B) :
    0≤fund D p i := by
  obtain ⟨row,H⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨m,q,_⟩:=of_decide_eq_true H
  obtain ⟨hg,hh,hu,geo,cr⟩:=switch_angle_budget D hU i
  have paid:=DiskCovering.N30.Lower.Classification.AngleSupport.affine_support row m q hg hh hu geo
  unfold fund
  change 0≤cross (D.center _) (D.center _)-(p.slope:ℝ)*_+_
  rw [cr]
  unfold DiskCovering.N30.Lower.Classification.OwnerTriangle.g DiskCovering.N30.Lower.Classification.OwnerTriangle.p
  linarith only [paid]

private theorem mass (f : D.Face) : faceFlux D f=(scale:ℝ)*area f upperRadius:=by
  rw [show faceFlux D f=_ from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D f]
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have s : (scale:ℝ)=2*upperRadius^2:=by norm_num [scale,upperRadius]
  rw [s];unfold area
  field_simp [(DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D).ne',U.ne']

private theorem distance {i : Fin D.B} {f : D.Face} (e : Ear D f i) (hU : D.rho<upperRadius) :
    let a:=D.center (O D i)
    let b:=D.center (O D (N D (N D i)))
    let t:=DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+DiskCovering.N30.Lower.Classification.OwnerTriangle.g D (N D i)
    1.769*t≤length (vsub b a)/(2*upperRadius) := by
  let a:=D.center (O D i)
  let b:=D.center (O D (N D (N D i)))
  let t:=DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+DiskCovering.N30.Lower.Classification.OwnerTriangle.g D (N D i)
  have floor (j : Fin D.B) : 1-upperRadius≤length (D.center (O D j)):=
    (sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary j))
  have ur : 0<1-upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have w:=DiskCovering.N30.Lower.Classification.OwnerTriangle.chord D i hU f e.endpoints.1 e.endpoints.2
  change 0≤t ∧ t≤(DiskCovering.N30.Lower.Classification.OwnerTriangle.width:ℝ) ∧ _ at w
  have raw:=DiskCovering.N30.Lower.Classification.EightRim.chord (p:=a) (q:=b) (ur.trans_le (floor i))
  have angle : t=DiskCovering.Geometry.Basic.VectorAngle.angle a b:=DiskCovering.N30.Lower.Classification.OwnerTriangle.double_angle D i hU
  rw [←angle] at raw
  have flip : length (vsub a b)=length (vsub b a):=by unfold length;congr 1;dsimp [sqNorm,vsub];ring
  rw [flip] at raw
  have t0:=w.1
  have tw : t≤0.5652:=by norm_num [DiskCovering.N30.Lower.Classification.OwnerTriangle.width] at w ⊢; exact w.2.1
  have ts:=pow_le_pow_left₀ t0 tw 2
  have sin : (1/2-(0.5652:ℝ)^2/48)*t≤Real.sin (t/2):=by
    nlinarith only [Real.sin_ge_sub_cube (show 0≤t/2 by linarith),mul_le_mul_of_nonneg_left ts t0]
  have prod:=mul_le_mul (show 2*(1-upperRadius)≤length a+length b by linarith only [floor i,floor (N D (N D i))])
    sin (mul_nonneg (by norm_num) t0) (add_nonneg (length_nonneg _) (length_nonneg _))
  have numeric : 1.769*(2*upperRadius)≤2*(1-upperRadius)*(1/2-(0.5652:ℝ)^2/48):=by norm_num [upperRadius,upperRadiusQ]
  change 1.769*t≤length (vsub b a)/(2*upperRadius)
  apply (le_div_iff₀ (by norm_num [upperRadius,upperRadiusQ]:0<2*upperRadius)).mpr
  linarith only [mul_le_mul_of_nonneg_right numeric t0,prod,raw]

/-- Charge the two cut-off boundary edges, their original ear and its actual
SOO neighbor. Both triangles use the same chord, including its length and angle. -/
private theorem double {p : Tariff} (ok : check p=true) (hU : D.rho<upperRadius)
    {f : D.Face} (hf : f∈layer D (Q D) 1) {i : Fin D.B} (e : Ear D f i) :
    (p.debit:ℝ)≤fund D p i+fund D p (N D i)+slack D f+slack D (face D i) := by
  let a:=D.center (O D i)
  let b:=D.center (O D (N D (N D i)))
  let t:=DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i+DiskCovering.N30.Lower.Classification.OwnerTriangle.g D (N D i)
  let d:=length (vsub b a)/(2*upperRadius)
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have s : (scale:ℝ)=2*upperRadius^2:=by norm_num [scale,upperRadius]
  have sp : 0≤(scale:ℝ):=by rw [s];positivity
  have H:=(of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)
  obtain ⟨_,_,order,pos,quadratic⟩:=H
  have slope : 0≤(p.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ):=sub_nonneg.mpr (Rat.cast_le.mpr order)
  have len:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f e.endpoints.2) (D.witness_rods f e.endpoints.1)
  have hi : d≤1:=(div_le_one (by positivity : 0<2*upperRadius)).mpr (by
    change length (vsub b a)≤2*D.rho at len;linarith only [hU,len])
  have lo : 0≤d:=div_nonneg (length_nonneg _) (by positivity)
  let y:=Real.sqrt (1-d^2)
  have sphere : d^2+y^2=1:=by
    have g:=Real.sq_sqrt (show 0≤1-d^2 by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+d by linarith)])
    dsimp [y];linarith only [g]
  have fb:=one_face D 0 U hU.le (f:=f) hf
  rw [zero_mul,add_zero,chord_of_pair D (Finset.mem_filter.mp hf).2 e.distinct e.endpoints.1 e.endpoints.2
      (out D _) (out D _) upperRadius] at fb
  change area f upperRadius≤chordCapacity 0 d at fb
  have areaBound : area f upperRadius≤d+y:=by
    apply fb.trans
    unfold chordCapacity
    apply max_le <;> simp only [zero_mul,add_zero]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (Real.sqrt_nonneg (1-d^2)),sphere]
    · nlinarith only [mul_nonneg lo (Real.sqrt_nonneg (1-d^2)),Real.sqrt_nonneg (1-d^2)]
  have cap : (coefficient p:ℝ)*d+(scale:ℝ)*y≤(loss p:ℝ):=by
    have bound : (coefficient p:ℝ)^2+(scale:ℝ)^2≤(loss p:ℝ)^2:=by exact_mod_cast quadratic
    have norm : ((coefficient p:ℝ)*d+(scale:ℝ)*y)^2≤(coefficient p:ℝ)^2+(scale:ℝ)^2:=by
      calc
        _ ≤ ((coefficient p:ℝ)^2+(scale:ℝ)^2)*(d^2+y^2) := by
          nlinarith only [sq_nonneg ((coefficient p:ℝ)*y-(scale:ℝ)*d)]
        _ = _ := by rw [sphere,mul_one]
    nlinarith only [norm,bound,(Rat.cast_nonneg.mpr pos : 0≤(loss p:ℝ))]
  have part:=mul_le_mul_of_nonneg_left (distance D e hU) slope
  change ((p.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ))*(1.769*t)≤_ * d at part
  have part' : ((p.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ))*t≤(((p.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ))/1.769)*d:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<1.769)]
    linarith only [part]
  have price:=(DiskCovering.N30.Lower.Classification.OwnerTriangle.chord D i hU f e.endpoints.1 e.endpoints.2).2.2
  change (DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ)*t≤cross a b at price
  have he:=ear_identity D e
  have coeff : (coefficient p:ℝ)=((p.slope:ℝ)-(DiskCovering.N30.Lower.Classification.OwnerTriangle.chordRate:ℝ))/1.769+(scale:ℝ):=by
    norm_num [coefficient]
  have budget : (loss p:ℝ)=2*(p.intercept:ℝ)+2*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-(p.debit:ℝ):=by norm_num [loss]
  rw [coeff,budget] at cap
  rw [slack,slack,mass,mass]
  dsimp only [fund,t,a,b] at he price part' ⊢
  rw [←s] at he
  linarith only [he,price,part',cap,mul_le_mul_of_nonneg_left areaBound sp]

theorem account {p : Tariff} (ok : check p=true) (span : MixedSpan D) (root : InteriorVertex D.center)
    (hU : D.rho<upperRadius) :
    (p.debit:ℝ)*(ears D:ℝ) ≤ D.B*(p.intercept:ℝ)+D.faces.card*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-
      (p.slope:ℝ)*(2*Real.pi) := by
  let L:=fun f : ↑(layer D (Q D) 1)=>lists D span f
  have spare (f : D.Face) : 0≤slack D f:=sub_nonneg.mpr (face_charge_le D hU f)
  have one (f : ↑(layer D (Q D) 1)) :
      (∑ _e∈(L f).ears,(p.debit:ℝ))≤
        (∑ i∈(L f).edges,fund D p i)+slack D f.val+(∑ e∈(L f).ears,slack D e) := by
    rcases (L f).shape with ⟨i,_,ed,em⟩|⟨i,e,ed,em⟩
    · rw [ed,em];simp only [Finset.sum_singleton,Finset.sum_empty,add_zero]
      exact add_nonneg (fund_nonneg D ok hU i) (spare f.val)
    · have ne : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
      rw [ed,em,Finset.sum_pair ne,Finset.sum_singleton,Finset.sum_singleton]
      exact double D ok hU f.property e
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>one f)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_biUnion (fun f _ g _ ne=>disjoint_ears D span ne),
    ←Finset.sum_biUnion (fun f _ g _ ne=>disjoint_ears D span ne),
    ←Finset.sum_biUnion (fun f _ g _ ne=>disjoint_edges D span ne)] at paid
  have earsEq : Finset.univ.biUnion (fun f=>(L f).ears)=layer D (Q D) 0:=all_ears D span root
  rw [earsEq] at paid
  have toFaces : (∑ f : ↑(layer D (Q D) 1),slack D f.val)=∑ f∈layer D (Q D) 1,slack D f:=
    (Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (slack D)).symm
  rw [toFaces] at paid
  simp only [Finset.sum_const,nsmul_eq_mul] at paid
  have dis : Disjoint (layer D (Q D) 1) (layer D (Q D) 0):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    have a':=(Finset.mem_filter.mp a).2
    have b':=(Finset.mem_filter.mp b).2
    omega
  have faces:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (layer D (Q D) 1∪layer D (Q D) 0))
    (fun f _ _=>spare f)
  rw [Finset.sum_union dis] at faces
  have boundary:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.biUnion (fun f=>(L f).edges)))
    (fun i _ _=>fund_nonneg D ok hU i)
  have hw:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i,DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i/(2*Real.pi))=1 at hw
  rw [←Finset.sum_div] at hw
  have turn : (∑ i,DiskCovering.N30.Lower.Classification.OwnerTriangle.g D i)=2*Real.pi:=
    by simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hw
  have fs : (∑ i,fund D p i)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D-(p.slope:ℝ)*(2*Real.pi)+D.B*(p.intercept:ℝ):=by
    simp only [fund,DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      turn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have F : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _
  have raw : (∑ f : D.Face,faceFlux D f)=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D:=by
    simp_rw [mass D]
    rw [←Finset.mul_sum,total]
    have eq : (scale:ℝ)=2*upperRadius^2:=by norm_num [scale,upperRadius]
    rw [eq]
    field_simp [show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  have ss : (∑ f : D.Face,slack D f)=D.faces.card*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D:=by
    simp only [slack,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,F,nsmul_eq_mul,raw]
  rw [ss] at faces; rw [fs] at boundary
  unfold ears
  linarith only [paid,faces,boundary]

theorem sixteen_at_most_one (root : InteriorVertex D.center) (hm : D.m≤30) (hb : D.B=16)
    (hU : D.rho<upperRadius) : ears D≤1 := by
  have art:=account D checked.1 (mixed_span_sixteen D hb hU) root hU
  have total:=(diagram_faces D).2
  have bound : (D.faces.card:ℝ)≤42:=by exact_mod_cast (show D.faces.card≤42 by omega)
  rw [hb] at art
  by_contra! bad
  have e : (2:ℝ)≤ears D:=by exact_mod_cast (show 2≤ears D by omega)
  norm_num [sixteen,DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] at art
  linarith only [art,e,bound,Real.pi_gt_d6]

theorem seventeen_at_most_two (root : InteriorVertex D.center) (hm : D.m≤30) (hb : D.B=17)
    (hU : D.rho<upperRadius) : ears D≤2 := by
  have art:=account D checked.2.1 (mixed_span_seventeen D hb hm hU) root hU
  have total:=(diagram_faces D).2
  have bound : (D.faces.card:ℝ)≤41:=by exact_mod_cast (show D.faces.card≤41 by omega)
  rw [hb] at art
  by_contra! bad
  have e : (3:ℝ)≤ears D:=by exact_mod_cast (show 3≤ears D by omega)
  norm_num [seventeen,DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] at art
  linarith only [art,e,bound,Real.pi_gt_d6]

theorem eighteen_at_most_three (root : InteriorVertex D.center) (hm : D.m≤30) (hb : D.B=18)
    (span : MixedSpan D) (hU : D.rho<upperRadius) : ears D≤3 := by
  have art:=account D checked.2.2 span root hU
  have total:=(diagram_faces D).2
  have bound : (D.faces.card:ℝ)≤40:=by exact_mod_cast (show D.faces.card≤40 by omega)
  rw [hb] at art
  by_contra! bad
  have e : (4:ℝ)≤ears D:=by exact_mod_cast (show 4≤ears D by omega)
  norm_num [eighteen,DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] at art
  linarith only [art,e,bound,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.OriginalEarPrice
