module

public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFlux
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxEndpoint
public import DiskCovering.N30.Lower.B17.Mothers.OneEarRing
public import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice
meta import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTenFlux
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxEndpoint
meta import DiskCovering.N30.Lower.B17.Mothers.OneEarRing
meta import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg)
open Mothers.OneEar
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B18.TwoEars B18.TwoEars.Fan B18.OriginalEars B18.Ears.B18Actual.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
noncomputable section

theorem cut_price {a b : Point} {t d : ℝ} (G : EarGeometry a b t d)
    (fit : Fits polar ((q:ℝ)*length a) ((q:ℝ)*length b) t) :
    9.62*t+fee (((q:ℝ)*length a)^2)+fee (((q:ℝ)*length b)^2)-3.865≤
      cross a b/(2*upperRadius^2)-chordCapacity 0.54 d:=by
  let x:=(q:ℝ)*length a;let y:=(q:ℝ)*length b;let h:=(q:ℝ)*Real.sqrt (length a*length b)
  have qpos : 0<(q:ℝ):=by norm_num [q,upperRadiusQ]
  have h0 : 0≤h:=mul_nonneg qpos.le (Real.sqrt_nonneg _)
  have ua:=mul_nonneg (length_nonneg a) (length_nonneg b)
  have hxy : h^2=x*y:=by dsimp only [h]; rw [mul_pow, Real.sq_sqrt ua];dsimp only [x,y];ring
  have x0 : 0≤x:=mul_nonneg qpos.le (length_nonneg _)
  have y0 : 0≤y:=mul_nonneg qpos.le (length_nonneg _)
  have mid : min x y≤h ∧ h≤(x+y)/2:=by
    constructor
    · rcases le_total x y with le|le
      · rw [min_eq_left le];apply (sq_le_sq₀ x0 h0).mp;nlinarith only [hxy,mul_nonneg x0 (sub_nonneg.mpr le)]
      · rw [min_eq_right le];apply (sq_le_sq₀ y0 h0).mp;nlinarith only [hxy,mul_nonneg y0 (sub_nonneg.mpr le)]
    · apply (sq_le_sq₀ h0 (div_nonneg (add_nonneg x0 y0) (by norm_num))).mp
      nlinarith only [hxy,sq_nonneg (x-y)]
  have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
  have sqi : (q:ℝ)^2*upperRadius^2=1:=by rw [←mul_pow,qi,one_pow]
  let w:=max 0 (t/4-0.11)
  have double : max 0 (t/2-11/50)=2*w:=by
    dsimp only [w];by_cases l : 0≤t/4-0.11
    · rw [max_eq_right l,max_eq_right (by linarith only [l] : 0≤t/2-11/50)];ring
    · rw [max_eq_left (le_of_not_ge l),max_eq_left (by linarith only [le_of_not_ge l] : t/2-11/50≤0)];ring
  have foot0:=mul_le_mul_of_nonneg_left G.foot (sq_nonneg (q:ℝ))
  have hc : h^2+(q:ℝ)^2-1≤2*(q:ℝ)*h*Real.cos (2*w):=by
    rw [double] at foot0
    dsimp only [h];nlinarith only [foot0,sqi]
  have foot : ((q:ℝ)-h)^2+4*(q:ℝ)*h*(Real.sin w)^2≤1:=by
    have cos : Real.cos (2*w)=1-2*(Real.sin w)^2:=by
      linarith only [Real.cos_two_mul w,Real.sin_sq_add_cos_sq w]
    rw [cos] at hc;nlinarith only [hc]
  have square : 4*d^2=(x-y)^2+4*x*y*(Real.sin (t/2))^2:=Ears.Two.TwoEarsTen.RadialFlux.scaled_square G
  have area : cross a b/(2*upperRadius^2)=x*y*Real.sin t/2:=by
    rw [G.area,Real.sq_sqrt ua]
    have st : Real.sin t=2*Real.sin (t/2)*Real.cos (t/2):=by convert Real.sin_two_mul (t/2) using 1;ring
    rw [st];dsimp only [x,y]
    rw [show (q:ℝ)=1/upperRadius by norm_num [q,upperRadius,upperRadiusQ]]
    ring
  let goal:=9.62*t+fee (x^2)+fee (y^2)-3.865≤cross a b/(2*upperRadius^2)-chordCapacity 0.54 d
  have leaf (r : Box) (loc : Fits r x y t) (yes : paid r=true) : goal:=by
    obtain ⟨rx,ry,X,Y,lo,hi,case⟩:=of_decide_eq_true yes
    rcases case with bad|bad|⟨i,cost⟩
    · have bound:=foot_lower loc rx ry X Y lo hi mid
      have high : (1:ℝ)<(footLow r:ℝ):=by exact_mod_cast bad
      exact False.elim (not_lt_of_ge (bound.trans foot) high)
    · have bound:=Rings.FourStep.lower_square r loc rx ry lo (by linarith only [hi]) square
      have high : (4:ℝ)<(Rings.FourStep.zLow r:ℝ):=by exact_mod_cast bad
      exfalso;nlinarith only [high,bound,pow_le_pow_left₀ G.d0 G.d1 2]
    · have bound:=Rings.FourStep.lower_square r loc rx ry lo (by linarith only [hi]) square
      have turn:=turn_upper loc rx ry lo hi
      have rate:=chord_support (price i) ⟨le_rfl,(chords_checked i).1⟩ (chords_checked i).2 G.d0 G.d1
      have l0 : ((price i).lin:ℝ)=0:=by simp [price]
      have a0 : ((price i).angle:ℝ)=0.54:=by norm_num [price]
      rw [l0,a0] at rate
      have loss:=mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr (chords_checked i).1)
      have cx:=fee_mono (pow_le_pow_left₀ x0 loc.1.2 2)
      have cy:=fee_mono (pow_le_pow_left₀ y0 loc.2.1.2 2)
      rw [←Rat.cast_pow,fee_cast] at cx cy
      have bill : ((max (turnCost r r.t) (turnCost r r.T):ℚ):ℝ)+(feeQ (r.X^2):ℝ)+(feeQ (r.Y^2):ℝ)+
            ((price i).cap:ℝ)-((price i).quad:ℝ)*(Rings.FourStep.zLow r:ℝ)/4≤3.865:=by
        dsimp only [plateau] at cost
        have c:=(Rat.cast_le (K:=ℝ)).mpr cost
        simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific] using c
      dsimp only [goal];rw [area];linarith only [bill,turn,cx,cy,rate,loss]
  have visit (n : ℕ) (r : Box) (loc : Fits r x y t) (check : inspect n r=true) : goal:=by
    induction n generalizing r with
    | zero=>exact leaf r loc check
    | succ n ih=>
      simp only [inspect,Bool.or_eq_true,Bool.and_eq_true] at check
      rcases check with yes|⟨left,right⟩
      · exact leaf r loc yes
      rcases B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half r (axis r) loc with l|u
      · exact ih _ l left
      · exact ih _ u right
  exact visit 36 polar fit polar_checked

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open Mothers.OneEar
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.TwoEars.Fan B18.OriginalEars B18.Ears.B18Actual.TwoEars.Fan B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Both endpoint fees are evaluated on the very same original sites at which
the two neighboring ordinary edges pay them. The remaining thirteen ordinary
edge faces and the far-side SOO are counted on the original diagram. -/
theorem supply (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (one : ears M.diagram=1) :
    9.62*(2*Real.pi)-13*2.4052-2*2.1224-3.865+
      (∑f∈layer M.diagram (Q M.diagram) 1,dueAt M.diagram 0.54 f)+
      (∑f∈layer M.diagram (Q M.diagram) 0,area f upperRadius)≤∑f : M.diagram.Face,area f upperRadius:=by
  let D:=M.diagram
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨A⟩:=exists_cut D (mixed_span_seventeen D hb hm hU) M.root one
  apply account D 0.54 (by norm_num) (fun j=> -ownerFee D j) 9.62 2.4052 2.1224 3.865
    (ordinary_bill D) _ _ A hb
  · intro j z side;simpa only [sub_eq_add_neg] using neighbor_bill D j z side
  · intro f j link
    let k:=N D (N D j)
    let G:=ear_geometry D hU f.property link
    have range (i : Fin D.B) : (q:ℝ)-1≤Mothers.DoubleEarPrice.radius D i ∧ Mothers.DoubleEarPrice.radius D i≤(q:ℝ):=by
      have h:=B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU i
      change (q:ℝ)-1≤length (D.center (O D i))/upperRadius ∧ length (D.center (O D i))/upperRadius≤(q:ℝ) at h
      have eq : Mothers.DoubleEarPrice.radius D i=length (D.center (O D i))/upperRadius:=by
        rw [Mothers.DoubleEarPrice.radius,show (q:ℝ)=1/upperRadius by norm_num [q,upperRadius,upperRadiusQ]];ring
      simpa only [eq] using h
    have fit : B18.Ears.B18Actual.TwoEars.Fan.Double.Fits polar (Mothers.DoubleEarPrice.radius D j) (Mothers.DoubleEarPrice.radius D k) (Classification.OwnerTriangle.g D j+Classification.OwnerTriangle.g D (N D j)):=by
      simpa only [polar,B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,Rat.cast_sub,Rat.cast_zero,Rat.cast_one,Rat.cast_ofScientific] using
        And.intro (range j) (And.intro (range k) (And.intro G.t0 G.t1))
    have cut:=cut_price G fit
    change _≤_-chordCapacity 0.54 (normalizedChord D upperRadius (Q D) f.val)
    have e1 : Classification.OwnerTriangle.g D j=edgeTurn D j:=rfl
    have e2 : Classification.OwnerTriangle.g D (N D j)=edgeTurn D (N D j):=rfl
    dsimp only [ownerFee,Mothers.DoubleEarPrice.radius]
    linarith only [cut,e1,e2]

include P in
theorem need (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (one : ears M.diagram=1)
    (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) :
    2626347023307/107374182400+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤
      (∑f∈layer M.diagram (Q M.diagram) 3,Ears.Two.TwoEarsTen.Labels.core M.diagram w f)+
      ∑f∈layer M.diagram (Q M.diagram) 2,Ears.Two.TwoEarsTen.High.outer M.diagram f:=by
  have h:=Ears.Two.TwoEarsTen.High.need_from_boundary M P whole w _ (supply M hm hb one)
  linarith only [h,Real.pi_gt_d20]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.ZeroEar
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B18.TwoEars
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralBarrier Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

def tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.96,1.7715,0.54⟩

theorem regular_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=tariff) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem boundary (D : RadialStrictVoronoiCover n Root.radius) (hm : D.m≤30) (hb : D.B=17) (empty : ears D=0) :
    7.96*(2*Real.pi)-17*1.7715+(∑ f∈layer D (Q D) 1,dueAt D 0.54 f)+
    (∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have single:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm hb empty hU
  have h (i : Fin D.B) : 7.96*edgeTurn D i-1.7715≤edgeCross D i/(2*upperRadius^2)-dueAt D 0.54 (face D i):=by
    have mem : face D i∈layer D (Q D) 1:=single ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    rw [dueAt,chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D _) (out D _) upperRadius]
    have pair:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true tariff (by norm_num [tariff]) (by norm_num [tariff]) regular_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
    simpa only [tariff,Rat.cast_ofScientific,edgeTurn,edgeCross] using pair
  have hbR : (D.B:ℝ)=17:=by exact_mod_cast hb
  have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>h i
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hbR,←Finset.sum_div] at all
  rw [←single,Finset.sum_image (Classification.ThreeEdge.no_ears_injective D empty).injOn,
    show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp empty,Finset.sum_empty,Classification.B17Profile.Outer.SeventeenProfile.total]
  norm_num only [Nat.cast_ofNat] at all ⊢
  have fl : Classification.OwnerAreaBudget.flux D=∑ i,edgeCross D i:=rfl
  rw [fl]
  linarith only [all]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

include P in
/-- The exact zero-ear lower bill for both original bare mothers, allowing a distinct
deep-angle price at each physical site. The collar uses the same SSO faces as the core. -/
theorem need (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (none : ears M.diagram=0)
    (whole : originalBlock M.root=Q M.diagram) (w : Fin M.diagram.m→ℝ) :
    100036553363/4294967296+(∑v∈deepSites M.diagram.center,w v)*(2*Real.pi)≤
      (∑f∈layer M.diagram (Q M.diagram) 3,Ears.Two.TwoEarsTen.Labels.core M.diagram w f)+
      ∑f∈layer M.diagram (Q M.diagram) 2,Ears.Two.TwoEarsTen.High.outer M.diagram f:=by
  have h:=Ears.Two.TwoEarsTen.High.need_from_boundary M P whole w _ (boundary M.diagram hm hb none)
  linarith only [h,Real.pi_gt_d20]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.ZeroEar
