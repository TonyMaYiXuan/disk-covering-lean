module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange
public import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarCut
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open B18.Ears.B18Actual.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
open DiskCovering.N30.Lower.B17.FullStars.FullStarCutRange DeepGeometry.Flux.DeepFlux.OneEar
open scoped Classical

def turnCost (P:DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Price) (r:Box) (t:ℚ):ℚ:=P.turn*t-r.x*r.y*Rings.FourStep.gridSin t/2
def charged (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ) (r:Box):Bool:=
  let P:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters v k
  let h:=DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange.box (Rings.FourStep.zLow r) (zHigh r)
  decide (0≤r.x ∧ 0≤r.y ∧ 0≤r.t ∧ r.T≤0.5654 ∧
    (r.T<r.t ∨ 4<Rings.FourStep.zLow r ∨
     (DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange.contains (Rings.FourStep.zLow r) (zHigh r) h ∧
       DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cap P h+max (turnCost P r r.t) (turnCost P r r.T)+
         DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v*(feeQ (r.X^2)+feeQ (r.Y^2))≤fare)))
def axis (r:Box):Fin 3:=if 8*(r.T-r.t)≥max (r.X-r.x) (r.Y-r.y) then 0 else if r.X-r.x≥r.Y-r.y then 2 else 1
def visit (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ):ℕ→Box→Bool
  | 0,r=>decide (certifiedFoot r.x r.X ∧ certifiedFoot r.y r.Y) && charged v k fare (trim r)
  | n+1,r=>
    let c:=trim r
    decide (certifiedFoot r.x r.X ∧ certifiedFoot r.y r.Y) &&
      (charged v k fare c || (visit v k fare n (c.children (axis c)).1 && visit v k fare n (c.children (axis c)).2))
def checkAll (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ):Bool:=
  let P:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters v k
  decide (0<P.w ∧ 0≤P.b ∧ 0<P.turn ∧ 0≤DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v) && visit v k fare 39 polar

noncomputable section
theorem turn_upper (P:DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.Price) (p0:0<P.turn) {r : Box} {x y t : ℝ} (fit : Fits r x y t) (rx : 0≤r.x) (ry : 0≤r.y)
    (a : 0≤r.t) (b : r.T≤0.5654) :
    (P.turn:ℝ)*t-x*y*Real.sin t/2≤(max (turnCost P r r.t) (turnCost P r r.T):ℚ):=by
  obtain ⟨⟨xl,_⟩,⟨yl,_⟩,l,u⟩:=fit
  have aa : (0:ℝ)≤(r.t:ℝ):=Rat.cast_nonneg.mpr a
  have bb : (r.T:ℝ)≤0.5654:=by
    have h:=(Rat.cast_le (K:=ℝ)).mpr b
    push_cast at h
    exact h
  have L : (r.t:ℝ)∈Set.Icc 0 Real.pi:=⟨aa,by linarith only [l,u,bb,Real.pi_gt_d2]⟩
  have U : (r.T:ℝ)∈Set.Icc 0 Real.pi:=⟨aa.trans (l.trans u),by linarith only [bb,Real.pi_gt_d2]⟩
  let k:=(r.x:ℝ)*(r.y:ℝ)/2
  have k0 : 0≤k:=div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr rx) (Rat.cast_nonneg.mpr ry)) (by norm_num)
  have f : ConvexOn ℝ (Set.Icc 0 Real.pi) (fun t : ℝ=>(P.turn:ℝ)*t-k*Real.sin t):=
    (ConvexOn.smul (Rat.cast_nonneg.mpr p0.le) (convexOn_id (convex_Icc _ _))).sub
      (ConcaveOn.smul k0 strictConcaveOn_sin_Icc.concaveOn)
  have line:=f.le_max_of_mem_Icc L U (show t∈Set.Icc (r.t:ℝ) (r.T:ℝ) from ⟨l,u⟩)
  have side (s : ℚ) (low : 0≤s) (high : s≤1.2) :
      (P.turn:ℝ)*(s:ℝ)-k*Real.sin (s:ℝ)≤(turnCost P r s:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left (Rings.FourStep.sine_floor low high) k0
    dsimp only [turnCost,k] at h ⊢
    push_cast
    linarith only [h]
  have prod:=mul_le_mul xl yl (Rat.cast_nonneg.mpr ry) ((Rat.cast_nonneg.mpr rx).trans xl)
  have more:=mul_le_mul_of_nonneg_right prod (Real.sin_nonneg_of_nonneg_of_le_pi (aa.trans l) (u.trans U.2))
  have low:=Rat.cast_le.mp (l.trans u)
  have both:=max_le_max (side r.t a (by linarith only [low,b])) (side r.T (a.trans low) (by linarith only [b]))
  rw [Rat.cast_max]
  dsimp only [k] at line both
  linarith only [line.trans both,more]

theorem scalar {x y g d a b:ℝ} (fit:Fits polar x y g)
    (fa:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot x a) (fb:B18.Ears.B18Actual.TwoEars.Fan.Single.Foot y b) (span:g≤a+b+0.44)
    (h0:0≤d) (h1:d≤1) (law:4*d^2=(x-y)^2+4*x*y*(Real.sin (g/2))^2)
    (v:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ) (ch:checkAll v k fare=true):
    let P:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters v k
    (P.turn:ℝ)*g-x*y*Real.sin g/2+DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound P d+
      (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v:ℝ)*(fee (x^2)+fee (y^2))≤(fare:ℝ):=by
  let P:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters v k
  obtain ⟨pos,done⟩:=Bool.and_eq_true_iff.mp ch
  obtain ⟨pw,pb,pt,pm⟩:=of_decide_eq_true pos
  let goal:=(P.turn:ℝ)*g-x*y*Real.sin g/2+DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound P d+
    (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v:ℝ)*(fee (x^2)+fee (y^2))≤(fare:ℝ)
  have leaf (r:Box) (loc:Fits r x y g) (ok:charged v k fare r=true):goal:=by
    obtain ⟨rx,ry,l,u,empty|long|⟨inside,money⟩⟩:=of_decide_eq_true ok
    · have ne:¬r.T<r.t:=not_lt_of_ge (Rat.cast_le.mp (loc.2.2.1.trans loc.2.2.2))
      exact False.elim (ne empty)
    · have sq:=Rings.FourStep.lower_square r loc rx ry l (by linarith only [u]) law
      have big:(4:ℝ)<(Rings.FourStep.zLow r:ℝ):=by exact_mod_cast long
      exact False.elim (by nlinarith only [sq,big,pow_le_pow_left₀ h0 h1 2])
    · have lo:=Rings.FourStep.lower_square r loc rx ry l (by linarith only [u]) law
      have hi:=upper_square r loc rx ry l u law
      have face:=DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange.bound_of_box P pw pb h0 h1 lo hi _ inside
      have outer:=turn_upper P pt loc rx ry l u
      have ex:=fee_mono (pow_le_pow_left₀ ((Rat.cast_nonneg.mpr rx).trans loc.1.1) loc.1.2 2)
      have ey:=fee_mono (pow_le_pow_left₀ ((Rat.cast_nonneg.mpr ry).trans loc.2.1.1) loc.2.1.2 2)
      rw [←Rat.cast_pow,fee_cast] at ex ey
      have ends:=mul_le_mul_of_nonneg_left (add_le_add ex ey) (Rat.cast_nonneg.mpr pm)
      let h:=DiskCovering.N30.Lower.B17.FullStars.FullStarArcRange.box (Rings.FourStep.zLow r) (zHigh r)
      have bill:(DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.cap P h:ℝ)+(max (turnCost P r r.t) (turnCost P r r.T):ℚ)+
          (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v:ℝ)*((feeQ (r.X^2):ℝ)+(feeQ (r.Y^2):ℝ))≤(fare:ℝ):=by exact_mod_cast money
      dsimp only [goal];linarith only [ends,outer,face,bill]
  have recurse (n:ℕ) (r:Box) (loc:Fits r x y g) (ok:visit v k fare n r=true):goal:=by
    induction n generalizing r with
    | zero=>
      obtain ⟨fs,h⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨left,right⟩:=of_decide_eq_true fs
      exact leaf _ (clipped r loc left right fa fb span) h
    | succ n ih=>
      obtain ⟨fs,h⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨left,right⟩:=of_decide_eq_true fs
      have loc':=clipped r loc left right fa fb span
      rcases Bool.or_eq_true_iff.mp h with paid|both
      · exact leaf _ loc' paid
      obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp both
      rcases B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half _ _ loc' with L|R
      · exact ih _ L one
      · exact ih _ R two
  exact recurse 39 polar fit done

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarCut

namespace DiskCovering.N30.Lower.B17.FullStars.FullStarCut
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B18.TwoEars B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan B18.OriginalEars
open Classification.ShortCaps DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

/-- Both endpoint fees and the opposite SOO chord are measured on the original triangle. -/
theorem physical {ρ:ℝ} (M:StrictModel ρ) (i:Fin M.diagram.B) (f:Subscribers M.diagram)
    (ear:Ear M.diagram f.val i) (v:DiskCovering.N30.Lower.B17.FullStars.FullStarRates.Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key)
    (fare:ℚ) (passed:checkAll v k fare=true):
    let D:=M.diagram;let j:=N D (N D i);let P:=DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters v k
    (P.turn:ℝ)*(edgeTurn D i+edgeTurn D (N D i))-B18.K9.Shell.Ears.NinePath.Retained.wedge D i j+
      DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound P (normalizedChord D upperRadius (Q D) f.val)+
      (DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor.multiplier v:ℝ)*(DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D i+DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D j)≤(fare:ℝ):=by
  let D:=M.diagram;let j:=N D (N D i)
  let g:=edgeTurn D i+edgeTurn D (N D i)
  let d:=normalizedChord D upperRadius (Q D) f.val
  have real:=B18.K9.Shell.Ears.NinePath.Ring.cut_edge D (D.rho_lt.trans radius_lt_upperRadius) ear
  obtain ⟨u,w,fu,fw,span⟩:=real.footprint
  obtain ⟨C,xc,yc,rod,coords⟩:=real.located
  have G:=B18.OriginalEars.ear_geometry D (D.rho_lt.trans radius_lt_upperRadius) f.property ear
  have units (z:Fin D.B):B18.K9.Shell.Ears.NinePath.Ring.outerRadius D z=(q:ℝ)*length (D.center (O D z)):=by
    change length _/upperRadius=_
    rw [show (q:ℝ)=1/upperRadius by norm_num [q,upperRadiusQ,upperRadius]];ring
  have sq:4*d^2=(B18.K9.Shell.Ears.NinePath.Ring.outerRadius D i-B18.K9.Shell.Ears.NinePath.Ring.outerRadius D j)^2+
      4*B18.K9.Shell.Ears.NinePath.Ring.outerRadius D i*B18.K9.Shell.Ears.NinePath.Ring.outerRadius D j*(Real.sin (g/2))^2:=by
    dsimp only [d,j,g]
    simpa only [units,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,edgeTurn] using Ears.Two.TwoEarsTen.RadialFlux.scaled_square G
  have fit:B18.Ears.B18Actual.TwoEars.Fan.Double.Fits DeepGeometry.Flux.DeepFlux.OneEar.polar (B18.K9.Shell.Ears.NinePath.Ring.outerRadius D i)
      (B18.K9.Shell.Ears.NinePath.Ring.outerRadius D j) g:=by
    dsimp only [j,g]
    simpa only [DeepGeometry.Flux.DeepFlux.OneEar.polar,B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,edgeTurn,Rat.cast_sub,Rat.cast_zero,
      Rat.cast_one,Rat.cast_ofScientific] using And.intro real.xrange (And.intro real.yrange (And.intro G.t0 G.t1))
  have paid:=scalar fit fu fw (by simpa using span) G.d0 G.d1 sq v k fare passed
  have measure:=C.measured
  rw [xc,yc] at measure
  have ident (z:Fin D.B):DeepGeometry.Flux.DeepFlux.OneEar.ownerFee D z=DeepGeometry.Flux.DeepFlux.OneEar.fee ((B18.K9.Shell.Ears.NinePath.Ring.outerRadius D z)^2):=by
    rw [units];rfl
  dsimp only [D,j,g] at paid measure ident ⊢
  rw [ident i,ident (N M.diagram (N M.diagram i))]
  linarith only [paid,measure]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarCut
