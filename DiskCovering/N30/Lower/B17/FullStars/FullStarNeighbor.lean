module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxEndpoint

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
open B18.TwoEars B18.TwoEars.Fan B18.K9.Shell.Ears.TwoEars.Fan B18.OriginalEars
open scoped Classical

def walk (select:Box→Bool) : ℕ→Bool→Box→Bool
  | 0,_,r=>select r
  | n+1,b,r=>if select r then true else if b then
      walk select n false {r with A:=smallerA r} && walk select n false {r with a:=smallerA r}
    else walk select n true {r with B:=smallerB r} && walk select n true {r with b:=smallerB r}

def multiplier (r:Rate):ℚ:=r.endpoint/113000
def added (r:Rate) (s:Box):ℚ:=multiplier r*DeepGeometry.Flux.DeepFlux.OneEar.feeQ (B18.TwoEars.Endpoints.RadiusCredit.small s)
def checkAll (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ):Bool:=
  let P:=parameters r k
  decide (0<P.w ∧ 0≤P.b ∧ 0<P.turn ∧ 0≤multiplier r) &&
    walk (fun s=>decide (localBox P (fare+added r s) s).ok) 30 true ⟨0,32768,0,32768⟩

noncomputable section

theorem walk_sound {d g A:ℝ} (D:Domain d g A) (select:Box→Bool) (goal:Prop)
    (hloc:∀s:Box,Fits s D.a D.b → select s=true → goal)
    (tree:walk select 30 true ⟨0,32768,0,32768⟩=true):goal:=by
  have descend (n:ℕ) (b:Bool) (s:Box) (fit:Fits s D.a D.b) (yes:walk select n b s=true):goal:=by
    induction n generalizing b s with
    | zero=>exact hloc s fit yes
    | succ n ih=>
      by_cases ok:select s=true
      · exact hloc s fit ok
      cases b <;> simp only [walk,ite_eq_right ok,Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true] at yes
      · have mid:smallerB s≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have h:=fit.b0;have j:=fit.b1;unfold smallerB;omega
        rcases le_total D.b (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerB s):ℝ) with l|u
        · exact ih true {s with B:=smallerB s} ⟨fit.a0,fit.a1,fit.b0,mid,fit.al,fit.au,fit.bl,l⟩ yes.1
        · exact ih true {s with b:=smallerB s} ⟨fit.a0,fit.a1,mid,fit.b1,fit.al,fit.au,u,fit.bu⟩ yes.2
      · have mid:smallerA s≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have h:=fit.a0;have j:=fit.a1;unfold smallerA;omega
        rcases le_total D.a (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerA s):ℝ) with l|u
        · exact ih false {s with A:=smallerA s} ⟨fit.a0,mid,fit.b0,fit.b1,fit.al,l,fit.bl,fit.bu⟩ yes.1
        · exact ih false {s with a:=smallerA s} ⟨mid,fit.a1,fit.b0,fit.b1,u,fit.au,fit.bl,fit.bu⟩ yes.2
  apply descend 30 true _ _ tree
  constructor <;> first | decide | (simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using D.a_range.1) | (simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using D.b_range.1) |
    (norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt,Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks];linarith only [D.a_range.2,D.b_range.2,Real.pi_lt_d6])

/-- The real endpoint receiving the cut surcharge is also an endpoint of this ordinary edge.
The same owner radius is used for the refund and for the adjacent cut. -/
theorem original {d g A:ℝ} (D:Domain d g A) (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ)
    (pay:checkAll r k fare=true) (z:ℝ) (near:D.floorRadius≤z):
    let P:=parameters r k
    (P.turn:ℝ)*g-A+DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound P d-(multiplier r:ℝ)*DeepGeometry.Flux.DeepFlux.OneEar.fee z≤(fare:ℝ):=by
  let P:=parameters r k
  obtain ⟨yes,tree⟩:=Bool.and_eq_true_iff.mp pay
  obtain ⟨pw,pb,pt,credit0⟩:=of_decide_eq_true yes
  apply walk_sound D _ _ _ tree
  intro s fit ok
  have fit' : Fits (localBox P (fare+added r s) s) D.a D.b:=⟨fit.a0,fit.a1,fit.b0,fit.b1,fit.al,fit.au,fit.bl,fit.bu⟩
  have rate:=accepted D (t:=adjusted P (fare+added r s) s) le_rfl pt
    (localBox P (fare+added r s) s) fit' (of_decide_eq_true ok)
  obtain ⟨upper,lower⟩:=capacity D P pw pb s fit
  have floor : (B18.TwoEars.Endpoints.RadiusCredit.small s:ℝ)≤z:=(strip_radius_bounds D s fit).1.trans near
  have comparison:=mul_le_mul_of_nonneg_left (DeepGeometry.Flux.DeepFlux.OneEar.fee_mono floor) (Rat.cast_nonneg.mpr credit0)
  rw [DeepGeometry.Flux.DeepFlux.OneEar.fee_cast] at comparison
  dsimp only [adjusted,added] at rate
  push_cast at rate
  linarith only [rate,upper,lower,comparison]

variable {ρ:ℝ} (M:StrictModel ρ)

theorem physical (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (price:ℚ) (yes:checkAll r k price=true)
    (i j:Fin M.diagram.B) (endpt:j=i ∨ j=N M.diagram i):
    ((parameters r k).turn:ℝ)*Classification.ShortCaps.edgeTurn M.diagram i
      -Classification.ShortCaps.edgeCross M.diagram i/(2*upperRadius^2)
      +DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.bound (parameters r k) (Classification.B17Profile.Switch.SeventeenProfile.chord M.diagram i)
      -(multiplier r:ℝ)*DeepGeometry.Flux.DeepFlux.OneEar.ownerFee M.diagram j≤(price:ℝ):=by
  let D:=M.diagram
  obtain ⟨S,l,h,_⟩:=located_pair D i (D.rho_lt.trans radius_lt_upperRadius)
  have range:S.floorRadius≤(Mothers.DoubleEarPrice.radius D j)^2:=by
    rw [Mothers.DoubleEarPrice.radius,mul_pow,length_sq]
    rcases endpt with rfl|rfl
    · exact l
    · exact h
  exact original S r k price yes _ range

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor
