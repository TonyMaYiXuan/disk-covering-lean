module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutSupport
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxEndpoint
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxEndpoint
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutSupport

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars DiskCovering.N30.Lower.B17.Mothers
noncomputable section

def creditQ (s : ℚ):=(808/113)*DeepGeometry.Flux.DeepFlux.OneEar.feeQ s
def credit (s : ℝ):=(808/113)*DeepGeometry.Flux.DeepFlux.OneEar.fee s
def ordinary : Tariff:=⟨19.99,6.1506,0⟩
def adjacent : Tariff:=⟨19.99,4.4202,0⟩
theorem mono : Monotone credit:=fun _ _ h=>mul_le_mul_of_nonneg_left (DeepGeometry.Flux.DeepFlux.OneEar.fee_mono h) (by norm_num)
theorem copy (x : ℚ) : credit (x:ℝ)=(creditQ x:ℝ):=by simp only [credit,creditQ,DeepGeometry.Flux.DeepFlux.OneEar.fee_cast,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat]

private theorem standard : checkAt (fine:=true) (t:=ordinary) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
private theorem neighbor : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=adjacent) false (fun s=> -creditQ s) 30 true
    ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} (D : RadialStrictVoronoiCover n Root.radius)
theorem owner (i : Fin D.B) :
    19.99*edgeTurn D i-6.1506≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  have h:=affine_at_check true ordinary (by norm_num [ordinary]) (by norm_num [ordinary]) standard (Classification.B17Profile.Switch.SeventeenProfile.physical D i
    (D.rho_lt.trans radius_lt_upperRadius)).some
  simpa only [ordinary,Rat.cast_ofScientific,Rat.cast_zero,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using h

theorem flank (i j : Fin D.B) (endpt : j=i ∨ j=N D i) :
    19.99*edgeTurn D i-4.4202-credit ((Mothers.DoubleEarPrice.radius D j)^2)≤
      edgeCross D i/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,A,B,_⟩:=located_pair D i (D.rho_lt.trans radius_lt_upperRadius)
  have h:=B18.TwoEars.Endpoints.RadiusCredit.certificate false (t:=adjacent) (fun s=> -creditQ s) (fun s=> -credit s)
    (fun _ _ l=>neg_le_neg (mono l)) (fun x=>by rw [copy,Rat.cast_neg])
    (by norm_num [adjacent]) (by norm_num [adjacent]) neighbor S
  have lower : S.floorRadius≤(Mothers.DoubleEarPrice.radius D j)^2:=by
    rw [Mothers.DoubleEarPrice.radius,mul_pow,length_sq]
    rcases endpt with rfl|rfl;exact A;exact B
  norm_num only [adjacent,Bool.false_eq_true,ite_false,add_zero,Rat.cast_ofScientific,Rat.cast_zero] at h
  unfold edgeTurn edgeCross Classification.B17Profile.Switch.SeventeenProfile.chord
  linarith only [h,mono lower]

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutOwners
