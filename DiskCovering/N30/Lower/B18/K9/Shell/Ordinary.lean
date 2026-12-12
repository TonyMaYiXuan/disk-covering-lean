module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Topology
public import DiskCovering.N30.Lower.Classification.B17Profile.Annulus
public import DiskCovering.N30.Lower.Classification.ShortCapsPair
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
meta import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Topology

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineOrdinary
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.BoundaryFacePrices Classification.OwnerEdgeGeometry B16.StarFaceGeometry
open scoped BigOperators

def rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.59,1.5968,1/2⟩
theorem accepted : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=rate) 30 true ⟨0,32768,0,32768⟩=true:=by
  native_decide

def positiveRate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨8.1,1.829,0.55⟩
theorem positive_ok : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=positiveRate) 30 true ⟨0,32768,0,32768⟩=true:=by
  native_decide

noncomputable section
variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

theorem ordinary (i : Fin D.B) :
    7.59*edgeTurn D i-1.5968 ≤ edgeCross D i/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
  have h:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true rate (by norm_num [rate]) (by norm_num [rate]) accepted
    (Classification.B17Profile.Switch.SeventeenProfile.physical D i (D.rho_lt.trans radius_lt_upperRadius)).some
  simpa only [rate,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

theorem face_price (i : Fin D.B) (genuine : face D i∈layer D (Q D) 1) :
    7.59*edgeTurn D i-1.5968 ≤ edgeCross D i/(2*upperRadius^2)-
      (area (face D i) upperRadius+(1/2)*sector D (Q D) (face D i)) := by
  obtain ⟨left,right,distinct⟩:=boundary_labels D i
  have charge:=one_face D (1/2) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius)
    (D.rho_lt.trans radius_lt_upperRadius).le genuine
  rw [chord_of_pair D (Finset.mem_filter.mp genuine).2 distinct left right
      (out D _) (out D _) upperRadius] at charge
  exact (ordinary D i).trans (sub_le_sub_left charge _)

theorem positive (i : Fin D.B) :
    8.1*edgeTurn D i-1.829 ≤ edgeCross D i/(2*upperRadius^2)-chordCapacity (0.55) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
  have h:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true positiveRate (by norm_num [positiveRate]) (by norm_num [positiveRate]) positive_ok
    (Classification.B17Profile.Switch.SeventeenProfile.physical D i (D.rho_lt.trans radius_lt_upperRadius)).some
  simpa only [positiveRate,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h

theorem positive_face (i : Fin D.B) (genuine : face D i∈layer D (Q D) 1) :
    8.1*edgeTurn D i-1.829 ≤ edgeCross D i/(2*upperRadius^2)-
      (area (face D i) upperRadius+(0.55)*sector D (Q D) (face D i)) := by
  obtain ⟨left,right,distinct⟩:=boundary_labels D i
  have charge:=one_face D (0.55) (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius)
    (D.rho_lt.trans radius_lt_upperRadius).le genuine
  rw [chord_of_pair D (Finset.mem_filter.mp genuine).2 distinct left right
      (out D _) (out D _) upperRadius] at charge
  exact (positive D i).trans (sub_le_sub_left charge _)

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineOrdinary
