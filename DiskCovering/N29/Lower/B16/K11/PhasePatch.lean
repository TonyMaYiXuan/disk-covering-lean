module

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.N29.Lower.B16.K11.PhasePatchBlocks
public import DiskCovering.N29.Lower.B16.K11.FilledBlocks
public import DiskCovering.N29.Lower.B16.K11.BoundaryBlocks.Block000
public import DiskCovering.N29.Lower.B16.K11.BoundaryBlocks.Block001
public import DiskCovering.N29.Lower.B16.K11.AnchorBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.AnchorBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.JointRouteBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.PolynomialCheck
public import DiskCovering.N29.Lower.B16.K11.PolynomialBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.PolynomialBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.SectorBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.SectorBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.SectorBlocks.Group02
public import DiskCovering.N29.Lower.B16.K11.SpecialSectorBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.SpecialSectorBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.AreaController
public import DiskCovering.N29.Lower.B16.K11.ScreenGate

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.PhasePatch

def item (j : Fin 15) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry × List Ticket :=
  Block000.item (j.val-0)

theorem paid (j : Fin 15) : check (item j).1 (item j).2=true := by
  have bound : j.val < 15 := j.isLt
  unfold item
  exact Block000.checked ⟨j.val-0,by omega⟩

def Covered (i : Id) : Prop := ∃ j : Fin 15,(item j).1.word = i

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.PhasePatch
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled

def entry (j : Fin 29) : Entry :=
  read Block000.tab (j.val-0)

theorem checked (j : Fin 29) :
    DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.check (entry j).src = true ∧ comparisonFor (entry j).src (entry j).pose (entry j).word = true := by
  have bound : j.val < 29 := j.isLt
  unfold entry
  exact Block000.pass.2 ⟨j.val-0, by omega⟩

def Covered (i : Id) : Prop := ∃ j : Fin 29,(entry j).word = i

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice

def item (j : Fin 74) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry × Charges :=
  if j.val < 40 then BoundaryBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.Block000.item (j.val-0) else
  BoundaryBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.Block001.item (j.val-40)

theorem paid (j : Fin 74) : check (item j).1 (item j).2=true := by
  have bound : j.val < 74 := j.isLt
  unfold item
  by_cases h0 : j.val < 40
  · rw [ite_eq_left h0]
    exact BoundaryBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  exact BoundaryBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.Block001.checked ⟨j.val-40,by omega⟩

def Covered (i : Id) : Prop := ∃ j : Fin 74,(item j).1.word = i

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
open AnchorBlocks.Classification.SixteenRingCore.Eleven.Annular.Anchor (anchorBlock000 anchorBlock001 anchorBlock002 anchorBlock003 anchorBlock004 anchorBlock005 anchorBlock006)

theorem all_matrices (i : Id) (live : (anchored i).isSome = true) : schurCheck i = true := by
  have bound : i.val < 9312 := i.isLt
  by_cases below0 : i.val < 1696
  · exact anchorBlock_at anchorBlock000 i (by omega) (by omega) live
  by_cases below1 : i.val < 3257
  · exact anchorBlock_at anchorBlock001 i (by omega) (by omega) live
  by_cases below2 : i.val < 4838
  · exact anchorBlock_at anchorBlock002 i (by omega) (by omega) live
  by_cases below3 : i.val < 6742
  · exact anchorBlock_at anchorBlock003 i (by omega) (by omega) live
  by_cases below4 : i.val < 7513
  · exact anchorBlock_at anchorBlock004 i (by omega) (by omega) live
  by_cases below5 : i.val < 8827
  · exact anchorBlock_at anchorBlock005 i (by omega) (by omega) live
  exact anchorBlock_at anchorBlock006 i (by omega) (by omega) live

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule

theorem original (i : Id) (active : live i = true) : Located i := by
  have bound : i.val < 9312 := i.isLt
  by_cases h0 : i.val < 4234
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block000.ok i active (by omega) (by omega)
  by_cases h1 : i.val < 6185
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block001.ok i active (by omega) (by omega)
  by_cases h2 : i.val < 7069
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block002.ok i active (by omega) (by omega)
  by_cases h3 : i.val < 8685
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block003.ok i active (by omega) (by omega)
  by_cases h4 : i.val < 8917
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block004.ok i active (by omega) (by omega)
  by_cases h5 : i.val < 8976
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block005.ok i active (by omega) (by omega)
  by_cases h6 : i.val < 9115
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block006.ok i active (by omega) (by omega)
  by_cases h7 : i.val < 9289
  · exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block007.ok i active (by omega) (by omega)
  exact locate_range JointRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule.Block008.ok i active (by omega) (by omega)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint.Schedule
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed

theorem original_polynomial (i : Id) (active : condition i = true) :
    checkFast i = true := by
  have bound : i.val < 9312 := i.isLt
  by_cases h0 : i.val < 1585
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block000.checked i active (by omega) (by omega)
  by_cases h1 : i.val < 3465
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block001.checked i active (by omega) (by omega)
  by_cases h2 : i.val < 3891
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block002.checked i active (by omega) (by omega)
  by_cases h3 : i.val < 4357
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block003.checked i active (by omega) (by omega)
  by_cases h4 : i.val < 4818
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block004.checked i active (by omega) (by omega)
  by_cases h5 : i.val < 5365
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block005.checked i active (by omega) (by omega)
  by_cases h6 : i.val < 5743
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block006.checked i active (by omega) (by omega)
  by_cases h7 : i.val < 5930
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block007.checked i active (by omega) (by omega)
  by_cases h8 : i.val < 6255
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block008.checked i active (by omega) (by omega)
  by_cases h9 : i.val < 6657
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block009.checked i active (by omega) (by omega)
  by_cases h10 : i.val < 7514
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block010.checked i active (by omega) (by omega)
  by_cases h11 : i.val < 7764
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block011.checked i active (by omega) (by omega)
  by_cases h12 : i.val < 7945
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block012.checked i active (by omega) (by omega)
  by_cases h13 : i.val < 8272
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block013.checked i active (by omega) (by omega)
  by_cases h14 : i.val < 8566
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block014.checked i active (by omega) (by omega)
  by_cases h15 : i.val < 8746
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block015.checked i active (by omega) (by omega)
  by_cases h16 : i.val < 9094
  · exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block016.checked i active (by omega) (by omega)
  exact rangeCheckFast_paid PolynomialBlocks.Classification.SixteenRingCore.Eleven.Annular.Price.Signed.Block017.checked i active (by omega) (by omega)

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
abbrev Index := Fin 757
def item (j : Index) : Receipt :=
  if j.val<44 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block000.item (j.val-0) else
  if j.val<88 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block001.item (j.val-44) else
  if j.val<132 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block002.item (j.val-88) else
  if j.val<176 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block003.item (j.val-132) else
  if j.val<220 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block004.item (j.val-176) else
  if j.val<264 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block005.item (j.val-220) else
  if j.val<308 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block006.item (j.val-264) else
  if j.val<352 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block007.item (j.val-308) else
  if j.val<396 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block008.item (j.val-352) else
  if j.val<440 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block009.item (j.val-396) else
  if j.val<484 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block010.item (j.val-440) else
  if j.val<528 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block011.item (j.val-484) else
  if j.val<572 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block012.item (j.val-528) else
  if j.val<616 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block013.item (j.val-572) else
  if j.val<660 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block014.item (j.val-616) else
  if j.val<704 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block015.item (j.val-660) else
  if j.val<748 then SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block016.item (j.val-704) else
  SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block017.item (j.val-748)

theorem paid (j : Index) : check (item j)=true := by
  have b:=j.isLt
  unfold item
  by_cases h0 : j.val<44
  · rw [ite_eq_left h0];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val<88
  · rw [ite_eq_left h1];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block001.checked ⟨j.val-44,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val<132
  · rw [ite_eq_left h2];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block002.checked ⟨j.val-88,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val<176
  · rw [ite_eq_left h3];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block003.checked ⟨j.val-132,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val<220
  · rw [ite_eq_left h4];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block004.checked ⟨j.val-176,by omega⟩
  rw [ite_eq_right h4]
  by_cases h5 : j.val<264
  · rw [ite_eq_left h5];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block005.checked ⟨j.val-220,by omega⟩
  rw [ite_eq_right h5]
  by_cases h6 : j.val<308
  · rw [ite_eq_left h6];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block006.checked ⟨j.val-264,by omega⟩
  rw [ite_eq_right h6]
  by_cases h7 : j.val<352
  · rw [ite_eq_left h7];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block007.checked ⟨j.val-308,by omega⟩
  rw [ite_eq_right h7]
  by_cases h8 : j.val<396
  · rw [ite_eq_left h8];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block008.checked ⟨j.val-352,by omega⟩
  rw [ite_eq_right h8]
  by_cases h9 : j.val<440
  · rw [ite_eq_left h9];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block009.checked ⟨j.val-396,by omega⟩
  rw [ite_eq_right h9]
  by_cases h10 : j.val<484
  · rw [ite_eq_left h10];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block010.checked ⟨j.val-440,by omega⟩
  rw [ite_eq_right h10]
  by_cases h11 : j.val<528
  · rw [ite_eq_left h11];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block011.checked ⟨j.val-484,by omega⟩
  rw [ite_eq_right h11]
  by_cases h12 : j.val<572
  · rw [ite_eq_left h12];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block012.checked ⟨j.val-528,by omega⟩
  rw [ite_eq_right h12]
  by_cases h13 : j.val<616
  · rw [ite_eq_left h13];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block013.checked ⟨j.val-572,by omega⟩
  rw [ite_eq_right h13]
  by_cases h14 : j.val<660
  · rw [ite_eq_left h14];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block014.checked ⟨j.val-616,by omega⟩
  rw [ite_eq_right h14]
  by_cases h15 : j.val<704
  · rw [ite_eq_left h15];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block015.checked ⟨j.val-660,by omega⟩
  rw [ite_eq_right h15]
  by_cases h16 : j.val<748
  · rw [ite_eq_left h16];exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block016.checked ⟨j.val-704,by omega⟩
  rw [ite_eq_right h16]
  exact SectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Block017.checked ⟨j.val-748,by omega⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special
abbrev Index := Fin 881
def item (j : Index) : Receipt :=
  if j.val<46 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block000.item (j.val-0) else
  if j.val<92 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block001.item (j.val-46) else
  if j.val<138 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block002.item (j.val-92) else
  if j.val<184 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block003.item (j.val-138) else
  if j.val<230 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block004.item (j.val-184) else
  if j.val<276 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block005.item (j.val-230) else
  if j.val<322 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block006.item (j.val-276) else
  if j.val<368 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block007.item (j.val-322) else
  if j.val<414 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block008.item (j.val-368) else
  if j.val<460 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block009.item (j.val-414) else
  if j.val<506 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block010.item (j.val-460) else
  if j.val<552 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block011.item (j.val-506) else
  if j.val<598 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block012.item (j.val-552) else
  if j.val<644 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block013.item (j.val-598) else
  if j.val<690 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block014.item (j.val-644) else
  if j.val<736 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block015.item (j.val-690) else
  if j.val<782 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block016.item (j.val-736) else
  if j.val<828 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block017.item (j.val-782) else
  if j.val<874 then SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block018.item (j.val-828) else
  SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block019.item (j.val-874)

theorem paid (j : Index) : check (item j)=true := by
  have b:=j.isLt
  unfold item
  by_cases h0 : j.val<46
  · rw [ite_eq_left h0];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val<92
  · rw [ite_eq_left h1];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block001.checked ⟨j.val-46,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val<138
  · rw [ite_eq_left h2];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block002.checked ⟨j.val-92,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val<184
  · rw [ite_eq_left h3];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block003.checked ⟨j.val-138,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val<230
  · rw [ite_eq_left h4];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block004.checked ⟨j.val-184,by omega⟩
  rw [ite_eq_right h4]
  by_cases h5 : j.val<276
  · rw [ite_eq_left h5];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block005.checked ⟨j.val-230,by omega⟩
  rw [ite_eq_right h5]
  by_cases h6 : j.val<322
  · rw [ite_eq_left h6];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block006.checked ⟨j.val-276,by omega⟩
  rw [ite_eq_right h6]
  by_cases h7 : j.val<368
  · rw [ite_eq_left h7];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block007.checked ⟨j.val-322,by omega⟩
  rw [ite_eq_right h7]
  by_cases h8 : j.val<414
  · rw [ite_eq_left h8];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block008.checked ⟨j.val-368,by omega⟩
  rw [ite_eq_right h8]
  by_cases h9 : j.val<460
  · rw [ite_eq_left h9];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block009.checked ⟨j.val-414,by omega⟩
  rw [ite_eq_right h9]
  by_cases h10 : j.val<506
  · rw [ite_eq_left h10];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block010.checked ⟨j.val-460,by omega⟩
  rw [ite_eq_right h10]
  by_cases h11 : j.val<552
  · rw [ite_eq_left h11];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block011.checked ⟨j.val-506,by omega⟩
  rw [ite_eq_right h11]
  by_cases h12 : j.val<598
  · rw [ite_eq_left h12];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block012.checked ⟨j.val-552,by omega⟩
  rw [ite_eq_right h12]
  by_cases h13 : j.val<644
  · rw [ite_eq_left h13];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block013.checked ⟨j.val-598,by omega⟩
  rw [ite_eq_right h13]
  by_cases h14 : j.val<690
  · rw [ite_eq_left h14];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block014.checked ⟨j.val-644,by omega⟩
  rw [ite_eq_right h14]
  by_cases h15 : j.val<736
  · rw [ite_eq_left h15];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block015.checked ⟨j.val-690,by omega⟩
  rw [ite_eq_right h15]
  by_cases h16 : j.val<782
  · rw [ite_eq_left h16];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block016.checked ⟨j.val-736,by omega⟩
  rw [ite_eq_right h16]
  by_cases h17 : j.val<828
  · rw [ite_eq_left h17];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block017.checked ⟨j.val-782,by omega⟩
  rw [ite_eq_right h17]
  by_cases h18 : j.val<874
  · rw [ite_eq_left h18];exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block018.checked ⟨j.val-828,by omega⟩
  rw [ite_eq_right h18]
  exact SpecialSectorBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special.Block019.checked ⟨j.val-874,by omega⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector.Special
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length sqNorm vsub)
open Geometry.Rod (orient)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry (L T Link)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes polygon)
open scoped BigOperators Classical
noncomputable section

private theorem plus (z : V→Point) (p q : E) : eval z (p++q)=eval z p+eval z q := by
  induction p with
  | nil => simp [eval]
  | cons t ts ih => simp [eval,ih,add_assoc]

private theorem multiply (z : V→Point) (q : ℚ) (p : E) : eval z (scale q p)=(q:ℝ)*eval z p := by
  induction p with
  | nil => simp [scale,eval]
  | cons t ts ih =>
    change ((q*t.1:ℚ):ℝ)*t.2.eval z+eval z (scale q ts)=_
    rw [ih,Rat.cast_mul]
    simp [eval];ring

private theorem readSum {α : Type} (z : V→Point) (ts : List α) (f : α→E) :
    eval z (sum ts f)=(ts.map (fun t=>eval z (f t))).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change eval z (f t++sum ts f)=_
    rw [plus,ih,List.map_cons,List.sum_cons]

private theorem lifted {n : Nat} (z : V→Point) (f : Fin n→V) (p : Terms n) :
    eval z (lift f p)=eval (z∘f) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨q,t⟩
    cases t <;> simp [lift,atom,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Function.comp_def] at ih ⊢ <;> exact ih

private theorem sumBound {α : Type} {xs : List α} {f h : α→ℝ} (le : ∀ t∈xs,f t≤h t) :
    (xs.map f).sum≤(xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons t ts ih => exact add_le_add (le t (by simp)) (ih (fun a ha=>le a (by simp [ha])))

private theorem coins {α : Type} (xs : List α) (f : α→ℚ) (c : ℝ) :
    (xs.map (fun t=>(f t:ℝ)*c)).sum=((xs.map f).sum:ℝ)*c := by
  induction xs with
  | nil => simp
  | cons t ts ih => simp [ih,add_mul]

private theorem signedArea (z : V→Point) (t : T) : eval z (orient t)=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.area (z∘tag) t := by
  simp [orient,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.area,Geometry.Rod.orient,vsub,cross]; ring

variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem excludes (s : Receipt) (ok : check s=true) (Z : Placed W (g s.ear.entry.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g s.ear.entry.word) Z.z r) (areas : AreaWallet (g s.ear.entry.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (tiles : Tiles (g s.ear.entry.word)) {shape : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape}
    (C : SignedCore.Cut.Chart (Z.z∘inn) shape r) (swap : Bool) (seen : location s shape C.back C.start swap) : False := by
  let e:=s.ear.entry
  let old:=points e.pose e.word Z.z
  let x:=Z.z∘inn
  let fresh:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.pts C swap
  let z : V→Point:=fun i=>if h:i.val<92 then old ⟨i.val,h⟩ else fresh ⟨i.val-81,by omega⟩
  have same : z∘castOld=old := by funext i;simp [z,castOld,i.isLt]
  obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨comparison,psd⟩:=Bool.and_eq_true_iff.mp rest
  obtain ⟨positive,count,neg,cash⟩:=of_decide_eq_true comparison
  obtain ⟨adj,faces,ears,links⟩:=seen
  have aligned:= (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  have alignedShell:=of_decide_eq_true (Bool.and_eq_true_iff.mp aligned).1
  have rim (j : S) : old (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j)=x j := by
    obtain ⟨turn,images⟩:=alignedShell
    simp [old,points,e,turn,images,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,x,Function.comp_def]
  have atV : z∘tag=fresh := by
    funext i
    by_cases h:i.val<11
    · let j : S:=⟨i.val,h⟩
      have id : i=shellSite j := Fin.ext rfl
      rw [id]
      have hj : (shellSite j).val<11 := j.isLt
      rw [Function.comp_apply,tag,dite_eq_left hj]
      rw [show (⟨(shellSite j).val,hj⟩:S)=j from Fin.ext rfl]
      exact ((congrFun same _).trans (rim j)).trans (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.rim C swap j).symm
    · change z (tag i)=_
      simp [z,tag,h,show ¬i.val+81<92 by omega,fresh]
  have poly : eval old (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x := by
    rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.polygon_value]
    simp [polygon,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Finset.sum_div,rim]
  have transfer:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.transfer C swap (triples s) faces
  let U:ℝ:=Root.cap
  let A:ℝ:=DiskCovering.N29.Lower.Classification.OriginalArea.faceCap
  let T:=(triples s).map (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore.area fresh)
  have bounded (f : Face) (hf : f∈s.faces) : eval z (rods f)≤(weight f:ℝ)*U^2 := by
    have mem : f.sites∈triples s := List.mem_append_right _ (List.mem_map_of_mem hf)
    obtain ⟨w,disk⟩:=transfer.1 _ mem
    have p:=positive f hf
    have hp : 0<(f.a:ℝ)+f.b+f.c := by
      have pos : 0<(weight f:ℝ) := (Rat.cast_pos (K:=ℝ)).2 p
      simpa only [weight,Rat.cast_add,Rat.cast_natCast] using pos
    have leg:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.transfer (fresh f.sites.1) (fresh f.sites.2.1) (fresh f.sites.2.2) w f.a f.b f.c (r^2)
      (by positivity) (by positivity) (by positivity) hp (disk _ (by simp [nodes])) (disk _ (by simp [nodes])) (disk _ (by simp [nodes]))
    have pay:=leg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) hp.le)
    have v (j : L) : z (tag j)=fresh j := congrFun atV j
    simpa only [rods,weight,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,v,add_zero,add_assoc] using pay
  have travel (l : Link) (hl : l∈s.links) : eval z (bond l)≤((l.weight:ℚ)*(2*l.hops)^2:ℚ)*U^2 := by
    have leg:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.rods C M.covering.1 l (links l hl)
    have v (j : S) : z (tag (shellSite j))=x j := (congrFun atV _).trans (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.rim C swap j)
    simp only [bond,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,v,Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,add_zero]
    have pay:=mul_le_mul_of_nonneg_left (leg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) (sq_nonneg _)))
      (show 0≤(l.weight:ℝ) by positivity)
    linarith only [pay]
  have radii : (s.small:ℝ)*sqNorm (fresh 11)≤s.small*(coreRadius:ℝ)^2 ∧
      (s.big:ℝ)*sqNorm (fresh 12)≤s.big*(coreRadius:ℝ)^2 := by
    rcases adj with edge|⟨a,k⟩
    · exact ⟨mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.radial C swap edge false) (by positivity),
        mul_le_mul_of_nonneg_left (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.radial C swap edge true) (by positivity)⟩
    · simp [a,k]
  obtain ⟨left,right⟩:=radii
  have rimBound:=(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.radial Z M.covering.1 cap tiles).inner s.seam
  have mark:=mul_le_mul_of_nonneg_left rimBound (show 0≤(s.radial:ℝ) by positivity)
  have inside := transfer.2.1
  have remain : (s.upper:ℝ)*(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x-T.sum)≤(s.upper:ℝ)*(13-(triples s).length)*A*U^2 := by
    have coeff : 0≤(13-((triples s).length:ℝ))*A := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast count)) (by norm_num [A,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap])
    have h:=mul_le_mul_of_nonneg_left (inside.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) coeff))
      (show 0≤(s.upper:ℝ) by positivity)
    linarith only [h]
  have reverse : (s.lower:ℝ)*(T.sum-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x)=0 := by
    rcases neg with z|all
    · simp [z]
    · rw [transfer.2.2 all];simp [T,fresh]
  have oldBill := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.estimate s.ear valid Z fees areas M cap tiles C ears
  have total := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ psd z
  have vs (j : L) : z (tag j)=fresh j := congrFun atV j
  have tri := sumBound bounded
  have arcs := sumBound travel
  rw [coins] at tri arcs
  rw [plus,lifted,same] at total
  simp only [shapeForm,plus,multiply,lifted,same,poly,readSum,signedArea,atV,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,vs,
    Rat.cast_neg,Rat.cast_sub,Rat.cast_natCast,add_zero] at total
  have seam : fresh (shellSite s.seam)=x s.seam := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.rim C swap s.seam
  rw [seam] at total
  change (s.radial:ℝ)*(1-3*U)^2≤(s.radial:ℝ)*sqNorm (x s.seam) at mark
  change eval old (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.form s.ear)≤_ at oldBill
  have paid : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.cost s.ear:ℝ)+(bill s:ℝ)<0 := by exact_mod_cast cash
  simp only [bill,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] at paid
  change 0≤eval old (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.form s.ear)+_ at total
  dsimp only [T,U,A,fresh] at mark remain reverse tri arcs left right total ⊢
  nlinarith only [oldBill,remain,reverse,tri,arcs,left,right,mark,total,paid]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
def unpack (data : Array Int) (off n : Nat) := (List.range n).foldl (fun t k =>
  let pos:=(data.getD (off+2*k) 0).toNat
  if p:pos<t.size then t.set pos (data.getD (off+2*k+1) 0) else t) (Array.replicate 56628 (-1:Int))

def address (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) := (2*s.val+(if b then 1 else 0))*11+a.val
def pick (data : Array Int) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Shifted.Sector.Index×Bool :=
  let i:=(data.getD (address s b a) (-1)).toNat
  (⟨(i/2)%_,Nat.mod_lt _ (by decide)⟩,i.testBit 0)

def exactCase (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.Menu) (data : Array Int) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Prop :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.covers m s b a ∨ let q:=pick data s b a; let row:=Shifted.Sector.item q.1
    row.ear.entry.word=m.word ∧ Shifted.Sector.location row s b a q.2
instance (m : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.Menu) (data : Array Int) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Decidable (exactCase m data s b a) := by
  unfold exactCase
  infer_instance

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal
