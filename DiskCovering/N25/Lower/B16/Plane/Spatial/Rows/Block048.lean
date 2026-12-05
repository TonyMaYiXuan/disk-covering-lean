module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block018
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block019
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block020
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block018
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block019
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block020
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block048

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block018.entry ++
  (List.finRange 12).map Scalars.Block019.entry ++
  (List.finRange 12).map Scalars.Block020.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block018.checked j
  · rw [← hj]; exact Scalars.Block019.checked j
  · rw [← hj]; exact Scalars.Block020.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(143544058227/20678125000)), (1,(143544058227/20678125000)), (2,(143544058227/20678125000)), (3,(143544058227/20678125000)), (26,-2), (108,(3141027/6250000)), (112,(3141027/6250000))], (2405941959942747/2067812500000000)⟩,
  ⟨#[(0,(1636499476683/165425000000)), (1,(1636499476683/165425000000)), (2,(1636499476683/165425000000)), (3,(1636499476683/165425000000)), (26,-2), (108,(16754319/25000000)), (112,(16754319/25000000))], (19129042382947587/8271250000000000)⟩,
  ⟨#[(0,(84501310069/93512500000)), (1,(84501310069/93512500000)), (2,(84501310069/93512500000)), (3,(84501310069/93512500000)), (4,(84501310069/93512500000)), (5,(84501310069/93512500000)), (6,(84501310069/93512500000)), (7,(84501310069/93512500000)), (108,(4884703/5000000)), (116,(4884703/5000000)), (124,-2), (130,-2)], (3646316030787419/9351250000000000)⟩,
  ⟨#[(0,(472318907797/374050000000)), (1,(472318907797/374050000000)), (2,(472318907797/374050000000)), (3,(472318907797/374050000000)), (4,(472318907797/374050000000)), (5,(472318907797/374050000000)), (6,(472318907797/374050000000)), (7,(472318907797/374050000000)), (108,(99980289/100000000)), (116,(99980289/100000000)), (124,-2), (130,-2)], (2989306367447213/4675625000000000)⟩,
  ⟨#[(4,(-84501310069/93512500000)), (5,(-84501310069/93512500000)), (6,(-84501310069/93512500000)), (7,(-84501310069/93512500000)), (8,(-84501310069/93512500000)), (9,(-84501310069/93512500000)), (10,(-84501310069/93512500000)), (11,(-84501310069/93512500000)), (112,(4884703/5000000)), (120,(4884703/5000000)), (126,-2), (134,-2)], (-4803814976112581/9351250000000000)⟩,
  ⟨#[(4,(-188927105873/149620000000)), (5,(-188927105873/149620000000)), (6,(-188927105873/149620000000)), (7,(-188927105873/149620000000)), (8,(-188927105873/149620000000)), (9,(-188927105873/149620000000)), (10,(-188927105873/149620000000)), (11,(-188927105873/149620000000)), (112,(99980289/100000000)), (120,(99980289/100000000)), (126,-2), (134,-2)], (-1165869170342283/1870250000000000)⟩,
  ⟨#[(6,(2113674459463/229350000000)), (7,(2113674459463/229350000000)), (34,-2), (114,(16017423/50000000)), (116,(16017423/50000000))], (365665681487099/382250000000000)⟩,
  ⟨#[(6,(970547265071/76450000000)), (7,(970547265071/76450000000)), (34,-2), (114,(11326663/25000000)), (116,(11326663/25000000))], (14526180916317657/7645000000000000)⟩,
  ⟨#[(6,(-168178727691/159775000000)), (7,(-168178727691/159775000000)), (8,(-168178727691/159775000000)), (9,(-168178727691/159775000000)), (10,(-168178727691/159775000000)), (11,(-168178727691/159775000000)), (12,(-168178727691/159775000000)), (13,(-168178727691/159775000000)), (114,(97894797/100000000)), (122,(97894797/100000000)), (128,-2), (136,-2)], (-9509329799832213/15977500000000000)⟩,
  ⟨#[(6,(-116176835361/79887500000)), (7,(-116176835361/79887500000)), (8,(-116176835361/79887500000)), (9,(-116176835361/79887500000)), (10,(-116176835361/79887500000)), (11,(-116176835361/79887500000)), (12,(-116176835361/79887500000)), (13,(-116176835361/79887500000)), (114,(99998859/100000000)), (122,(99998859/100000000)), (128,-2), (136,-2)], (-728312580878109/998593750000000)⟩,
  ⟨#[(8,(4040417159149/434200000000)), (9,(4040417159149/434200000000)), (36,-2), (116,(32896553/100000000)), (118,(32896553/100000000))], (4311125108811983/4342000000000000)⟩,
  ⟨#[(8,(1373942160717/108550000000)), (9,(1373942160717/108550000000)), (36,-2), (116,(11358159/25000000)), (118,(11358159/25000000))], (5156404929170901/2713750000000000)⟩,
  ⟨#[(10,(4040417159149/434200000000)), (11,(4040417159149/434200000000)), (38,-2), (118,(32896553/100000000)), (120,(32896553/100000000))], (4311125108811983/4342000000000000)⟩,
  ⟨#[(10,(1373942160717/108550000000)), (11,(1373942160717/108550000000)), (38,-2), (118,(11358159/25000000)), (120,(11358159/25000000))], (5156404929170901/2713750000000000)⟩,
  ⟨#[(12,(2113674459463/229350000000)), (13,(2113674459463/229350000000)), (40,-2), (120,(16017423/50000000)), (122,(16017423/50000000))], (365665681487099/382250000000000)⟩,
  ⟨#[(12,(970547265071/76450000000)), (13,(970547265071/76450000000)), (40,-2), (120,(11326663/25000000)), (122,(11326663/25000000))], (14526180916317657/7645000000000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨277,
    "1c 3 k 0 2 7 8 3s 3t 3 l @8,6 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9 0 a 0 b 0 c 0 d 0 e 0 f 7 0 2 16 17 30 4d @p,3 3 @8,7 4 @8,7 5 @8,7 6 @8,5 \
      b 1 1 4e 9 1 3 31 4e 4f h 1 7 1 7 18 19 31 4f @8,3 8 @8,7 9 @8,7 a @8,6 2 b 1a 1b 32 4h 2 7 2 c @8,5 b 3 0 4i 9 3 0 33 4i 4j j 3 7 3 d 1c 1d 33 \
      4j @8,3 e @8,7 f @8,6 4 g 1e 1f 34 4l 4 7 4 h @8,7 i @8,7 j @8,5 b 5 0 4m 9 5 1 35 4m 4n l 5 7 5 k 1g 1h 35 4n @8,3 l @8,7 m @8,7 n @8,7 o @8,7 \
      p @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(143544058227/20678125000)), (1,(143544058227/20678125000)), (2,(143544058227/20678125000)), (3,(143544058227/20678125000)), (26,-2), (108,(3141027/6250000)), (112,(3141027/6250000))], (2405941959942747/2067812500000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((143544058227/20678125000) : ℚ) : ℝ)*P.X 0+((((143544058227/20678125000) : ℚ) : ℝ)*P.Y 0+((((143544058227/20678125000) : ℚ) : ℝ)*P.X 1+((((143544058227/20678125000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((3141027/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((3141027/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((2405941959942747/2067812500000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(10219/50000),(25203/100000)⟩ (some ⟨(16761/100000),(11689/50000)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (34257/12500) (390553/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block500.entry 3) (Scalars.Block500.checked 3) angles (34257/12500) (390553/100000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 3).lower = ((16761/100000) : ℚ) by rfl, show (Scalars.Block500.entry 3).upper = ((11689/50000) : ℚ) by rfl, show (Scalars.Block500.entry 3).left = ((3141027/6250000) : ℚ) by rfl, show (Scalars.Block500.entry 3).right = ((16754319/25000000) : ℚ) by rfl, show min ((3141027/6250000) : ℚ) ((16754319/25000000) : ℚ) = ((3141027/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(1636499476683/165425000000)), (1,(1636499476683/165425000000)), (2,(1636499476683/165425000000)), (3,(1636499476683/165425000000)), (26,-2), (108,(16754319/25000000)), (112,(16754319/25000000))], (19129042382947587/8271250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1636499476683/165425000000) : ℚ) : ℝ)*P.X 0+((((1636499476683/165425000000) : ℚ) : ℝ)*P.Y 0+((((1636499476683/165425000000) : ℚ) : ℝ)*P.X 1+((((1636499476683/165425000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((16754319/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((16754319/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((19129042382947587/8271250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(10219/50000),(25203/100000)⟩ (some ⟨(16761/100000),(11689/50000)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (34257/12500) (390553/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false true (Scalars.Block500.entry 3) (Scalars.Block500.checked 3) angles (34257/12500) (390553/100000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 3).lower = ((16761/100000) : ℚ) by rfl, show (Scalars.Block500.entry 3).upper = ((11689/50000) : ℚ) by rfl, show (Scalars.Block500.entry 3).left = ((3141027/6250000) : ℚ) by rfl, show (Scalars.Block500.entry 3).right = ((16754319/25000000) : ℚ) by rfl, show max ((3141027/6250000) : ℚ) ((16754319/25000000) : ℚ) = ((16754319/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(84501310069/93512500000)), (1,(84501310069/93512500000)), (2,(84501310069/93512500000)), (3,(84501310069/93512500000)), (4,(84501310069/93512500000)), (5,(84501310069/93512500000)), (6,(84501310069/93512500000)), (7,(84501310069/93512500000)), (108,(4884703/5000000)), (116,(4884703/5000000)), (124,-2), (130,-2)], (3646316030787419/9351250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((84501310069/93512500000) : ℚ) : ℝ)*P.X 0+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 0+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 1+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 1+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 2+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 2+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 3+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 3+((((4884703/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((4884703/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((3646316030787419/9351250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(43151/100000),(6329/12500)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (36961/12500) (206593/50000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true false (Scalars.Block500.entry 4) (Scalars.Block500.checked 4) angles (36961/12500) (206593/50000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 4).lower = ((43151/100000) : ℚ) by rfl, show (Scalars.Block500.entry 4).upper = ((6329/12500) : ℚ) by rfl, show (Scalars.Block500.entry 4).left = ((4884703/5000000) : ℚ) by rfl, show (Scalars.Block500.entry 4).right = ((99980289/100000000) : ℚ) by rfl, show min ((4884703/5000000) : ℚ) ((99980289/100000000) : ℚ) = ((4884703/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(472318907797/374050000000)), (1,(472318907797/374050000000)), (2,(472318907797/374050000000)), (3,(472318907797/374050000000)), (4,(472318907797/374050000000)), (5,(472318907797/374050000000)), (6,(472318907797/374050000000)), (7,(472318907797/374050000000)), (108,(99980289/100000000)), (116,(99980289/100000000)), (124,-2), (130,-2)], (2989306367447213/4675625000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((472318907797/374050000000) : ℚ) : ℝ)*P.X 0+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 0+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 1+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 1+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 2+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 2+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 3+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 3+((((99980289/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((99980289/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((2989306367447213/4675625000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(43151/100000),(6329/12500)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (36961/12500) (206593/50000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true true (Scalars.Block500.entry 4) (Scalars.Block500.checked 4) angles (36961/12500) (206593/50000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 4).lower = ((43151/100000) : ℚ) by rfl, show (Scalars.Block500.entry 4).upper = ((6329/12500) : ℚ) by rfl, show (Scalars.Block500.entry 4).left = ((4884703/5000000) : ℚ) by rfl, show (Scalars.Block500.entry 4).right = ((99980289/100000000) : ℚ) by rfl, show max ((4884703/5000000) : ℚ) ((99980289/100000000) : ℚ) = ((99980289/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(4,(-84501310069/93512500000)), (5,(-84501310069/93512500000)), (6,(-84501310069/93512500000)), (7,(-84501310069/93512500000)), (8,(-84501310069/93512500000)), (9,(-84501310069/93512500000)), (10,(-84501310069/93512500000)), (11,(-84501310069/93512500000)), (112,(4884703/5000000)), (120,(4884703/5000000)), (126,-2), (134,-2)], (-4803814976112581/9351250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 2+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 2+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 3+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 3+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 4+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 4+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 5+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 5+((((4884703/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((4884703/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-4803814976112581/9351250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(10219/50000),(25203/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(6171/12500),(56849/100000)⟩)
    (Frame.Block003.phase4 H prior) (Frame.Block003.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad4 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (36961/12500) (82637/20000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true false (Scalars.Block500.entry 5) (Scalars.Block500.checked 5) angles (36961/12500) (82637/20000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 5).lower = ((6171/12500) : ℚ) by rfl, show (Scalars.Block500.entry 5).upper = ((56849/100000) : ℚ) by rfl, show (Scalars.Block500.entry 5).left = ((99980289/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 5).right = ((4884703/5000000) : ℚ) by rfl, show min ((99980289/100000000) : ℚ) ((4884703/5000000) : ℚ) = ((4884703/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(4,(-188927105873/149620000000)), (5,(-188927105873/149620000000)), (6,(-188927105873/149620000000)), (7,(-188927105873/149620000000)), (8,(-188927105873/149620000000)), (9,(-188927105873/149620000000)), (10,(-188927105873/149620000000)), (11,(-188927105873/149620000000)), (112,(99980289/100000000)), (120,(99980289/100000000)), (126,-2), (134,-2)], (-1165869170342283/1870250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 2+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 2+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 3+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 3+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 4+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 4+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 5+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 5+((((99980289/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((99980289/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-1165869170342283/1870250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(10219/50000),(25203/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(6171/12500),(56849/100000)⟩)
    (Frame.Block003.phase4 H prior) (Frame.Block003.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad4 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (36961/12500) (82637/20000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true true (Scalars.Block500.entry 5) (Scalars.Block500.checked 5) angles (36961/12500) (82637/20000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 5).lower = ((6171/12500) : ℚ) by rfl, show (Scalars.Block500.entry 5).upper = ((56849/100000) : ℚ) by rfl, show (Scalars.Block500.entry 5).left = ((99980289/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 5).right = ((4884703/5000000) : ℚ) by rfl, show max ((99980289/100000000) : ℚ) ((4884703/5000000) : ℚ) = ((99980289/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(2113674459463/229350000000)), (7,(2113674459463/229350000000)), (34,-2), (114,(16017423/50000000)), (116,(16017423/50000000))], (365665681487099/382250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((2113674459463/229350000000) : ℚ) : ℝ)*P.X 3+((((2113674459463/229350000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((16017423/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((16017423/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((365665681487099/382250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (318521/100000) (438771/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false false (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show min ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((16017423/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(970547265071/76450000000)), (7,(970547265071/76450000000)), (34,-2), (114,(11326663/25000000)), (116,(11326663/25000000))], (14526180916317657/7645000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((970547265071/76450000000) : ℚ) : ℝ)*P.X 3+((((970547265071/76450000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((11326663/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((11326663/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((14526180916317657/7645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (318521/100000) (438771/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show max ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((11326663/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(-168178727691/159775000000)), (7,(-168178727691/159775000000)), (8,(-168178727691/159775000000)), (9,(-168178727691/159775000000)), (10,(-168178727691/159775000000)), (11,(-168178727691/159775000000)), (12,(-168178727691/159775000000)), (13,(-168178727691/159775000000)), (114,(97894797/100000000)), (122,(97894797/100000000)), (128,-2), (136,-2)], (-9509329799832213/15977500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 3+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 3+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 4+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 4+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 5+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 5+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 6+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 6+((((97894797/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((97894797/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-9509329799832213/15977500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(6269/12500),(56543/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (159861/50000) (110431/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true false (Scalars.Block500.entry 7) (Scalars.Block500.checked 7) angles (159861/50000) (110431/25000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 7).lower = ((6269/12500) : ℚ) by rfl, show (Scalars.Block500.entry 7).upper = ((56543/100000) : ℚ) by rfl, show (Scalars.Block500.entry 7).left = ((99998859/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 7).right = ((97894797/100000000) : ℚ) by rfl, show min ((99998859/100000000) : ℚ) ((97894797/100000000) : ℚ) = ((97894797/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(-116176835361/79887500000)), (7,(-116176835361/79887500000)), (8,(-116176835361/79887500000)), (9,(-116176835361/79887500000)), (10,(-116176835361/79887500000)), (11,(-116176835361/79887500000)), (12,(-116176835361/79887500000)), (13,(-116176835361/79887500000)), (114,(99998859/100000000)), (122,(99998859/100000000)), (128,-2), (136,-2)], (-728312580878109/998593750000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 3+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 3+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 4+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 4+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 5+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 5+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 6+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 6+((((99998859/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((99998859/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-728312580878109/998593750000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(6269/12500),(56543/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (159861/50000) (110431/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true true (Scalars.Block500.entry 7) (Scalars.Block500.checked 7) angles (159861/50000) (110431/25000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 7).lower = ((6269/12500) : ℚ) by rfl, show (Scalars.Block500.entry 7).upper = ((56543/100000) : ℚ) by rfl, show (Scalars.Block500.entry 7).left = ((99998859/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 7).right = ((97894797/100000000) : ℚ) by rfl, show max ((99998859/100000000) : ℚ) ((97894797/100000000) : ℚ) = ((99998859/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(8,(4040417159149/434200000000)), (9,(4040417159149/434200000000)), (36,-2), (116,(32896553/100000000)), (118,(32896553/100000000))], (4311125108811983/4342000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((4040417159149/434200000000) : ℚ) : ℝ)*P.X 4+((((4040417159149/434200000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((32896553/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((32896553/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((4311125108811983/4342000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(9437/20000),(1277/2500)⟩ ⟨(60619/100000),(64381/100000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase8 H prior) (Frame.Block003.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad8 H prior
  have radRight := Frame.Block003.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (322303/100000) (109599/25000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false false (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show min ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((32896553/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(8,(1373942160717/108550000000)), (9,(1373942160717/108550000000)), (36,-2), (116,(11358159/25000000)), (118,(11358159/25000000))], (5156404929170901/2713750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1373942160717/108550000000) : ℚ) : ℝ)*P.X 4+((((1373942160717/108550000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((11358159/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((11358159/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((5156404929170901/2713750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(9437/20000),(1277/2500)⟩ ⟨(60619/100000),(64381/100000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase8 H prior) (Frame.Block003.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad8 H prior
  have radRight := Frame.Block003.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (322303/100000) (109599/25000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show max ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((11358159/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(10,(4040417159149/434200000000)), (11,(4040417159149/434200000000)), (38,-2), (118,(32896553/100000000)), (120,(32896553/100000000))], (4311125108811983/4342000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((4040417159149/434200000000) : ℚ) : ℝ)*P.X 5+((((4040417159149/434200000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((32896553/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((32896553/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((4311125108811983/4342000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60619/100000),(64381/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase10 H prior) (Frame.Block003.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad10 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (322303/100000) (109599/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false false (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show min ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((32896553/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(10,(1373942160717/108550000000)), (11,(1373942160717/108550000000)), (38,-2), (118,(11358159/25000000)), (120,(11358159/25000000))], (5156404929170901/2713750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1373942160717/108550000000) : ℚ) : ℝ)*P.X 5+((((1373942160717/108550000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((11358159/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((11358159/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((5156404929170901/2713750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60619/100000),(64381/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase10 H prior) (Frame.Block003.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad10 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (322303/100000) (109599/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show max ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((11358159/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(12,(2113674459463/229350000000)), (13,(2113674459463/229350000000)), (40,-2), (120,(16017423/50000000)), (122,(16017423/50000000))], (365665681487099/382250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((2113674459463/229350000000) : ℚ) : ℝ)*P.X 6+((((2113674459463/229350000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((16017423/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((16017423/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((365665681487099/382250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(73919/100000),(15563/20000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase12 H prior) (Frame.Block003.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad12 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (318521/100000) (438771/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false false (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show min ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((16017423/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(12,(970547265071/76450000000)), (13,(970547265071/76450000000)), (40,-2), (120,(11326663/25000000)), (122,(11326663/25000000))], (14526180916317657/7645000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((970547265071/76450000000) : ℚ) : ℝ)*P.X 6+((((970547265071/76450000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((11326663/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((11326663/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((14526180916317657/7645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(73919/100000),(15563/20000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase12 H prior) (Frame.Block003.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad12 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (318521/100000) (438771/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show max ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((11326663/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked ⟨row_2 H prior, row_3 H prior, row_4 H prior, row_5 H prior, row_6 H prior, row_7 H prior, row_8 H prior, row_9 H prior, row_10 H prior, row_11 H prior, row_12 H prior, row_13 H prior, row_14 H prior, row_15 H prior, row_16 H prior, row_17 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block048
