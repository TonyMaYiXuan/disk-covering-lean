module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block037
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block033
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block036
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block037
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block069

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block036.entry ++
  (List.finRange 12).map Scalars.Block037.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block036.checked j
  · rw [← hj]; exact Scalars.Block037.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(138191206559/18381250000)), (1,(138191206559/18381250000)), (2,(138191206559/18381250000)), (3,(138191206559/18381250000)), (26,-2), (108,(55512609/100000000)), (112,(55512609/100000000))], (2588735872469747/1838125000000000)⟩,
  ⟨#[(0,(325303323681/36762500000)), (1,(325303323681/36762500000)), (2,(325303323681/36762500000)), (3,(325303323681/36762500000)), (26,-2), (108,(62949941/100000000)), (112,(62949941/100000000))], (3525312118730997/1838125000000000)⟩,
  ⟨#[(6,(52046569957/5247500000)), (7,(52046569957/5247500000)), (34,-2), (114,(37054771/100000000)), (116,(37054771/100000000))], (628878704790431/524750000000000)⟩,
  ⟨#[(6,(59699011761/5247500000)), (7,(59699011761/5247500000)), (34,-2), (114,(43094583/100000000)), (116,(43094583/100000000))], (423325692397251/262375000000000)⟩,
  ⟨#[(6,(-39070558337/35750000000)), (7,(-39070558337/35750000000)), (8,(-39070558337/35750000000)), (9,(-39070558337/35750000000)), (10,(-39070558337/35750000000)), (11,(-39070558337/35750000000)), (12,(-39070558337/35750000000)), (13,(-39070558337/35750000000)), (114,(49475861/50000000)), (122,(49475861/50000000)), (128,-2), (136,-2)], (-164135415573737/275000000000000)⟩,
  ⟨#[(8,(966771156011/97600000000)), (9,(966771156011/97600000000)), (36,-2), (116,(18904643/50000000)), (118,(18904643/50000000))], (5965944803743881/4880000000000000)⟩,
  ⟨#[(8,(1105075409079/97600000000)), (9,(1105075409079/97600000000)), (36,-2), (116,(2713239/6250000)), (118,(2713239/6250000))], (7897973948687613/4880000000000000)⟩,
  ⟨#[(10,(966771156011/97600000000)), (11,(966771156011/97600000000)), (38,-2), (118,(18904643/50000000)), (120,(18904643/50000000))], (5965944803743881/4880000000000000)⟩,
  ⟨#[(10,(1105075409079/97600000000)), (11,(1105075409079/97600000000)), (38,-2), (118,(2713239/6250000)), (120,(2713239/6250000))], (7897973948687613/4880000000000000)⟩,
  ⟨#[(12,(52046569957/5247500000)), (13,(52046569957/5247500000)), (40,-2), (120,(37054771/100000000)), (122,(37054771/100000000))], (628878704790431/524750000000000)⟩,
  ⟨#[(12,(596988607657/52475000000)), (13,(596988607657/52475000000)), (40,-2), (120,(43094583/100000000)), (122,(43094583/100000000))], (4233246216895787/2623750000000000)⟩,
  ⟨#[(42,(49451541/50000000)), (43,(14770929/100000000)), (108,(-10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (157,(1/100000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨309,
    "1c 3 i 0 0 0 2 q r 3 j @8,7 b 0 4 3 4 y z @8,3 5 4 5 10 11 3 c @8,7 b 0 6 5 6 12 13 @g,3 @8,6 b 0 7 6 7 14 15 @g,3 1 0 8 3g 3h 3 d @8,7 e @8,7 f \
      @8,7 @w,3 2 8 3i 3j @w,4 @8,5 @w,3 @8,5 @w,3 @8,5 i 0 3 3 8 3k 3l 3 g 0 4 4 8 3m 3n 3 h @8,7 i @g,9 5 5 8 3o 3p @g,3 @8,6 g 0 6 6 8 3q 3r @o,3 \
      @8,6 i @8,9 2 7 8 3s 3t 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9 0 a b 0 1 4c 9 0 2 30 4c 4d g @j,3 3 16 17 30 4d @8,3 l @8,7 m @8,7 n @8,7 5 \
      @8,7 o @8,7 6 @8,7 p @8,5 0 b"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(0,(138191206559/18381250000)), (1,(138191206559/18381250000)), (2,(138191206559/18381250000)), (3,(138191206559/18381250000)), (26,-2), (108,(55512609/100000000)), (112,(55512609/100000000))], (2588735872469747/1838125000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((138191206559/18381250000) : ℚ) : ℝ)*P.X 0+((((138191206559/18381250000) : ℚ) : ℝ)*P.Y 0+((((138191206559/18381250000) : ℚ) : ℝ)*P.X 1+((((138191206559/18381250000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((55512609/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((55512609/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((2588735872469747/1838125000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(1419/100000),(33/1000)⟩ ⟨(217/1000),(23581/100000)⟩ (some ⟨(18733/100000),(10837/50000)⟩)
    (Frame.Block005.phase0 H prior) (Frame.Block005.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad0 H prior
  have radRight := Frame.Block005.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (74323/25000) (174957/50000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block501.entry 3) (Scalars.Block501.checked 3) angles (74323/25000) (174957/50000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 3).lower = ((18733/100000) : ℚ) by rfl, show (Scalars.Block501.entry 3).upper = ((10837/50000) : ℚ) by rfl, show (Scalars.Block501.entry 3).left = ((55512609/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 3).right = ((62949941/100000000) : ℚ) by rfl, show min ((55512609/100000000) : ℚ) ((62949941/100000000) : ℚ) = ((55512609/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(0,(325303323681/36762500000)), (1,(325303323681/36762500000)), (2,(325303323681/36762500000)), (3,(325303323681/36762500000)), (26,-2), (108,(62949941/100000000)), (112,(62949941/100000000))], (3525312118730997/1838125000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((325303323681/36762500000) : ℚ) : ℝ)*P.X 0+((((325303323681/36762500000) : ℚ) : ℝ)*P.Y 0+((((325303323681/36762500000) : ℚ) : ℝ)*P.X 1+((((325303323681/36762500000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((62949941/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((62949941/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((3525312118730997/1838125000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(1419/100000),(33/1000)⟩ ⟨(217/1000),(23581/100000)⟩ (some ⟨(18733/100000),(10837/50000)⟩)
    (Frame.Block005.phase0 H prior) (Frame.Block005.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad0 H prior
  have radRight := Frame.Block005.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (74323/25000) (174957/50000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false true (Scalars.Block501.entry 3) (Scalars.Block501.checked 3) angles (74323/25000) (174957/50000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 3).lower = ((18733/100000) : ℚ) by rfl, show (Scalars.Block501.entry 3).upper = ((10837/50000) : ℚ) by rfl, show (Scalars.Block501.entry 3).left = ((55512609/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 3).right = ((62949941/100000000) : ℚ) by rfl, show max ((55512609/100000000) : ℚ) ((62949941/100000000) : ℚ) = ((62949941/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(52046569957/5247500000)), (7,(52046569957/5247500000)), (34,-2), (114,(37054771/100000000)), (116,(37054771/100000000))], (628878704790431/524750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((52046569957/5247500000) : ℚ) : ℝ)*P.X 3+((((52046569957/5247500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((37054771/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((37054771/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((628878704790431/524750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(48203/100000),(1561/3125)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (34469/10000) (39537/10000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false false (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (39537/10000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show min ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((37054771/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(59699011761/5247500000)), (7,(59699011761/5247500000)), (34,-2), (114,(43094583/100000000)), (116,(43094583/100000000))], (423325692397251/262375000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((59699011761/5247500000) : ℚ) : ℝ)*P.X 3+((((59699011761/5247500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((43094583/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((43094583/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((423325692397251/262375000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(48203/100000),(1561/3125)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (34469/10000) (39537/10000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (39537/10000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show max ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((43094583/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(-39070558337/35750000000)), (7,(-39070558337/35750000000)), (8,(-39070558337/35750000000)), (9,(-39070558337/35750000000)), (10,(-39070558337/35750000000)), (11,(-39070558337/35750000000)), (12,(-39070558337/35750000000)), (13,(-39070558337/35750000000)), (114,(49475861/50000000)), (122,(49475861/50000000)), (128,-2), (136,-2)], (-164135415573737/275000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 3+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 3+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 4+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 4+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 5+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 5+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 6+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 6+((((49475861/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((49475861/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-164135415573737/275000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(51753/100000),(54613/100000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (43573/12500) (399709/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true false (Scalars.Block501.entry 5) (Scalars.Block501.checked 5) angles (43573/12500) (399709/100000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 5).lower = ((51753/100000) : ℚ) by rfl, show (Scalars.Block501.entry 5).upper = ((54613/100000) : ℚ) by rfl, show (Scalars.Block501.entry 5).left = ((99848391/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 5).right = ((49475861/50000000) : ℚ) by rfl, show min ((99848391/100000000) : ℚ) ((49475861/50000000) : ℚ) = ((49475861/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(8,(966771156011/97600000000)), (9,(966771156011/97600000000)), (36,-2), (116,(18904643/50000000)), (118,(18904643/50000000))], (5965944803743881/4880000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((966771156011/97600000000) : ℚ) : ℝ)*P.X 4+((((966771156011/97600000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((18904643/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((18904643/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((5965944803743881/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(48203/100000),(1561/3125)⟩ ⟨(12331/20000),(3959/6250)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase8 H prior) (Frame.Block005.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad8 H prior
  have radRight := Frame.Block005.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (345119/100000) (394491/100000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false false (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show min ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((18904643/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(8,(1105075409079/97600000000)), (9,(1105075409079/97600000000)), (36,-2), (116,(2713239/6250000)), (118,(2713239/6250000))], (7897973948687613/4880000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1105075409079/97600000000) : ℚ) : ℝ)*P.X 4+((((1105075409079/97600000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((2713239/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((2713239/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((7897973948687613/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(48203/100000),(1561/3125)⟩ ⟨(12331/20000),(3959/6250)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase8 H prior) (Frame.Block005.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad8 H prior
  have radRight := Frame.Block005.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (345119/100000) (394491/100000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show max ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((2713239/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(10,(966771156011/97600000000)), (11,(966771156011/97600000000)), (38,-2), (118,(18904643/50000000)), (120,(18904643/50000000))], (5965944803743881/4880000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((966771156011/97600000000) : ℚ) : ℝ)*P.X 5+((((966771156011/97600000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((18904643/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((18904643/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((5965944803743881/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(12331/20000),(3959/6250)⟩ ⟨(75049/100000),(76797/100000)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase10 H prior) (Frame.Block005.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad10 H prior
  have radRight := Frame.Block005.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (345119/100000) (394491/100000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false false (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show min ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((18904643/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(10,(1105075409079/97600000000)), (11,(1105075409079/97600000000)), (38,-2), (118,(2713239/6250000)), (120,(2713239/6250000))], (7897973948687613/4880000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1105075409079/97600000000) : ℚ) : ℝ)*P.X 5+((((1105075409079/97600000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((2713239/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((2713239/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((7897973948687613/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(12331/20000),(3959/6250)⟩ ⟨(75049/100000),(76797/100000)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase10 H prior) (Frame.Block005.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad10 H prior
  have radRight := Frame.Block005.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (345119/100000) (394491/100000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show max ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((2713239/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(12,(52046569957/5247500000)), (13,(52046569957/5247500000)), (40,-2), (120,(37054771/100000000)), (122,(37054771/100000000))], (628878704790431/524750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((52046569957/5247500000) : ℚ) : ℝ)*P.X 6+((((52046569957/5247500000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((37054771/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((37054771/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((628878704790431/524750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(75049/100000),(76797/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase12 H prior) (Frame.Block005.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad12 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (34469/10000) (395369/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false false (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (395369/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show min ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((37054771/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(12,(596988607657/52475000000)), (13,(596988607657/52475000000)), (40,-2), (120,(43094583/100000000)), (122,(43094583/100000000))], (4233246216895787/2623750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((596988607657/52475000000) : ℚ) : ℝ)*P.X 6+((((596988607657/52475000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((43094583/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((43094583/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((4233246216895787/2623750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(75049/100000),(76797/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase12 H prior) (Frame.Block005.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad12 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (34469/10000) (395369/100000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (395369/100000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show max ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((43094583/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(49451541/50000000)), (43,(14770929/100000000)), (108,(-10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (157,(1/100000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((49451541/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((14770929/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((1/100000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 0))*(Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (1419/100000) (33/1000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 0) (H:=H) (.inner 0) (Scalars.Block700.checked 0) (by rw [show (Scalars.Block700.entry 0).cert.lower = ((1419/100000) : ℚ) by rfl, show (Scalars.Block700.entry 0).cert.upper = ((33/1000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 0).x = ((49451541/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).y = ((14770929/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).intercept = ((10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked ⟨row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_31 H prior, row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_47 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block069
