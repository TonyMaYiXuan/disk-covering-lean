module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block028
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block500
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block060

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block028.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block028.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(819912772377/112550000000)), (1,(819912772377/112550000000)), (2,(819912772377/112550000000)), (3,(819912772377/112550000000)), (26,-2), (108,(10708577/20000000)), (112,(10708577/20000000))], (2949226242240069/2251000000000000)⟩,
  ⟨#[(0,(1290592383/140687500)), (1,(1290592383/140687500)), (2,(1290592383/140687500)), (3,(1290592383/140687500)), (26,-2), (108,(64913743/100000000)), (112,(64913743/100000000))], (29021550916521/14068750000000)⟩,
  ⟨#[(0,(9481874143/9812000000)), (1,(9481874143/9812000000)), (2,(9481874143/9812000000)), (3,(9481874143/9812000000)), (4,(9481874143/9812000000)), (5,(9481874143/9812000000)), (6,(9481874143/9812000000)), (7,(9481874143/9812000000)), (108,(98437129/100000000)), (116,(98437129/100000000)), (124,-2), (130,-2)], (84132669270839/196240000000000)⟩,
  ⟨#[(0,(295510087291/245300000000)), (1,(295510087291/245300000000)), (2,(295510087291/245300000000)), (3,(295510087291/245300000000)), (4,(295510087291/245300000000)), (5,(295510087291/245300000000)), (6,(295510087291/245300000000)), (7,(295510087291/245300000000)), (108,(3998951/4000000)), (116,(3998951/4000000)), (124,-2), (130,-2)], (14560077510914861/24530000000000000)⟩,
  ⟨#[(4,(-9481874143/9812000000)), (5,(-9481874143/9812000000)), (6,(-9481874143/9812000000)), (7,(-9481874143/9812000000)), (8,(-9481874143/9812000000)), (9,(-9481874143/9812000000)), (10,(-9481874143/9812000000)), (11,(-9481874143/9812000000)), (112,(98437129/100000000)), (120,(98437129/100000000)), (126,-2), (134,-2)], (-105504813589161/196240000000000)⟩,
  ⟨#[(4,(-295510087291/245300000000)), (5,(-295510087291/245300000000)), (6,(-295510087291/245300000000)), (7,(-295510087291/245300000000)), (8,(-295510087291/245300000000)), (9,(-295510087291/245300000000)), (10,(-295510087291/245300000000)), (11,(-295510087291/245300000000)), (112,(3998951/4000000)), (120,(3998951/4000000)), (126,-2), (134,-2)], (-14990931218185139/24530000000000000)⟩,
  ⟨#[(6,(450228868169/47000000000)), (7,(450228868169/47000000000)), (34,-2), (114,(6960643/20000000)), (116,(6960643/20000000))], (1018867928666447/940000000000000)⟩,
  ⟨#[(6,(973230142999/82250000000)), (7,(973230142999/82250000000)), (34,-2), (114,(22144953/50000000)), (116,(22144953/50000000))], (2842805247700079/1645000000000000)⟩,
  ⟨#[(6,(-229562474349/222400000000)), (7,(-229562474349/222400000000)), (8,(-229562474349/222400000000)), (9,(-229562474349/222400000000)), (10,(-229562474349/222400000000)), (11,(-229562474349/222400000000)), (12,(-229562474349/222400000000)), (13,(-229562474349/222400000000)), (114,(98592959/100000000)), (122,(98592959/100000000)), (128,-2), (136,-2)], (-6352682352659877/11120000000000000)⟩,
  ⟨#[(6,(-283484040411/222400000000)), (7,(-283484040411/222400000000)), (8,(-283484040411/222400000000)), (9,(-283484040411/222400000000)), (10,(-283484040411/222400000000)), (11,(-283484040411/222400000000)), (12,(-283484040411/222400000000)), (13,(-283484040411/222400000000)), (114,(6247513/6250000)), (122,(6247513/6250000)), (128,-2), (136,-2)], (-7214385344419539/11120000000000000)⟩,
  ⟨#[(8,(110499201/11500000)), (9,(110499201/11500000)), (36,-2), (116,(35755637/100000000)), (118,(35755637/100000000))], (1286100200439/1150000000000)⟩,
  ⟨#[(8,(110731032657/9415625000)), (9,(110731032657/9415625000)), (36,-2), (116,(44422241/100000000)), (118,(44422241/100000000))], (405607772622591/235390625000000)⟩,
  ⟨#[(10,(110499201/11500000)), (11,(110499201/11500000)), (38,-2), (118,(35755637/100000000)), (120,(35755637/100000000))], (1286100200439/1150000000000)⟩,
  ⟨#[(10,(110731032657/9415625000)), (11,(110731032657/9415625000)), (38,-2), (118,(44422241/100000000)), (120,(44422241/100000000))], (405607772622591/235390625000000)⟩,
  ⟨#[(12,(450228868169/47000000000)), (13,(450228868169/47000000000)), (40,-2), (120,(6960643/20000000)), (122,(6960643/20000000))], (1018867928666447/940000000000000)⟩,
  ⟨#[(12,(973230142999/82250000000)), (13,(973230142999/82250000000)), (40,-2), (120,(22144953/50000000)), (122,(22144953/50000000))], (2842805247700079/1645000000000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨285,
    "1c 3 d 0 1 0 8 3g 3h 3 e @8,7 f @8,7 c 0 1 2 8 3i 3j @w,4 @8,5 @w,3 @8,5 @w,3 @8,5 h 0 3 3 8 3k 3l 3 i @8,7 j @8,7 f 0 4 4 8 3m 3n 3 g @8,7 h \
      @8,7 i @g,9 5 5 8 3o 3p @g,3 @8,6 j @8,7 f 0 6 6 8 3q 3r 3 g @8,7 h @8,7 i @g,9 2 7 8 3s 3t @g,3 @8,6 j @8,6 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 \
      0 9 0 a 0 b 0 c 0 d 0 e 0 f 7 0 3 16 17 30 4d @p,3 4 @8,7 5 @8,7 6 @8,5 b 1 1 4e 9 1 3 31 4e 4f h 1 9 1 2 @8,5 7 1 7 18 19 31 4f 1"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(819912772377/112550000000)), (1,(819912772377/112550000000)), (2,(819912772377/112550000000)), (3,(819912772377/112550000000)), (26,-2), (108,(10708577/20000000)), (112,(10708577/20000000))], (2949226242240069/2251000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((819912772377/112550000000) : ℚ) : ℝ)*P.X 0+((((819912772377/112550000000) : ℚ) : ℝ)*P.Y 0+((((819912772377/112550000000) : ℚ) : ℝ)*P.X 1+((((819912772377/112550000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((10708577/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((10708577/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((2949226242240069/2251000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(661/3125),(6079/25000)⟩ (some ⟨(3597/20000),(22487/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (144213/50000) (454/125) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block500.entry 9) (Scalars.Block500.checked 9) angles (144213/50000) (454/125) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 9).lower = ((3597/20000) : ℚ) by rfl, show (Scalars.Block500.entry 9).upper = ((22487/100000) : ℚ) by rfl, show (Scalars.Block500.entry 9).left = ((10708577/20000000) : ℚ) by rfl, show (Scalars.Block500.entry 9).right = ((64913743/100000000) : ℚ) by rfl, show min ((10708577/20000000) : ℚ) ((64913743/100000000) : ℚ) = ((10708577/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(1290592383/140687500)), (1,(1290592383/140687500)), (2,(1290592383/140687500)), (3,(1290592383/140687500)), (26,-2), (108,(64913743/100000000)), (112,(64913743/100000000))], (29021550916521/14068750000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1290592383/140687500) : ℚ) : ℝ)*P.X 0+((((1290592383/140687500) : ℚ) : ℝ)*P.Y 0+((((1290592383/140687500) : ℚ) : ℝ)*P.X 1+((((1290592383/140687500) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((64913743/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((64913743/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((29021550916521/14068750000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(661/3125),(6079/25000)⟩ (some ⟨(3597/20000),(22487/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (144213/50000) (454/125) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false true (Scalars.Block500.entry 9) (Scalars.Block500.checked 9) angles (144213/50000) (454/125) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 9).lower = ((3597/20000) : ℚ) by rfl, show (Scalars.Block500.entry 9).upper = ((22487/100000) : ℚ) by rfl, show (Scalars.Block500.entry 9).left = ((10708577/20000000) : ℚ) by rfl, show (Scalars.Block500.entry 9).right = ((64913743/100000000) : ℚ) by rfl, show max ((10708577/20000000) : ℚ) ((64913743/100000000) : ℚ) = ((64913743/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(9481874143/9812000000)), (1,(9481874143/9812000000)), (2,(9481874143/9812000000)), (3,(9481874143/9812000000)), (4,(9481874143/9812000000)), (5,(9481874143/9812000000)), (6,(9481874143/9812000000)), (7,(9481874143/9812000000)), (108,(98437129/100000000)), (116,(98437129/100000000)), (124,-2), (130,-2)], (84132669270839/196240000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((9481874143/9812000000) : ℚ) : ℝ)*P.X 0+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 0+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 1+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 1+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 2+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 2+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 3+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 3+((((98437129/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((98437129/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((84132669270839/196240000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(8873/20000),(49271/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (12341/4000) (384617/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true false (Scalars.Block500.entry 10) (Scalars.Block500.checked 10) angles (12341/4000) (384617/100000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 10).lower = ((8873/20000) : ℚ) by rfl, show (Scalars.Block500.entry 10).upper = ((49271/100000) : ℚ) by rfl, show (Scalars.Block500.entry 10).left = ((98437129/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 10).right = ((3998951/4000000) : ℚ) by rfl, show min ((98437129/100000000) : ℚ) ((3998951/4000000) : ℚ) = ((98437129/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(295510087291/245300000000)), (1,(295510087291/245300000000)), (2,(295510087291/245300000000)), (3,(295510087291/245300000000)), (4,(295510087291/245300000000)), (5,(295510087291/245300000000)), (6,(295510087291/245300000000)), (7,(295510087291/245300000000)), (108,(3998951/4000000)), (116,(3998951/4000000)), (124,-2), (130,-2)], (14560077510914861/24530000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((295510087291/245300000000) : ℚ) : ℝ)*P.X 0+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 0+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 1+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 1+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 2+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 2+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 3+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 3+((((3998951/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((3998951/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((14560077510914861/24530000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(8873/20000),(49271/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (12341/4000) (384617/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true true (Scalars.Block500.entry 10) (Scalars.Block500.checked 10) angles (12341/4000) (384617/100000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 10).lower = ((8873/20000) : ℚ) by rfl, show (Scalars.Block500.entry 10).upper = ((49271/100000) : ℚ) by rfl, show (Scalars.Block500.entry 10).left = ((98437129/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 10).right = ((3998951/4000000) : ℚ) by rfl, show max ((98437129/100000000) : ℚ) ((3998951/4000000) : ℚ) = ((3998951/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(4,(-9481874143/9812000000)), (5,(-9481874143/9812000000)), (6,(-9481874143/9812000000)), (7,(-9481874143/9812000000)), (8,(-9481874143/9812000000)), (9,(-9481874143/9812000000)), (10,(-9481874143/9812000000)), (11,(-9481874143/9812000000)), (112,(98437129/100000000)), (120,(98437129/100000000)), (126,-2), (134,-2)], (-105504813589161/196240000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 2+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 2+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 3+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 3+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 4+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 4+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 5+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 5+((((98437129/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((98437129/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-105504813589161/196240000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(661/3125),(6079/25000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(50729/100000),(11127/20000)⟩)
    (Frame.Block004.phase4 H prior) (Frame.Block004.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad4 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (12341/4000) (384617/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true false (Scalars.Block500.entry 11) (Scalars.Block500.checked 11) angles (12341/4000) (384617/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 11).lower = ((50729/100000) : ℚ) by rfl, show (Scalars.Block500.entry 11).upper = ((11127/20000) : ℚ) by rfl, show (Scalars.Block500.entry 11).left = ((3998951/4000000) : ℚ) by rfl, show (Scalars.Block500.entry 11).right = ((98437129/100000000) : ℚ) by rfl, show min ((3998951/4000000) : ℚ) ((98437129/100000000) : ℚ) = ((98437129/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(4,(-295510087291/245300000000)), (5,(-295510087291/245300000000)), (6,(-295510087291/245300000000)), (7,(-295510087291/245300000000)), (8,(-295510087291/245300000000)), (9,(-295510087291/245300000000)), (10,(-295510087291/245300000000)), (11,(-295510087291/245300000000)), (112,(3998951/4000000)), (120,(3998951/4000000)), (126,-2), (134,-2)], (-14990931218185139/24530000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 2+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 2+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 3+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 3+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 4+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 4+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 5+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 5+((((3998951/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((3998951/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-14990931218185139/24530000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(661/3125),(6079/25000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(50729/100000),(11127/20000)⟩)
    (Frame.Block004.phase4 H prior) (Frame.Block004.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block500.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad4 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (12341/4000) (384617/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true true (Scalars.Block500.entry 11) (Scalars.Block500.checked 11) angles (12341/4000) (384617/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 11).lower = ((50729/100000) : ℚ) by rfl, show (Scalars.Block500.entry 11).upper = ((11127/20000) : ℚ) by rfl, show (Scalars.Block500.entry 11).left = ((3998951/4000000) : ℚ) by rfl, show (Scalars.Block500.entry 11).right = ((98437129/100000000) : ℚ) by rfl, show max ((3998951/4000000) : ℚ) ((98437129/100000000) : ℚ) = ((3998951/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(450228868169/47000000000)), (7,(450228868169/47000000000)), (34,-2), (114,(6960643/20000000)), (116,(6960643/20000000))], (1018867928666447/940000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((450228868169/47000000000) : ℚ) : ℝ)*P.X 3+((((450228868169/47000000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((6960643/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((6960643/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((1018867928666447/940000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (332213/100000) (102589/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false false (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show min ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((6960643/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(973230142999/82250000000)), (7,(973230142999/82250000000)), (34,-2), (114,(22144953/50000000)), (116,(22144953/50000000))], (2842805247700079/1645000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((973230142999/82250000000) : ℚ) : ℝ)*P.X 3+((((973230142999/82250000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((22144953/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((22144953/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((2842805247700079/1645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (332213/100000) (102589/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show max ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((22144953/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(-229562474349/222400000000)), (7,(-229562474349/222400000000)), (8,(-229562474349/222400000000)), (9,(-229562474349/222400000000)), (10,(-229562474349/222400000000)), (11,(-229562474349/222400000000)), (12,(-229562474349/222400000000)), (13,(-229562474349/222400000000)), (114,(98592959/100000000)), (122,(98592959/100000000)), (128,-2), (136,-2)], (-6352682352659877/11120000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 3+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 3+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 4+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 4+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 5+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 5+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 6+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 6+((((98592959/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((98592959/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-6352682352659877/11120000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(25449/50000),(27673/50000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (167901/50000) (207339/50000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true false (Scalars.Block501.entry 1) (Scalars.Block501.checked 1) angles (167901/50000) (207339/50000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 1).lower = ((25449/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).upper = ((27673/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).left = ((6247513/6250000) : ℚ) by rfl, show (Scalars.Block501.entry 1).right = ((98592959/100000000) : ℚ) by rfl, show min ((6247513/6250000) : ℚ) ((98592959/100000000) : ℚ) = ((98592959/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(-283484040411/222400000000)), (7,(-283484040411/222400000000)), (8,(-283484040411/222400000000)), (9,(-283484040411/222400000000)), (10,(-283484040411/222400000000)), (11,(-283484040411/222400000000)), (12,(-283484040411/222400000000)), (13,(-283484040411/222400000000)), (114,(6247513/6250000)), (122,(6247513/6250000)), (128,-2), (136,-2)], (-7214385344419539/11120000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 3+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 3+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 4+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 4+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 5+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 5+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 6+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 6+((((6247513/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((6247513/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-7214385344419539/11120000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(25449/50000),(27673/50000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (167901/50000) (207339/50000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true true (Scalars.Block501.entry 1) (Scalars.Block501.checked 1) angles (167901/50000) (207339/50000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 1).lower = ((25449/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).upper = ((27673/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).left = ((6247513/6250000) : ℚ) by rfl, show (Scalars.Block501.entry 1).right = ((98592959/100000000) : ℚ) by rfl, show max ((6247513/6250000) : ℚ) ((98592959/100000000) : ℚ) = ((6247513/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(8,(110499201/11500000)), (9,(110499201/11500000)), (36,-2), (116,(35755637/100000000)), (118,(35755637/100000000))], (1286100200439/1150000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((110499201/11500000) : ℚ) : ℝ)*P.X 4+((((110499201/11500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((35755637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((35755637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((1286100200439/1150000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(47823/100000),(5047/10000)⟩ ⟨(61231/100000),(63769/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase8 H prior) (Frame.Block004.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad8 H prior
  have radRight := Frame.Block004.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (6681/2000) (51107/12500) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false false (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show min ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((35755637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(8,(110731032657/9415625000)), (9,(110731032657/9415625000)), (36,-2), (116,(44422241/100000000)), (118,(44422241/100000000))], (405607772622591/235390625000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((110731032657/9415625000) : ℚ) : ℝ)*P.X 4+((((110731032657/9415625000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((44422241/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((44422241/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((405607772622591/235390625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(47823/100000),(5047/10000)⟩ ⟨(61231/100000),(63769/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase8 H prior) (Frame.Block004.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad8 H prior
  have radRight := Frame.Block004.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (6681/2000) (51107/12500) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show max ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((44422241/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(10,(110499201/11500000)), (11,(110499201/11500000)), (38,-2), (118,(35755637/100000000)), (120,(35755637/100000000))], (1286100200439/1150000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((110499201/11500000) : ℚ) : ℝ)*P.X 5+((((110499201/11500000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((35755637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((35755637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((1286100200439/1150000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(61231/100000),(63769/100000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase10 H prior) (Frame.Block004.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad10 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (6681/2000) (51107/12500) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false false (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show min ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((35755637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(10,(110731032657/9415625000)), (11,(110731032657/9415625000)), (38,-2), (118,(44422241/100000000)), (120,(44422241/100000000))], (405607772622591/235390625000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((110731032657/9415625000) : ℚ) : ℝ)*P.X 5+((((110731032657/9415625000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((44422241/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((44422241/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((405607772622591/235390625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(61231/100000),(63769/100000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase10 H prior) (Frame.Block004.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad10 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (6681/2000) (51107/12500) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show max ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((44422241/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(12,(450228868169/47000000000)), (13,(450228868169/47000000000)), (40,-2), (120,(6960643/20000000)), (122,(6960643/20000000))], (1018867928666447/940000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((450228868169/47000000000) : ℚ) : ℝ)*P.X 6+((((450228868169/47000000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((6960643/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((6960643/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((1018867928666447/940000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(7453/10000),(77177/100000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase12 H prior) (Frame.Block004.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad12 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (332213/100000) (102589/25000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false false (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show min ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((6960643/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(12,(973230142999/82250000000)), (13,(973230142999/82250000000)), (40,-2), (120,(22144953/50000000)), (122,(22144953/50000000))], (2842805247700079/1645000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((973230142999/82250000000) : ℚ) : ℝ)*P.X 6+((((973230142999/82250000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((22144953/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((22144953/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((2842805247700079/1645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(7453/10000),(77177/100000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase12 H prior) (Frame.Block004.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad12 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (332213/100000) (102589/25000) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show max ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((22144953/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked ⟨row_24 H prior, row_25 H prior, row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_31 H prior, row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_37 H prior, row_38 H prior, row_39 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block060
