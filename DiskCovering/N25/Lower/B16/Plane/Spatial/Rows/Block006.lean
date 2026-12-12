module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block060
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block028.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block028.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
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

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨285, r"00C1&0RRG:1q1?EG*bu%0su5an+E@-JQaG/IOp~L4tY/q$9lq[&+qx*Fb4.+0B_Hj2LuPh&ovt[a5e(L)B(v_=_Le*1z?oG.S#fo2P0^#fO#uW31HoG1Ov!hIXgfHw#&+ZA;!7S02~lEY5;SIqi@!-6JjhM0N]XmKnEviQLDoGvbjvNq?K+9tSZW)[?w@9t94JB3/@9wC.BuSn.xX9[^Owl&iOOeKWDDjcgemtf5rgh:s=300et/1"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(819912772377/112550000000)), (1,(819912772377/112550000000)), (2,(819912772377/112550000000)), (3,(819912772377/112550000000)), (26,-2), (108,(10708577/20000000)), (112,(10708577/20000000))], (2949226242240069/2251000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((819912772377/112550000000) : ℚ) : ℝ)*P.X 0+((((819912772377/112550000000) : ℚ) : ℝ)*P.Y 0+((((819912772377/112550000000) : ℚ) : ℝ)*P.X 1+((((819912772377/112550000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((10708577/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((10708577/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((2949226242240069/2251000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(661/3125),(6079/25000)⟩ (some ⟨(3597/20000),(22487/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (144213/50000) (454/125) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block500.entry 9) (Scalars.Block500.checked 9) angles (144213/50000) (454/125) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 9).lower = ((3597/20000) : ℚ) by rfl, show (Scalars.Block500.entry 9).upper = ((22487/100000) : ℚ) by rfl, show (Scalars.Block500.entry 9).left = ((10708577/20000000) : ℚ) by rfl, show (Scalars.Block500.entry 9).right = ((64913743/100000000) : ℚ) by rfl, show min ((10708577/20000000) : ℚ) ((64913743/100000000) : ℚ) = ((10708577/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(1290592383/140687500)), (1,(1290592383/140687500)), (2,(1290592383/140687500)), (3,(1290592383/140687500)), (26,-2), (108,(64913743/100000000)), (112,(64913743/100000000))], (29021550916521/14068750000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1290592383/140687500) : ℚ) : ℝ)*P.X 0+((((1290592383/140687500) : ℚ) : ℝ)*P.Y 0+((((1290592383/140687500) : ℚ) : ℝ)*P.X 1+((((1290592383/140687500) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((64913743/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((64913743/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((29021550916521/14068750000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(661/3125),(6079/25000)⟩ (some ⟨(3597/20000),(22487/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (144213/50000) (454/125) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false true (Scalars.Block500.entry 9) (Scalars.Block500.checked 9) angles (144213/50000) (454/125) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 9).lower = ((3597/20000) : ℚ) by rfl, show (Scalars.Block500.entry 9).upper = ((22487/100000) : ℚ) by rfl, show (Scalars.Block500.entry 9).left = ((10708577/20000000) : ℚ) by rfl, show (Scalars.Block500.entry 9).right = ((64913743/100000000) : ℚ) by rfl, show max ((10708577/20000000) : ℚ) ((64913743/100000000) : ℚ) = ((64913743/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(9481874143/9812000000)), (1,(9481874143/9812000000)), (2,(9481874143/9812000000)), (3,(9481874143/9812000000)), (4,(9481874143/9812000000)), (5,(9481874143/9812000000)), (6,(9481874143/9812000000)), (7,(9481874143/9812000000)), (108,(98437129/100000000)), (116,(98437129/100000000)), (124,-2), (130,-2)], (84132669270839/196240000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((9481874143/9812000000) : ℚ) : ℝ)*P.X 0+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 0+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 1+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 1+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 2+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 2+((((9481874143/9812000000) : ℚ) : ℝ)*P.X 3+((((9481874143/9812000000) : ℚ) : ℝ)*P.Y 3+((((98437129/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((98437129/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((84132669270839/196240000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(8873/20000),(49271/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (12341/4000) (384617/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true false (Scalars.Block500.entry 10) (Scalars.Block500.checked 10) angles (12341/4000) (384617/100000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 10).lower = ((8873/20000) : ℚ) by rfl, show (Scalars.Block500.entry 10).upper = ((49271/100000) : ℚ) by rfl, show (Scalars.Block500.entry 10).left = ((98437129/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 10).right = ((3998951/4000000) : ℚ) by rfl, show min ((98437129/100000000) : ℚ) ((3998951/4000000) : ℚ) = ((98437129/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(0,(295510087291/245300000000)), (1,(295510087291/245300000000)), (2,(295510087291/245300000000)), (3,(295510087291/245300000000)), (4,(295510087291/245300000000)), (5,(295510087291/245300000000)), (6,(295510087291/245300000000)), (7,(295510087291/245300000000)), (108,(3998951/4000000)), (116,(3998951/4000000)), (124,-2), (130,-2)], (14560077510914861/24530000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((295510087291/245300000000) : ℚ) : ℝ)*P.X 0+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 0+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 1+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 1+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 2+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 2+((((295510087291/245300000000) : ℚ) : ℝ)*P.X 3+((((295510087291/245300000000) : ℚ) : ℝ)*P.Y 3+((((3998951/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((3998951/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((14560077510914861/24530000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(137/20000),(3849/100000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(8873/20000),(49271/100000)⟩)
    (Frame.Block004.phase0 H prior) (Frame.Block004.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad0 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (12341/4000) (384617/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true true (Scalars.Block500.entry 10) (Scalars.Block500.checked 10) angles (12341/4000) (384617/100000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 10).lower = ((8873/20000) : ℚ) by rfl, show (Scalars.Block500.entry 10).upper = ((49271/100000) : ℚ) by rfl, show (Scalars.Block500.entry 10).left = ((98437129/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 10).right = ((3998951/4000000) : ℚ) by rfl, show max ((98437129/100000000) : ℚ) ((3998951/4000000) : ℚ) = ((3998951/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(4,(-9481874143/9812000000)), (5,(-9481874143/9812000000)), (6,(-9481874143/9812000000)), (7,(-9481874143/9812000000)), (8,(-9481874143/9812000000)), (9,(-9481874143/9812000000)), (10,(-9481874143/9812000000)), (11,(-9481874143/9812000000)), (112,(98437129/100000000)), (120,(98437129/100000000)), (126,-2), (134,-2)], (-105504813589161/196240000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 2+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 2+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 3+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 3+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 4+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 4+((((-9481874143/9812000000) : ℚ) : ℝ)*P.X 5+((((-9481874143/9812000000) : ℚ) : ℝ)*P.Y 5+((((98437129/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((98437129/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-105504813589161/196240000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(661/3125),(6079/25000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(50729/100000),(11127/20000)⟩)
    (Frame.Block004.phase4 H prior) (Frame.Block004.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad4 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (12341/4000) (384617/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true false (Scalars.Block500.entry 11) (Scalars.Block500.checked 11) angles (12341/4000) (384617/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 11).lower = ((50729/100000) : ℚ) by rfl, show (Scalars.Block500.entry 11).upper = ((11127/20000) : ℚ) by rfl, show (Scalars.Block500.entry 11).left = ((3998951/4000000) : ℚ) by rfl, show (Scalars.Block500.entry 11).right = ((98437129/100000000) : ℚ) by rfl, show min ((3998951/4000000) : ℚ) ((98437129/100000000) : ℚ) = ((98437129/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(4,(-295510087291/245300000000)), (5,(-295510087291/245300000000)), (6,(-295510087291/245300000000)), (7,(-295510087291/245300000000)), (8,(-295510087291/245300000000)), (9,(-295510087291/245300000000)), (10,(-295510087291/245300000000)), (11,(-295510087291/245300000000)), (112,(3998951/4000000)), (120,(3998951/4000000)), (126,-2), (134,-2)], (-14990931218185139/24530000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 2+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 2+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 3+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 3+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 4+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 4+((((-295510087291/245300000000) : ℚ) : ℝ)*P.X 5+((((-295510087291/245300000000) : ℚ) : ℝ)*P.Y 5+((((3998951/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((3998951/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-14990931218185139/24530000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(661/3125),(6079/25000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(50729/100000),(11127/20000)⟩)
    (Frame.Block004.phase4 H prior) (Frame.Block004.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad4 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (12341/4000) (384617/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true true (Scalars.Block500.entry 11) (Scalars.Block500.checked 11) angles (12341/4000) (384617/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 11).lower = ((50729/100000) : ℚ) by rfl, show (Scalars.Block500.entry 11).upper = ((11127/20000) : ℚ) by rfl, show (Scalars.Block500.entry 11).left = ((3998951/4000000) : ℚ) by rfl, show (Scalars.Block500.entry 11).right = ((98437129/100000000) : ℚ) by rfl, show max ((3998951/4000000) : ℚ) ((98437129/100000000) : ℚ) = ((3998951/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(450228868169/47000000000)), (7,(450228868169/47000000000)), (34,-2), (114,(6960643/20000000)), (116,(6960643/20000000))], (1018867928666447/940000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((450228868169/47000000000) : ℚ) : ℝ)*P.X 3+((((450228868169/47000000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((6960643/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((6960643/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((1018867928666447/940000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (332213/100000) (102589/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false false (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show min ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((6960643/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(973230142999/82250000000)), (7,(973230142999/82250000000)), (34,-2), (114,(22144953/50000000)), (116,(22144953/50000000))], (2842805247700079/1645000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((973230142999/82250000000) : ℚ) : ℝ)*P.X 3+((((973230142999/82250000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((22144953/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((22144953/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((2842805247700079/1645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(47823/100000),(5047/10000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (332213/100000) (102589/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show max ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((22144953/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(-229562474349/222400000000)), (7,(-229562474349/222400000000)), (8,(-229562474349/222400000000)), (9,(-229562474349/222400000000)), (10,(-229562474349/222400000000)), (11,(-229562474349/222400000000)), (12,(-229562474349/222400000000)), (13,(-229562474349/222400000000)), (114,(98592959/100000000)), (122,(98592959/100000000)), (128,-2), (136,-2)], (-6352682352659877/11120000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 3+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 3+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 4+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 4+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 5+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 5+((((-229562474349/222400000000) : ℚ) : ℝ)*P.X 6+((((-229562474349/222400000000) : ℚ) : ℝ)*P.Y 6+((((98592959/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((98592959/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-6352682352659877/11120000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(25449/50000),(27673/50000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (167901/50000) (207339/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true false (Scalars.Block501.entry 1) (Scalars.Block501.checked 1) angles (167901/50000) (207339/50000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 1).lower = ((25449/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).upper = ((27673/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).left = ((6247513/6250000) : ℚ) by rfl, show (Scalars.Block501.entry 1).right = ((98592959/100000000) : ℚ) by rfl, show min ((6247513/6250000) : ℚ) ((98592959/100000000) : ℚ) = ((98592959/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(6,(-283484040411/222400000000)), (7,(-283484040411/222400000000)), (8,(-283484040411/222400000000)), (9,(-283484040411/222400000000)), (10,(-283484040411/222400000000)), (11,(-283484040411/222400000000)), (12,(-283484040411/222400000000)), (13,(-283484040411/222400000000)), (114,(6247513/6250000)), (122,(6247513/6250000)), (128,-2), (136,-2)], (-7214385344419539/11120000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 3+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 3+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 4+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 4+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 5+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 5+((((-283484040411/222400000000) : ℚ) : ℝ)*P.X 6+((((-283484040411/222400000000) : ℚ) : ℝ)*P.Y 6+((((6247513/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((6247513/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-7214385344419539/11120000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(6923/20000),(18637/50000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(25449/50000),(27673/50000)⟩)
    (Frame.Block004.phase6 H prior) (Frame.Block004.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad6 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (167901/50000) (207339/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true true (Scalars.Block501.entry 1) (Scalars.Block501.checked 1) angles (167901/50000) (207339/50000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 1).lower = ((25449/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).upper = ((27673/50000) : ℚ) by rfl, show (Scalars.Block501.entry 1).left = ((6247513/6250000) : ℚ) by rfl, show (Scalars.Block501.entry 1).right = ((98592959/100000000) : ℚ) by rfl, show max ((6247513/6250000) : ℚ) ((98592959/100000000) : ℚ) = ((6247513/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(8,(110499201/11500000)), (9,(110499201/11500000)), (36,-2), (116,(35755637/100000000)), (118,(35755637/100000000))], (1286100200439/1150000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((110499201/11500000) : ℚ) : ℝ)*P.X 4+((((110499201/11500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((35755637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((35755637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((1286100200439/1150000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(47823/100000),(5047/10000)⟩ ⟨(61231/100000),(63769/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase8 H prior) (Frame.Block004.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad8 H prior
  have radRight := Frame.Block004.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (6681/2000) (51107/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false false (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show min ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((35755637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(8,(110731032657/9415625000)), (9,(110731032657/9415625000)), (36,-2), (116,(44422241/100000000)), (118,(44422241/100000000))], (405607772622591/235390625000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((110731032657/9415625000) : ℚ) : ℝ)*P.X 4+((((110731032657/9415625000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((44422241/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((44422241/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((405607772622591/235390625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(47823/100000),(5047/10000)⟩ ⟨(61231/100000),(63769/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase8 H prior) (Frame.Block004.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad8 H prior
  have radRight := Frame.Block004.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (6681/2000) (51107/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show max ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((44422241/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(10,(110499201/11500000)), (11,(110499201/11500000)), (38,-2), (118,(35755637/100000000)), (120,(35755637/100000000))], (1286100200439/1150000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((110499201/11500000) : ℚ) : ℝ)*P.X 5+((((110499201/11500000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((35755637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((35755637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((1286100200439/1150000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(61231/100000),(63769/100000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase10 H prior) (Frame.Block004.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad10 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (6681/2000) (51107/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false false (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show min ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((35755637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(10,(110731032657/9415625000)), (11,(110731032657/9415625000)), (38,-2), (118,(44422241/100000000)), (120,(44422241/100000000))], (405607772622591/235390625000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((110731032657/9415625000) : ℚ) : ℝ)*P.X 5+((((110731032657/9415625000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((44422241/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((44422241/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((405607772622591/235390625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(61231/100000),(63769/100000)⟩ ⟨(7453/10000),(77177/100000)⟩ (some ⟨(11639/100000),(3663/25000)⟩)
    (Frame.Block004.phase10 H prior) (Frame.Block004.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad10 H prior
  have radRight := Frame.Block004.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (6681/2000) (51107/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 2) (Scalars.Block501.checked 2) angles (6681/2000) (51107/12500) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 2).lower = ((11639/100000) : ℚ) by rfl, show (Scalars.Block501.entry 2).upper = ((3663/25000) : ℚ) by rfl, show (Scalars.Block501.entry 2).left = ((35755637/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 2).right = ((44422241/100000000) : ℚ) by rfl, show max ((35755637/100000000) : ℚ) ((44422241/100000000) : ℚ) = ((44422241/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(12,(450228868169/47000000000)), (13,(450228868169/47000000000)), (40,-2), (120,(6960643/20000000)), (122,(6960643/20000000))], (1018867928666447/940000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((450228868169/47000000000) : ℚ) : ℝ)*P.X 6+((((450228868169/47000000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((6960643/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((6960643/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((1018867928666447/940000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(7453/10000),(77177/100000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase12 H prior) (Frame.Block004.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad12 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (332213/100000) (102589/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false false (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show min ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((6960643/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.paid (coordinates H Frame.Block004.cols) ⟨#[(12,(973230142999/82250000000)), (13,(973230142999/82250000000)), (40,-2), (120,(22144953/50000000)), (122,(22144953/50000000))], (2842805247700079/1645000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((973230142999/82250000000) : ℚ) : ℝ)*P.X 6+((((973230142999/82250000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((22144953/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((22144953/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((2842805247700079/1645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(7453/10000),(77177/100000)⟩ ⟨(43863/50000),(18077/20000)⟩ (some ⟨(2263/20000),(2921/20000)⟩)
    (Frame.Block004.phase12 H prior) (Frame.Block004.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block004.rad12 H prior
  have radRight := Frame.Block004.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (332213/100000) (102589/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block501.entry 0) (Scalars.Block501.checked 0) angles (332213/100000) (102589/25000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 0).lower = ((2263/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).upper = ((2921/20000) : ℚ) by rfl, show (Scalars.Block501.entry 0).left = ((6960643/20000000) : ℚ) by rfl, show (Scalars.Block501.entry 0).right = ((22144953/50000000) : ℚ) by rfl, show max ((6960643/20000000) : ℚ) ((22144953/50000000) : ℚ) = ((22144953/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked ⟨row_24 H prior, row_25 H prior, row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_31 H prior, row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_37 H prior, row_38 H prior, row_39 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block060
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block061
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block024.entry ++
  (List.finRange 12).map Scalars.Block025.entry ++
  (List.finRange 12).map Scalars.Block028.entry ++
  (List.finRange 12).map Scalars.Block029.entry ++
  (List.finRange 12).map Scalars.Block030.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block024.checked j
  · rw [← hj]; exact Scalars.Block025.checked j
  · rw [← hj]; exact Scalars.Block028.checked j
  · rw [← hj]; exact Scalars.Block029.checked j
  · rw [← hj]; exact Scalars.Block030.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨357, r"00C1&0s#W$1@cBIGeign0]_E7[oI8Cy[@W%KBqo*g#ddA#wY]WkgWh7PUpP1l&[Aj;81OO4[&nsi2J,;@aAep,$rPT;E9VEgT9ObJKqxmaDY9dw2A/sJ*ZFz0qtUd%!:$+ij;qt1KUWtz#iNvQxVm8:SH:uW5wrGRaeuR0QS14(A[%;Y0nqbdw3uZ0q?AifIWlMi~-TfbwM6iLFDtwva]+.&51uQ@N4NC2e?U&fIY_i6ansHykHM:Q:u*m)gEtOf2+Q%]G1wr0qt4lfIX^kPzSbp=qj(py-w&Yr&bxptUVlY/,7Q_KpxIC(SSXz;C9K$4]J^H0qx!(0C"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block061
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block062
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block026.entry ++
  (List.finRange 12).map Scalars.Block027.entry ++
  (List.finRange 12).map Scalars.Block030.entry ++
  (List.finRange 12).map Scalars.Block031.entry ++
  (List.finRange 12).map Scalars.Block032.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block026.checked j
  · rw [← hj]; exact Scalars.Block027.checked j
  · rw [← hj]; exact Scalars.Block030.checked j
  · rw [← hj]; exact Scalars.Block031.checked j
  · rw [← hj]; exact Scalars.Block032.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨353, r"00C1&0RRHw1@cBIBt,_Z0su5N@kjRl]ho]9@XTa_pbtP[2~Y:7$zgy!oR(KtcgZDn@4c~-OfTfi9#)@aUCHdg;?pEr5fBHfds/[!1JRWLKpv2&DggAQIZy^t:I#58zKaY2Jm[^b[x]^.CXaM!;EjyQ0s!=mswx2V[z)]zv$D%7;:i*2e$LrmmDwemmU_P.;*,sIAP,sIXrK:Zda^Go0DFZ1r~_p&#XugkuPOlb]46jBv%.;t4;HBae%9JwmEk5FID0S$cy9?t0D9K/r~_xMu)rS3NiD1Nw%5zg@orXCUL)po?_X[(9-4y@02M"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block062
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block063
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block027.entry ++
  (List.finRange 12).map Scalars.Block032.entry ++
  (List.finRange 12).map Scalars.Block033.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block027.checked j
  · rw [← hj]; exact Scalars.Block032.checked j
  · rw [← hj]; exact Scalars.Block033.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨671, r"0RdA(1ONq_2nPlQL;s*v0svJr-?A.1Vk]S.,G3@-uSdp;NYnx74#r:)k/!mvU(%t&?6po,OX2aurH,+dfIV[*r~_hjT7W%8WvBzy*IIx*.FS^nb~~ldj@Gnd];v~g*LJ.qJaRuD.P,tsem)EVvQ^Rj2d:xl0DCJCFbA_;?bSGr/xysNm)C:/%J/]QbiA(%9EP!^3F^p;p92sdKET~Lef8l0?pD$ZeO*/$3[5n;W6.t9omFZt5KzN@pmG9rU:9IJvX?n#fWS@c5A)9hIltdtEAho_$Dx8/st?RO59[DP03_~uC0AO=AahV44ZUTaKqmwJ.M6?RMhF6T5D^U]wiW.Rz(7v2I04NAhFpM35_~Xme~dUl!g3IX8p2uxrH,+da1*Vq0XTwk07K9=fRzAsyM/whM@9[cbC6&s7NAWKaMm:rS~d-ikO_!1hs#jHG01Nlj4:Ps1f~![0U&dP*mE3)wH*g:fy!VKVTS/I8:b84,1L9go5:%xcO$?SIGfG@5I]gDufPIzk3%4!gZTVCI0=d5fSf:2i_+DPCIs++FXQmcSPKndJm4om4gzrj3=[D9BEX44I0;~K0G#3@Tp^4VWCYNMG1fBiSqoUyEWjm63Ib69"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block004.before Frame.Block004.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block004.cols Frame.Block004.before Frame.Block004.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block004.before) :
    Contraction.Replay.pays (coordinates H Frame.Block004.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block004.cols Frame.Block004.before Frame.Block004.other
    sectors itemsPayload manualRows prior (Frame.Block004.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block063
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block064
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(36,(132629/250000)), (37,-1)], (64623/500000)⟩,
  ⟨#[(38,(132629/250000)), (39,-1)], (64623/500000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩,
  ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩,
  ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩,
  ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩,
  ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩,
  ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩,
  ⟨#[(66,(-1617619/6250000)), (67,(-48296291/50000000)), (90,(1617619/6250000)), (91,(48296291/50000000))], 1⟩,
  ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩,
  ⟨#[(42,(-4330127/5000000)), (43,(-49999999/100000000)), (44,(4330127/5000000)), (45,(49999999/100000000))], 1⟩,
  ⟨#[(44,(49999999/100000000)), (45,(-4330127/5000000)), (46,(-49999999/100000000)), (47,(4330127/5000000))], 1⟩,
  ⟨#[(44,(35355339/50000000)), (45,(-35355339/50000000)), (46,(-35355339/50000000)), (47,(35355339/50000000))], 1⟩,
  ⟨#[(44,(4330127/5000000)), (45,(-49999999/100000000)), (46,(-4330127/5000000)), (47,(49999999/100000000))], 1⟩,
  ⟨#[(46,(49999999/100000000)), (47,(-4330127/5000000)), (48,(-49999999/100000000)), (49,(4330127/5000000))], 1⟩,
  ⟨#[(46,(35355339/50000000)), (47,(-35355339/50000000)), (48,(-35355339/50000000)), (49,(35355339/50000000))], 1⟩,
  ⟨#[(46,(4330127/5000000)), (47,(-49999999/100000000)), (48,(-4330127/5000000)), (49,(49999999/100000000))], 1⟩,
  ⟨#[(48,(49999999/100000000)), (49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000))], 1⟩,
  ⟨#[(50,(35355339/50000000)), (51,(-35355339/50000000)), (52,(-35355339/50000000)), (53,(35355339/50000000))], 1⟩,
  ⟨#[(50,(4330127/5000000)), (51,(-49999999/100000000)), (52,(-4330127/5000000)), (53,(49999999/100000000))], 1⟩,
  ⟨#[(52,(35355339/50000000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (55,(-35355339/50000000))], 1⟩,
  ⟨#[(54,(48296291/50000000)), (55,(1617619/6250000)), (56,(-48296291/50000000)), (57,(-1617619/6250000))], 1⟩,
  ⟨#[(56,(-1617619/6250000)), (57,(48296291/50000000)), (58,(1617619/6250000)), (59,(-48296291/50000000))], 1⟩,
  ⟨#[(58,(49999999/100000000)), (59,(4330127/5000000)), (60,(-49999999/100000000)), (61,(-4330127/5000000))], 1⟩,
  ⟨#[(58,(1617619/6250000)), (59,(48296291/50000000)), (60,(-1617619/6250000)), (61,(-48296291/50000000))], 1⟩,
  ⟨#[(60,(-4330127/5000000)), (61,(49999999/100000000)), (62,(4330127/5000000)), (63,(-49999999/100000000))], 1⟩,
  ⟨#[(62,(-49999999/100000000)), (63,(4330127/5000000)), (64,(49999999/100000000)), (65,(-4330127/5000000))], 1⟩,
  ⟨#[(64,(-48296291/50000000)), (65,(-1617619/6250000)), (66,(48296291/50000000)), (67,(1617619/6250000))], 1⟩,
  ⟨#[(66,(-48296291/50000000)), (67,(1617619/6250000)), (68,(48296291/50000000)), (69,(-1617619/6250000))], 1⟩,
  ⟨#[(68,(-1617619/6250000)), (69,(-48296291/50000000)), (70,(1617619/6250000)), (71,(48296291/50000000))], 1⟩,
  ⟨#[(70,(-35355339/50000000)), (71,(-35355339/50000000)), (72,(35355339/50000000)), (73,(35355339/50000000))], 1⟩,
  ⟨#[(42,(-49999999/100000000)), (43,(4330127/5000000)), (72,(49999999/100000000)), (73,(-4330127/5000000))], 1⟩,
  ⟨#[(42,(-35355339/50000000)), (43,(35355339/50000000)), (72,(35355339/50000000)), (73,(-35355339/50000000))], 1⟩,
  ⟨#[(24,-2), (43,(-99999999/100000000)), (47,(99999999/100000000))], 0⟩,
  ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  decide +kernel

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 6)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 6) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(-1617619/6250000)), (67,(-48296291/50000000)), (90,(1617619/6250000)), (91,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 7) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(70,(48296291/50000000)), (71,(-1617619/6250000)), (90,(-48296291/50000000)), (91,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(74,(-49999999/100000000)), (75,(4330127/5000000)), (90,(49999999/100000000)), (91,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-4330127/5000000)), (43,(-49999999/100000000)), (44,(4330127/5000000)), (45,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 0)) (point H (.witness (.outer 0))) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 0 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(49999999/100000000)), (45,(-4330127/5000000)), (46,(-49999999/100000000)), (47,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(35355339/50000000)), (45,(-35355339/50000000)), (46,(-35355339/50000000)), (47,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(44,(4330127/5000000)), (45,(-49999999/100000000)), (46,(-4330127/5000000)), (47,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 0))) (point H (.site 1)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 0) 1 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(49999999/100000000)), (47,(-4330127/5000000)), (48,(-49999999/100000000)), (49,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(35355339/50000000)), (47,(-35355339/50000000)), (48,(-35355339/50000000)), (49,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(46,(4330127/5000000)), (47,(-49999999/100000000)), (48,(-4330127/5000000)), (49,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(48,(49999999/100000000)), (49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 1))) (point H (.site 2)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.outer 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(35355339/50000000)), (51,(-35355339/50000000)), (52,(-35355339/50000000)), (53,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(50,(4330127/5000000)), (51,(-49999999/100000000)), (52,(-4330127/5000000)), (53,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(52,(35355339/50000000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (55,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(54,(48296291/50000000)), (55,(1617619/6250000)), (56,(-48296291/50000000)), (57,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 3)) (point H (.witness (.outer 3))) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 3) 3 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(56,(-1617619/6250000)), (57,(48296291/50000000)), (58,(1617619/6250000)), (59,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 3))).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 3))) (point H (.site 4)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.outer 3) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(49999999/100000000)), (59,(4330127/5000000)), (60,(-49999999/100000000)), (61,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(58,(1617619/6250000)), (59,(48296291/50000000)), (60,(-1617619/6250000)), (61,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(60,(-4330127/5000000)), (61,(49999999/100000000)), (62,(4330127/5000000)), (63,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(62,(-49999999/100000000)), (63,(4330127/5000000)), (64,(49999999/100000000)), (65,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 5)) (point H (.witness (.outer 5))) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 5) 5 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(64,(-48296291/50000000)), (65,(-1617619/6250000)), (66,(48296291/50000000)), (67,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 5))) (point H (.site 6)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.outer 5) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(66,(-48296291/50000000)), (67,(1617619/6250000)), (68,(48296291/50000000)), (69,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 6)) (point H (.witness (.outer 6))) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 6) 6 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(68,(-1617619/6250000)), (69,(-48296291/50000000)), (70,(1617619/6250000)), (71,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(70,(-35355339/50000000)), (71,(-35355339/50000000)), (72,(35355339/50000000)), (73,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 7)) (point H (.witness (.outer 7))) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 7) 7 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-49999999/100000000)), (43,(4330127/5000000)), (72,(49999999/100000000)), (73,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(-35355339/50000000)), (43,(35355339/50000000)), (72,(35355339/50000000)), (73,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(24,-2), (43,(-99999999/100000000)), (47,(99999999/100000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((99999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) 0 1
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(26,-2), (42,(35355339/50000000)), (43,(-35355339/50000000)), (50,(-35355339/50000000)), (51,(35355339/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats=∅ := H.marked
  have domain : P.Profile [0] none := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  have tr01 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr02 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr07 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr12 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr23 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr34 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr45 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr56 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have tr67 := DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; decide +kernel) (by decide) (by decide) (by decide)
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 5 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 7 0] at rim
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 0+(((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7)))))))≤(((-120331/312500) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
      have original := P.all_arc_budget domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 0)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((13/40) : ℚ) : ℝ)*P.arc 1)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/2) : ℚ) : ℝ)*P.arc 1)≤(((96421/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 4 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
  · exact row_8 H
  · exact row_9 H
  · exact row_10 H
  · exact row_11 H
  · exact row_12 H
  · exact row_13 H
  · exact row_14 H
  · exact row_15 H
  · exact row_16 H
  · exact row_17 H
  · exact row_18 H
  · exact row_19 H
  · exact row_20 H
  · exact row_21 H
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H
  · exact row_30 H
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H
  · exact row_46 H
  · exact row_47 H

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block064
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block065
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block034.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block034.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨410, r"0RdA(0]]b:2nPlPG&CF,0]~SrSAbAvf3AIJ0ABj/4mI[R-_~ldO?GVFaPt=dyv9QDfK^#WGZ@c~=~hlzuLt$wj~u73Xam9$HW3MlSJ:!oX,[)d-Q[E7-:Nx8!U1)[bR,MwukrBgV&5*V$$H=Nd5Y~Z[1ni:)x#J/QPcJ1+rs!luU_pd7]VF?(vC5PgBjus1Oe]BAwVAF?b[T@uth)~;2%9hdqh+L8yO=30DE;OPzSPNWdM6Nrcej8yJY_,d&W/)WN2alVAd)LG%:,CTYycAa=+!K0mPsaEu#iJz!vZhFa=v#OaW^xVE^h^z;WJ[SoV#g05uGhzd#A1v[6qTKpyTGQ~~ecBmjFj1[rp0UGe~XCIIw6[hY!*h72G+X/sq!@YLCU0Vtv.7V(Q7fGyx9U.+Ugm-%[X!T[2@0!nO.W8OH7+axwqv77:G0BTI"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block065
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block066
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block034.entry ++
  (List.finRange 12).map Scalars.Block035.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block034.checked j
  · rw [← hj]; exact Scalars.Block035.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨401, r"00C1&0RRJ$1q1?EG(,mm0suoZjfDUJ8,;EYZ!&xT0Fr&.k1=_+4siJxfH=)]DgfllXs82_IkKP*0OtyTJDxXa%8&z*/QTha2Rf.%0OTJ~Kpd0m5CfEb%I^oip*^m,Nfc3]fJsw-MB[6713dhGrU[&4%BaEskLz?1RBEbEjNlS/NjbnI0FtwSA4%[E9Od&l0OXWFPzNQdYJfRqw$K5~0m&MVPzNeV.v.*.&XoXi2Ru](yV*t][F]6n*+$C5dDH;,&*o1D1t7c6fGI?VUGC~IC(rr3cIr1*IJTe;eGFr%-SdKpbEQBW062"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block066
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block067
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block035.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block035.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨387, r"00C1&0RRJo1q1?EMpOp^0sulY=4x@HSSKKIAP-nUf[C0J)[^f2e7B$jfF7Op1ps=rr4#^@9.Wdc0D93tzkUo7pGWNIEHB]Vn%jU)0XDY)I9YS*T:n;40]~kVs0-yU.iQXHzo&)%gC]ila0#HvqTmxr+r2.0:u8-6sDM4$,Kqff4^/ErfITRniU9P&x1a-o9-K3X0D9DbQ~~bQlu!q~dSO5w0qaEoaJJ]jx&H531?~7#P#6Nx*=7So3&4Bqv$_oWC(3&74^scAfIZqEiU9P2SSSP1J!qg0A[vnGC-,a"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block067
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block068
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block036.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block036.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨412, r"0RdA(0]]b=2nPiOGejH,0]~PqSAbv!vA7lD9]3eS0qdYZKpw~x6anm?p+Fwkp=-$P7(%S?I1j+X*chebQv8a*Fa=v,VE^h^1zNpmACZbN)[r$_t,vPBlC/Pv.Cyu6AP-:C3IO#[aG(!XT;zp8@28fn5Rs;/0D7;2PzSOC1ps:_Xix]XXkq^+F=-.%cpssT(&mQd.t-!a@A7&i7N9vx0c!xjc)g*7#z=E&8[.!F0GrF&C.NGNV;G$?0D9o=O!f8Qf#71h=Iw0VWesAXS;kv.qwrykHX2.o02QDDxr~S5!%ILDx;jie?@6=!&qwq&])XPN#/,#LN;6JrKd**[fFFH$5zhMX9/(o)3K7B(8Q@l%0qaVXLx2F$J%1kv(_u(#7,N7B1J)SAJT=#wDp2Q!Aa;vWh9KbnjG:M(4J@%U[ai^7A)#xg0(djVLsErJ4DhFv0tS^vg*,XuA,Q6v4tSH&01"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block068
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block069
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block033.entry ++
  (List.finRange 12).map Scalars.Block036.entry ++
  (List.finRange 12).map Scalars.Block037.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block033.checked j
  · rw [← hj]; exact Scalars.Block036.checked j
  · rw [← hj]; exact Scalars.Block037.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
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

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨309, r"00C1&0ssQF1@cBIGcyPW0suus[wIY29fJCi.j:nZ(5tEd$nGnLrW!-6%js=Q6;H%ydz$g50l=(BoOxGJ4/K7Y$Hh(%/HGpP0nVxbC.C8V=oXSI51,%p@+SnYh5+DzU/9cm-[@/*AD~@Vo,8n?iTVxT.c&Zai%l*8JcW2iGyrfwJX~:50?~cxk)Q*DyxG7UNSBCsm6L/qu~ev6RMi!7oOdg/KF8Tjh#c$Abzg)8PQJ(2a-6],1C_)aKpeTK4L_?F.^+W=2Qq2?0QbT"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block005.before Frame.Block005.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block005.cols Frame.Block005.before Frame.Block005.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(0,(138191206559/18381250000)), (1,(138191206559/18381250000)), (2,(138191206559/18381250000)), (3,(138191206559/18381250000)), (26,-2), (108,(55512609/100000000)), (112,(55512609/100000000))], (2588735872469747/1838125000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((138191206559/18381250000) : ℚ) : ℝ)*P.X 0+((((138191206559/18381250000) : ℚ) : ℝ)*P.Y 0+((((138191206559/18381250000) : ℚ) : ℝ)*P.X 1+((((138191206559/18381250000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((55512609/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((55512609/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((2588735872469747/1838125000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(1419/100000),(33/1000)⟩ ⟨(217/1000),(23581/100000)⟩ (some ⟨(18733/100000),(10837/50000)⟩)
    (Frame.Block005.phase0 H prior) (Frame.Block005.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad0 H prior
  have radRight := Frame.Block005.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (74323/25000) (174957/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block501.entry 3) (Scalars.Block501.checked 3) angles (74323/25000) (174957/50000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 3).lower = ((18733/100000) : ℚ) by rfl, show (Scalars.Block501.entry 3).upper = ((10837/50000) : ℚ) by rfl, show (Scalars.Block501.entry 3).left = ((55512609/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 3).right = ((62949941/100000000) : ℚ) by rfl, show min ((55512609/100000000) : ℚ) ((62949941/100000000) : ℚ) = ((55512609/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(0,(325303323681/36762500000)), (1,(325303323681/36762500000)), (2,(325303323681/36762500000)), (3,(325303323681/36762500000)), (26,-2), (108,(62949941/100000000)), (112,(62949941/100000000))], (3525312118730997/1838125000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((325303323681/36762500000) : ℚ) : ℝ)*P.X 0+((((325303323681/36762500000) : ℚ) : ℝ)*P.Y 0+((((325303323681/36762500000) : ℚ) : ℝ)*P.X 1+((((325303323681/36762500000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((62949941/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((62949941/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((3525312118730997/1838125000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(1419/100000),(33/1000)⟩ ⟨(217/1000),(23581/100000)⟩ (some ⟨(18733/100000),(10837/50000)⟩)
    (Frame.Block005.phase0 H prior) (Frame.Block005.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad0 H prior
  have radRight := Frame.Block005.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (74323/25000) (174957/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false true (Scalars.Block501.entry 3) (Scalars.Block501.checked 3) angles (74323/25000) (174957/50000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block501.entry 3).lower = ((18733/100000) : ℚ) by rfl, show (Scalars.Block501.entry 3).upper = ((10837/50000) : ℚ) by rfl, show (Scalars.Block501.entry 3).left = ((55512609/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 3).right = ((62949941/100000000) : ℚ) by rfl, show max ((55512609/100000000) : ℚ) ((62949941/100000000) : ℚ) = ((62949941/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(52046569957/5247500000)), (7,(52046569957/5247500000)), (34,-2), (114,(37054771/100000000)), (116,(37054771/100000000))], (628878704790431/524750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((52046569957/5247500000) : ℚ) : ℝ)*P.X 3+((((52046569957/5247500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((37054771/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((37054771/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((628878704790431/524750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(48203/100000),(1561/3125)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (34469/10000) (39537/10000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false false (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (39537/10000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show min ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((37054771/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(59699011761/5247500000)), (7,(59699011761/5247500000)), (34,-2), (114,(43094583/100000000)), (116,(43094583/100000000))], (423325692397251/262375000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((59699011761/5247500000) : ℚ) : ℝ)*P.X 3+((((59699011761/5247500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((43094583/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((43094583/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((423325692397251/262375000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(48203/100000),(1561/3125)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (34469/10000) (39537/10000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (39537/10000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show max ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((43094583/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(6,(-39070558337/35750000000)), (7,(-39070558337/35750000000)), (8,(-39070558337/35750000000)), (9,(-39070558337/35750000000)), (10,(-39070558337/35750000000)), (11,(-39070558337/35750000000)), (12,(-39070558337/35750000000)), (13,(-39070558337/35750000000)), (114,(49475861/50000000)), (122,(49475861/50000000)), (128,-2), (136,-2)], (-164135415573737/275000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 3+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 3+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 4+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 4+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 5+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 5+((((-39070558337/35750000000) : ℚ) : ℝ)*P.X 6+((((-39070558337/35750000000) : ℚ) : ℝ)*P.Y 6+((((49475861/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((49475861/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-164135415573737/275000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(7003/20000),(36757/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(51753/100000),(54613/100000)⟩)
    (Frame.Block005.phase6 H prior) (Frame.Block005.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad6 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (43573/12500) (399709/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true false (Scalars.Block501.entry 5) (Scalars.Block501.checked 5) angles (43573/12500) (399709/100000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 5).lower = ((51753/100000) : ℚ) by rfl, show (Scalars.Block501.entry 5).upper = ((54613/100000) : ℚ) by rfl, show (Scalars.Block501.entry 5).left = ((99848391/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 5).right = ((49475861/50000000) : ℚ) by rfl, show min ((99848391/100000000) : ℚ) ((49475861/50000000) : ℚ) = ((49475861/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(8,(966771156011/97600000000)), (9,(966771156011/97600000000)), (36,-2), (116,(18904643/50000000)), (118,(18904643/50000000))], (5965944803743881/4880000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((966771156011/97600000000) : ℚ) : ℝ)*P.X 4+((((966771156011/97600000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((18904643/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((18904643/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((5965944803743881/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(48203/100000),(1561/3125)⟩ ⟨(12331/20000),(3959/6250)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase8 H prior) (Frame.Block005.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad8 H prior
  have radRight := Frame.Block005.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (345119/100000) (394491/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false false (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show min ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((18904643/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(8,(1105075409079/97600000000)), (9,(1105075409079/97600000000)), (36,-2), (116,(2713239/6250000)), (118,(2713239/6250000))], (7897973948687613/4880000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1105075409079/97600000000) : ℚ) : ℝ)*P.X 4+((((1105075409079/97600000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((2713239/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((2713239/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((7897973948687613/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(48203/100000),(1561/3125)⟩ ⟨(12331/20000),(3959/6250)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase8 H prior) (Frame.Block005.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad8 H prior
  have radRight := Frame.Block005.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (345119/100000) (394491/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show max ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((2713239/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(10,(966771156011/97600000000)), (11,(966771156011/97600000000)), (38,-2), (118,(18904643/50000000)), (120,(18904643/50000000))], (5965944803743881/4880000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((966771156011/97600000000) : ℚ) : ℝ)*P.X 5+((((966771156011/97600000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((18904643/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((18904643/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((5965944803743881/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(12331/20000),(3959/6250)⟩ ⟨(75049/100000),(76797/100000)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase10 H prior) (Frame.Block005.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad10 H prior
  have radRight := Frame.Block005.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (345119/100000) (394491/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false false (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show min ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((18904643/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(10,(1105075409079/97600000000)), (11,(1105075409079/97600000000)), (38,-2), (118,(2713239/6250000)), (120,(2713239/6250000))], (7897973948687613/4880000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1105075409079/97600000000) : ℚ) : ℝ)*P.X 5+((((1105075409079/97600000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((2713239/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((2713239/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((7897973948687613/4880000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(12331/20000),(3959/6250)⟩ ⟨(75049/100000),(76797/100000)⟩ (some ⟨(6171/50000),(7147/50000)⟩)
    (Frame.Block005.phase10 H prior) (Frame.Block005.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad10 H prior
  have radRight := Frame.Block005.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (345119/100000) (394491/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 6) (Scalars.Block501.checked 6) angles (345119/100000) (394491/100000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 6).lower = ((6171/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).upper = ((7147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 6).left = ((18904643/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 6).right = ((2713239/6250000) : ℚ) by rfl, show max ((18904643/50000000) : ℚ) ((2713239/6250000) : ℚ) = ((2713239/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(12,(52046569957/5247500000)), (13,(52046569957/5247500000)), (40,-2), (120,(37054771/100000000)), (122,(37054771/100000000))], (628878704790431/524750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((52046569957/5247500000) : ℚ) : ℝ)*P.X 6+((((52046569957/5247500000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((37054771/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((37054771/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((628878704790431/524750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(75049/100000),(76797/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase12 H prior) (Frame.Block005.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad12 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (34469/10000) (395369/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false false (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (395369/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show min ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((37054771/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(12,(596988607657/52475000000)), (13,(596988607657/52475000000)), (40,-2), (120,(43094583/100000000)), (122,(43094583/100000000))], (4233246216895787/2623750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((596988607657/52475000000) : ℚ) : ℝ)*P.X 6+((((596988607657/52475000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((43094583/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((43094583/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((4233246216895787/2623750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(75049/100000),(76797/100000)⟩ ⟨(88243/100000),(17997/20000)⟩ (some ⟨(12083/100000),(7091/50000)⟩)
    (Frame.Block005.phase12 H prior) (Frame.Block005.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block005.rad12 H prior
  have radRight := Frame.Block005.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (34469/10000) (395369/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block501.entry 4) (Scalars.Block501.checked 4) angles (34469/10000) (395369/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block501.entry 4).lower = ((12083/100000) : ℚ) by rfl, show (Scalars.Block501.entry 4).upper = ((7091/50000) : ℚ) by rfl, show (Scalars.Block501.entry 4).left = ((37054771/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 4).right = ((43094583/100000000) : ℚ) by rfl, show max ((37054771/100000000) : ℚ) ((43094583/100000000) : ℚ) = ((43094583/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.paid (coordinates H Frame.Block005.cols) ⟨#[(42,(49451541/50000000)), (43,(14770929/100000000)), (108,(-10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (157,(1/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49451541/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((14770929/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((1/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 0))*(Contraction.Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block005.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (1419/100000) (33/1000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 0) (H:=H) (.inner 0) (Scalars.Block700.checked 0) (by rw [show (Scalars.Block700.entry 0).cert.lower = ((1419/100000) : ℚ) by rfl, show (Scalars.Block700.entry 0).cert.upper = ((33/1000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 0).x = ((49451541/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).y = ((14770929/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).intercept = ((10000000104240500000000000000000000000000000000001448516997471155791563776849660141679353293160932617357740271991234324536861/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 0).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block005.cols Frame.Block005.before Frame.Block005.other
    sectors itemsPayload manualRows prior (Frame.Block005.other_actual H prior)
    sectors_checked items_checked ⟨row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_31 H prior, row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_47 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block069
end
