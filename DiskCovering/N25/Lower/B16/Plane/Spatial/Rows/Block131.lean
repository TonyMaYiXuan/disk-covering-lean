module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block065
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block503
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block061
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block064
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block065
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block503
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block700

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block131

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry ++
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block065.entry

private def sectors : Array Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block061.checked j
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block065.checked j

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(473778266967/67570000000)), (1,(473778266967/67570000000)), (2,(473778266967/67570000000)), (3,(473778266967/67570000000)), (25,-2), (105,(50809467/100000000)), (109,(50809467/100000000))], (55432057235139/46600000000000)⟩,
  ⟨#[(0,(801857748879/84462500000)), (1,(801857748879/84462500000)), (2,(801857748879/84462500000)), (3,(801857748879/84462500000)), (25,-2), (105,(67815453/100000000)), (109,(67815453/100000000))], (327959819291511/145625000000000)⟩,
  ⟨#[(0,(194289349403/253600000000)), (1,(194289349403/253600000000)), (2,(194289349403/253600000000)), (3,(194289349403/253600000000)), (4,(194289349403/253600000000)), (5,(194289349403/253600000000)), (6,(194289349403/253600000000)), (7,(194289349403/253600000000)), (105,(97936273/100000000)), (113,(97936273/100000000)), (121,-2), (127,-2)], (4227930532358683/12680000000000000)⟩,
  ⟨#[(0,(33153947691/31700000000)), (1,(33153947691/31700000000)), (2,(33153947691/31700000000)), (3,(33153947691/31700000000)), (4,(33153947691/31700000000)), (5,(33153947691/31700000000)), (6,(33153947691/31700000000)), (7,(33153947691/31700000000)), (105,(49968497/50000000)), (113,(49968497/50000000)), (121,-2), (127,-2)], (169516134544083/317000000000000)⟩,
  ⟨#[(2,(4494867757289/509000000000)), (3,(4494867757289/509000000000)), (29,-2), (107,(3617659/12500000)), (109,(3617659/12500000))], (21004517029811497/25450000000000000)⟩,
  ⟨#[(4,(376931887851/42280000000)), (5,(376931887851/42280000000)), (31,-2), (109,(33178247/100000000)), (111,(33178247/100000000))], (811534354543203/845600000000000)⟩,
  ⟨#[(4,(-357628121383/305950000000)), (5,(-357628121383/305950000000)), (6,(-357628121383/305950000000)), (7,(-357628121383/305950000000)), (8,(-357628121383/305950000000)), (9,(-357628121383/305950000000)), (10,(-357628121383/305950000000)), (11,(-357628121383/305950000000)), (109,(97633301/100000000)), (117,(97633301/100000000)), (123,-2), (131,-2)], (-20362987603426637/30595000000000000)⟩,
  ⟨#[(4,(-949044510819/611900000000)), (5,(-949044510819/611900000000)), (6,(-949044510819/611900000000)), (7,(-949044510819/611900000000)), (8,(-949044510819/611900000000)), (9,(-949044510819/611900000000)), (10,(-949044510819/611900000000)), (11,(-949044510819/611900000000)), (109,(4998341/5000000)), (117,(4998341/5000000)), (123,-2), (131,-2)], (-2411522101991079/3059500000000000)⟩,
  ⟨#[(6,(15436748341/1661328125)), (7,(15436748341/1661328125)), (33,-2), (111,(16460143/50000000)), (113,(16460143/50000000))], (82416799392599/83066406250000)⟩,
  ⟨#[(6,(662600769319/53162500000)), (7,(662600769319/53162500000)), (33,-2), (111,(226029/500000)), (113,(226029/500000))], (9893292086701989/5316250000000000)⟩,
  ⟨#[(6,(-348611261933/293750000000)), (7,(-348611261933/293750000000)), (8,(-348611261933/293750000000)), (9,(-348611261933/293750000000)), (10,(-348611261933/293750000000)), (11,(-348611261933/293750000000)), (12,(-348611261933/293750000000)), (13,(-348611261933/293750000000)), (111,(48898107/50000000)), (119,(48898107/50000000)), (125,-2), (133,-2)], (-3952903099058287/5875000000000000)⟩,
  ⟨#[(6,(-467925132541/293750000000)), (7,(-467925132541/293750000000)), (8,(-467925132541/293750000000)), (9,(-467925132541/293750000000)), (10,(-467925132541/293750000000)), (11,(-467925132541/293750000000)), (12,(-467925132541/293750000000)), (13,(-467925132541/293750000000)), (111,(4998341/5000000)), (119,(4998341/5000000)), (125,-2), (133,-2)], (-1188997761786681/1468750000000000)⟩,
  ⟨#[(8,(1891507930679/202700000000)), (9,(1891507930679/202700000000)), (35,-2), (113,(33752573/100000000)), (115,(33752573/100000000))], (20729035412311161/20270000000000000)⟩,
  ⟨#[(8,(2545456131129/202700000000)), (9,(2545456131129/202700000000)), (35,-2), (113,(9087087/20000000)), (115,(9087087/20000000))], (38214932896639677/20270000000000000)⟩,
  ⟨#[(10,(372240320907/40120000000)), (11,(372240320907/40120000000)), (37,-2), (115,(8467709/25000000)), (117,(8467709/25000000))], (240839487626829/236000000000000)⟩,
  ⟨#[(10,(625417141713/50150000000)), (11,(625417141713/50150000000)), (37,-2), (115,(22714919/50000000)), (117,(22714919/50000000))], (552243336132579/295000000000000)⟩,
  ⟨#[(12,(26090459089/2834000000)), (13,(26090459089/2834000000)), (39,-2), (117,(32988507/100000000)), (119,(32988507/100000000))], (279194002711389/283400000000000)⟩,
  ⟨#[(12,(65504202067/5313750000)), (13,(65504202067/5313750000)), (39,-2), (117,(45264637/100000000)), (119,(45264637/100000000))], (40809117887741/22140625000000)⟩,
  ⟨#[(41,(646879/12500000)), (42,(19973201/20000000)), (105,(-258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-62831853/10000000))], (1/3125000)⟩]

private def itemsPayload : CompactData.Payload := ⟨259,
    "1c 3 i 0 5 5 8 3l 3m 3 j @8,7 e 0 6 6 8 3n 3o 3 f @8,7 g @8,7 h @8,7 i @o,9 2 7 8 3p 3q @o,3 @8,6 i @8,7 j @8,7 k @8,7 l @8,6 0 0 0 1 0 2 0 3 0 4 \
      0 5 0 6 0 7 0 8 0 9 0 a 0 b 0 c 0 d 0 e 0 f 0 g 0 h b 0 0 49 b 0 1 49 9 0 0 2x 49 4a g @x,3 1 @8,7 3 @8,7 2 @8,5 7 0 k 15 16 2x 4a @8,3 l @8,7 m \
      @8,7 0 @8,7 n @8,7 o @8,5 0 i 7 0 p @a,5 b 1 0 4b 9 1 0 2y 4b 4c h 1 9 1 1 @8,5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(473778266967/67570000000)), (1,(473778266967/67570000000)), (2,(473778266967/67570000000)), (3,(473778266967/67570000000)), (25,-2), (105,(50809467/100000000)), (109,(50809467/100000000))], (55432057235139/46600000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((473778266967/67570000000) : ℚ) : ℝ)*P.X 0+((((473778266967/67570000000) : ℚ) : ℝ)*P.Y 0+((((473778266967/67570000000) : ℚ) : ℝ)*P.X 1+((((473778266967/67570000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((50809467/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((50809467/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((55432057235139/46600000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(3393/20000),(11861/50000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (55719/20000) (94303/25000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block502.entry 10) (Scalars.Block502.checked 10) angles (55719/20000) (94303/25000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 10).lower = ((3393/20000) : ℚ) by rfl, show (Scalars.Block502.entry 10).upper = ((11861/50000) : ℚ) by rfl, show (Scalars.Block502.entry 10).left = ((50809467/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 10).right = ((67815453/100000000) : ℚ) by rfl, show min ((50809467/100000000) : ℚ) ((67815453/100000000) : ℚ) = ((50809467/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(801857748879/84462500000)), (1,(801857748879/84462500000)), (2,(801857748879/84462500000)), (3,(801857748879/84462500000)), (25,-2), (105,(67815453/100000000)), (109,(67815453/100000000))], (327959819291511/145625000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((801857748879/84462500000) : ℚ) : ℝ)*P.X 0+((((801857748879/84462500000) : ℚ) : ℝ)*P.Y 0+((((801857748879/84462500000) : ℚ) : ℝ)*P.X 1+((((801857748879/84462500000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((67815453/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((67815453/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((327959819291511/145625000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(3393/20000),(11861/50000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (55719/20000) (94303/25000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false true (Scalars.Block502.entry 10) (Scalars.Block502.checked 10) angles (55719/20000) (94303/25000) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 10).lower = ((3393/20000) : ℚ) by rfl, show (Scalars.Block502.entry 10).upper = ((11861/50000) : ℚ) by rfl, show (Scalars.Block502.entry 10).left = ((50809467/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 10).right = ((67815453/100000000) : ℚ) by rfl, show max ((50809467/100000000) : ℚ) ((67815453/100000000) : ℚ) = ((67815453/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(194289349403/253600000000)), (1,(194289349403/253600000000)), (2,(194289349403/253600000000)), (3,(194289349403/253600000000)), (4,(194289349403/253600000000)), (5,(194289349403/253600000000)), (6,(194289349403/253600000000)), (7,(194289349403/253600000000)), (105,(97936273/100000000)), (113,(97936273/100000000)), (121,-2), (127,-2)], (4227930532358683/12680000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((194289349403/253600000000) : ℚ) : ℝ)*P.X 0+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 0+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 1+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 1+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 2+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 2+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 3+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 3+((((97936273/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((97936273/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((4227930532358683/12680000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(21761/50000),(5113/10000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (291329/100000) (49713/12500) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true false (Scalars.Block502.entry 11) (Scalars.Block502.checked 11) angles (291329/100000) (49713/12500) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 11).lower = ((21761/50000) : ℚ) by rfl, show (Scalars.Block502.entry 11).upper = ((5113/10000) : ℚ) by rfl, show (Scalars.Block502.entry 11).left = ((97936273/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 11).right = ((49968497/50000000) : ℚ) by rfl, show min ((97936273/100000000) : ℚ) ((49968497/50000000) : ℚ) = ((97936273/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(33153947691/31700000000)), (1,(33153947691/31700000000)), (2,(33153947691/31700000000)), (3,(33153947691/31700000000)), (4,(33153947691/31700000000)), (5,(33153947691/31700000000)), (6,(33153947691/31700000000)), (7,(33153947691/31700000000)), (105,(49968497/50000000)), (113,(49968497/50000000)), (121,-2), (127,-2)], (169516134544083/317000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((33153947691/31700000000) : ℚ) : ℝ)*P.X 0+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 0+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 1+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 1+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 2+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 2+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 3+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 3+((((49968497/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((49968497/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((169516134544083/317000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(21761/50000),(5113/10000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (291329/100000) (49713/12500) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true true (Scalars.Block502.entry 11) (Scalars.Block502.checked 11) angles (291329/100000) (49713/12500) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 11).lower = ((21761/50000) : ℚ) by rfl, show (Scalars.Block502.entry 11).upper = ((5113/10000) : ℚ) by rfl, show (Scalars.Block502.entry 11).left = ((97936273/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 11).right = ((49968497/50000000) : ℚ) by rfl, show max ((97936273/100000000) : ℚ) ((49968497/50000000) : ℚ) = ((49968497/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(2,(4494867757289/509000000000)), (3,(4494867757289/509000000000)), (29,-2), (107,(3617659/12500000)), (109,(3617659/12500000))], (21004517029811497/25450000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((4494867757289/509000000000) : ℚ) : ℝ)*P.X 1+((((4494867757289/509000000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 1 2+((((3617659/12500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 2))+(((3617659/12500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))≤(((21004517029811497/25450000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 1 1 (by decide) ⟨(4029/50000),(378/3125)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(4673/50000),(3609/25000)⟩)
    (Frame.Block009.phase2 H prior) (Frame.Block009.phase4 H prior) (prior ⟨48,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad2 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 1 2∈Set.Icc (302237/100000) (97831/20000) := by
    change Short.radiusAt P 2 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 1 1 (by decide) false false (Scalars.Block503.entry 0) (Scalars.Block503.checked 0) angles (302237/100000) (97831/20000) rad
  rw [show Diameter.finish 1 1 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (1 : Fin 8) = (1 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (1 : Fin 8).val = 2 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block503.entry 0).lower = ((4673/50000) : ℚ) by rfl, show (Scalars.Block503.entry 0).upper = ((3609/25000) : ℚ) by rfl, show (Scalars.Block503.entry 0).left = ((3617659/12500000) : ℚ) by rfl, show (Scalars.Block503.entry 0).right = ((43813269/100000000) : ℚ) by rfl, show min ((3617659/12500000) : ℚ) ((43813269/100000000) : ℚ) = ((3617659/12500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(376931887851/42280000000)), (5,(376931887851/42280000000)), (31,-2), (109,(33178247/100000000)), (111,(33178247/100000000))], (811534354543203/845600000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((376931887851/42280000000) : ℚ) : ℝ)*P.X 2+((((376931887851/42280000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*Faces.chord P 2 3+((((33178247/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((33178247/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))))≤(((811534354543203/845600000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 1 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(34011/100000),(943/2500)⟩ (some ⟨(2153/20000),(14993/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad6 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 3∈Set.Icc (30893/10000) (12843/3125) := by
    change Short.radiusAt P 4 + Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 1 (by decide) false false (Scalars.Block503.entry 1) (Scalars.Block503.checked 1) angles (30893/10000) (12843/3125) rad
  rw [show Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block503.entry 1).lower = ((2153/20000) : ℚ) by rfl, show (Scalars.Block503.entry 1).upper = ((14993/100000) : ℚ) by rfl, show (Scalars.Block503.entry 1).left = ((33178247/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 1).right = ((22689727/50000000) : ℚ) by rfl, show min ((33178247/100000000) : ℚ) ((22689727/50000000) : ℚ) = ((33178247/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(-357628121383/305950000000)), (5,(-357628121383/305950000000)), (6,(-357628121383/305950000000)), (7,(-357628121383/305950000000)), (8,(-357628121383/305950000000)), (9,(-357628121383/305950000000)), (10,(-357628121383/305950000000)), (11,(-357628121383/305950000000)), (109,(97633301/100000000)), (117,(97633301/100000000)), (123,-2), (131,-2)], (-20362987603426637/30595000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 2+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 2+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 3+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 3+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 4+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 4+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 5+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 5+((((97633301/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((97633301/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-20362987603426637/30595000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(2541/5000),(56939/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (153257/50000) (406701/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true false (Scalars.Block503.entry 2) (Scalars.Block503.checked 2) angles (153257/50000) (406701/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 2).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 2).upper = ((56939/100000) : ℚ) by rfl, show (Scalars.Block503.entry 2).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 2).right = ((97633301/100000000) : ℚ) by rfl, show min ((4998341/5000000) : ℚ) ((97633301/100000000) : ℚ) = ((97633301/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(-949044510819/611900000000)), (5,(-949044510819/611900000000)), (6,(-949044510819/611900000000)), (7,(-949044510819/611900000000)), (8,(-949044510819/611900000000)), (9,(-949044510819/611900000000)), (10,(-949044510819/611900000000)), (11,(-949044510819/611900000000)), (109,(4998341/5000000)), (117,(4998341/5000000)), (123,-2), (131,-2)], (-2411522101991079/3059500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 2+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 2+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 3+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 3+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 4+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 4+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 5+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 5+((((4998341/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+((((4998341/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*Faces.chord P 2 8+((-2 : ℚ) : ℝ)*Faces.chord P 6 8)))))))))))≤(((-2411522101991079/3059500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 4 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(2541/5000),(56939/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 6∈Set.Icc (153257/50000) (406701/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 4 (by decide) true true (Scalars.Block503.entry 2) (Scalars.Block503.checked 2) angles (153257/50000) (406701/100000) rad
  rw [show Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 2).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 2).upper = ((56939/100000) : ℚ) by rfl, show (Scalars.Block503.entry 2).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 2).right = ((97633301/100000000) : ℚ) by rfl, show max ((4998341/5000000) : ℚ) ((97633301/100000000) : ℚ) = ((4998341/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(15436748341/1661328125)), (7,(15436748341/1661328125)), (33,-2), (111,(16460143/50000000)), (113,(16460143/50000000))], (82416799392599/83066406250000)⟩ := by
  rw [Advance.paid_iff]
  change ((((15436748341/1661328125) : ℚ) : ℝ)*P.X 3+((((15436748341/1661328125) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((16460143/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((16460143/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((82416799392599/83066406250000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(5339/50000),(14931/100000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (10052/3125) (107867/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false false (Scalars.Block503.entry 3) (Scalars.Block503.checked 3) angles (10052/3125) (107867/25000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block503.entry 3).lower = ((5339/50000) : ℚ) by rfl, show (Scalars.Block503.entry 3).upper = ((14931/100000) : ℚ) by rfl, show (Scalars.Block503.entry 3).left = ((16460143/50000000) : ℚ) by rfl, show (Scalars.Block503.entry 3).right = ((226029/500000) : ℚ) by rfl, show min ((16460143/50000000) : ℚ) ((226029/500000) : ℚ) = ((16460143/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(662600769319/53162500000)), (7,(662600769319/53162500000)), (33,-2), (111,(226029/500000)), (113,(226029/500000))], (9893292086701989/5316250000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((662600769319/53162500000) : ℚ) : ℝ)*P.X 3+((((662600769319/53162500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((226029/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((226029/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((9893292086701989/5316250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(5339/50000),(14931/100000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (10052/3125) (107867/25000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block503.entry 3) (Scalars.Block503.checked 3) angles (10052/3125) (107867/25000) rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block503.entry 3).lower = ((5339/50000) : ℚ) by rfl, show (Scalars.Block503.entry 3).upper = ((14931/100000) : ℚ) by rfl, show (Scalars.Block503.entry 3).left = ((16460143/50000000) : ℚ) by rfl, show (Scalars.Block503.entry 3).right = ((226029/500000) : ℚ) by rfl, show max ((16460143/50000000) : ℚ) ((226029/500000) : ℚ) = ((226029/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(-348611261933/293750000000)), (7,(-348611261933/293750000000)), (8,(-348611261933/293750000000)), (9,(-348611261933/293750000000)), (10,(-348611261933/293750000000)), (11,(-348611261933/293750000000)), (12,(-348611261933/293750000000)), (13,(-348611261933/293750000000)), (111,(48898107/50000000)), (119,(48898107/50000000)), (125,-2), (133,-2)], (-3952903099058287/5875000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 3+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 3+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 4+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 4+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 5+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 5+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 6+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 6+((((48898107/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((48898107/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-3952903099058287/5875000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(2541/5000),(11339/20000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (321211/100000) (431147/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true false (Scalars.Block503.entry 4) (Scalars.Block503.checked 4) angles (321211/100000) (431147/100000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 4).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 4).upper = ((11339/20000) : ℚ) by rfl, show (Scalars.Block503.entry 4).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 4).right = ((48898107/50000000) : ℚ) by rfl, show min ((4998341/5000000) : ℚ) ((48898107/50000000) : ℚ) = ((48898107/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(-467925132541/293750000000)), (7,(-467925132541/293750000000)), (8,(-467925132541/293750000000)), (9,(-467925132541/293750000000)), (10,(-467925132541/293750000000)), (11,(-467925132541/293750000000)), (12,(-467925132541/293750000000)), (13,(-467925132541/293750000000)), (111,(4998341/5000000)), (119,(4998341/5000000)), (125,-2), (133,-2)], (-1188997761786681/1468750000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 3+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 3+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 4+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 4+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 5+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 5+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 6+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 6+((((4998341/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+((((4998341/5000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*Faces.chord P 3 8+((-2 : ℚ) : ℝ)*Faces.chord P 7 8)))))))))))≤(((-1188997761786681/1468750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 4 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(2541/5000),(11339/20000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 7∈Set.Icc (321211/100000) (431147/100000) := by
    change Short.radiusAt P 6 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 4 (by decide) true true (Scalars.Block503.entry 4) (Scalars.Block503.checked 4) angles (321211/100000) (431147/100000) rad
  rw [show Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 4).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 4).upper = ((11339/20000) : ℚ) by rfl, show (Scalars.Block503.entry 4).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 4).right = ((48898107/50000000) : ℚ) by rfl, show max ((4998341/5000000) : ℚ) ((48898107/50000000) : ℚ) = ((4998341/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(8,(1891507930679/202700000000)), (9,(1891507930679/202700000000)), (35,-2), (113,(33752573/100000000)), (115,(33752573/100000000))], (20729035412311161/20270000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((1891507930679/202700000000) : ℚ) : ℝ)*P.X 4+((((1891507930679/202700000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((33752573/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((33752573/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((20729035412311161/20270000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(5913/12500),(50981/100000)⟩ ⟨(60849/100000),(3219/5000)⟩ (some ⟨(10959/100000),(15013/100000)⟩)
    (Frame.Block009.phase8 H prior) (Frame.Block009.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad8 H prior
  have radRight := Frame.Block009.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (323809/100000) (435759/100000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false false (Scalars.Block503.entry 5) (Scalars.Block503.checked 5) angles (323809/100000) (435759/100000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block503.entry 5).lower = ((10959/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).upper = ((15013/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).left = ((33752573/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 5).right = ((9087087/20000000) : ℚ) by rfl, show min ((33752573/100000000) : ℚ) ((9087087/20000000) : ℚ) = ((33752573/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(8,(2545456131129/202700000000)), (9,(2545456131129/202700000000)), (35,-2), (113,(9087087/20000000)), (115,(9087087/20000000))], (38214932896639677/20270000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((2545456131129/202700000000) : ℚ) : ℝ)*P.X 4+((((2545456131129/202700000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((9087087/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((9087087/20000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((38214932896639677/20270000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(5913/12500),(50981/100000)⟩ ⟨(60849/100000),(3219/5000)⟩ (some ⟨(10959/100000),(15013/100000)⟩)
    (Frame.Block009.phase8 H prior) (Frame.Block009.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad8 H prior
  have radRight := Frame.Block009.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (323809/100000) (435759/100000) := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block503.entry 5) (Scalars.Block503.checked 5) angles (323809/100000) (435759/100000) rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block503.entry 5).lower = ((10959/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).upper = ((15013/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).left = ((33752573/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 5).right = ((9087087/20000000) : ℚ) by rfl, show max ((33752573/100000000) : ℚ) ((9087087/20000000) : ℚ) = ((9087087/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(10,(372240320907/40120000000)), (11,(372240320907/40120000000)), (37,-2), (115,(8467709/25000000)), (117,(8467709/25000000))], (240839487626829/236000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((372240320907/40120000000) : ℚ) : ℝ)*P.X 5+((((372240320907/40120000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((8467709/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((8467709/25000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((240839487626829/236000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60849/100000),(3219/5000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(10999/100000),(15011/100000)⟩)
    (Frame.Block009.phase10 H prior) (Frame.Block009.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad10 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (64407/20000) (108213/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false false (Scalars.Block503.entry 6) (Scalars.Block503.checked 6) angles (64407/20000) (108213/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 6).lower = ((10999/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).upper = ((15011/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).left = ((8467709/25000000) : ℚ) by rfl, show (Scalars.Block503.entry 6).right = ((22714919/50000000) : ℚ) by rfl, show min ((8467709/25000000) : ℚ) ((22714919/50000000) : ℚ) = ((8467709/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(10,(625417141713/50150000000)), (11,(625417141713/50150000000)), (37,-2), (115,(22714919/50000000)), (117,(22714919/50000000))], (552243336132579/295000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((625417141713/50150000000) : ℚ) : ℝ)*P.X 5+((((625417141713/50150000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((22714919/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((22714919/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((552243336132579/295000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(60849/100000),(3219/5000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(10999/100000),(15011/100000)⟩)
    (Frame.Block009.phase10 H prior) (Frame.Block009.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad10 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (64407/20000) (108213/25000) := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block503.entry 6) (Scalars.Block503.checked 6) angles (64407/20000) (108213/25000) rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 6).lower = ((10999/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).upper = ((15011/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).left = ((8467709/25000000) : ℚ) by rfl, show (Scalars.Block503.entry 6).right = ((22714919/50000000) : ℚ) by rfl, show max ((8467709/25000000) : ℚ) ((22714919/50000000) : ℚ) = ((22714919/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(12,(26090459089/2834000000)), (13,(26090459089/2834000000)), (39,-2), (117,(32988507/100000000)), (119,(32988507/100000000))], (279194002711389/283400000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((26090459089/2834000000) : ℚ) : ℝ)*P.X 6+((((26090459089/2834000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((32988507/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((32988507/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((279194002711389/283400000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(9291/12500),(38969/50000)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(10701/100000),(1869/12500)⟩)
    (Frame.Block009.phase12 H prior) (Frame.Block009.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad12 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (63759/20000) (53359/12500) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false false (Scalars.Block503.entry 7) (Scalars.Block503.checked 7) angles (63759/20000) (53359/12500) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 7).lower = ((10701/100000) : ℚ) by rfl, show (Scalars.Block503.entry 7).upper = ((1869/12500) : ℚ) by rfl, show (Scalars.Block503.entry 7).left = ((32988507/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 7).right = ((45264637/100000000) : ℚ) by rfl, show min ((32988507/100000000) : ℚ) ((45264637/100000000) : ℚ) = ((32988507/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(12,(65504202067/5313750000)), (13,(65504202067/5313750000)), (39,-2), (117,(45264637/100000000)), (119,(45264637/100000000))], (40809117887741/22140625000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((65504202067/5313750000) : ℚ) : ℝ)*P.X 6+((((65504202067/5313750000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((45264637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((45264637/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((40809117887741/22140625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(9291/12500),(38969/50000)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(10701/100000),(1869/12500)⟩)
    (Frame.Block009.phase12 H prior) (Frame.Block009.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block503.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad12 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (63759/20000) (53359/12500) := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block503.entry 7) (Scalars.Block503.checked 7) angles (63759/20000) (53359/12500) rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 7).lower = ((10701/100000) : ℚ) by rfl, show (Scalars.Block503.entry 7).upper = ((1869/12500) : ℚ) by rfl, show (Scalars.Block503.entry 7).left = ((32988507/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 7).right = ((45264637/100000000) : ℚ) by rfl, show max ((32988507/100000000) : ℚ) ((45264637/100000000) : ℚ) = ((45264637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(646879/12500000)), (42,(19973201/20000000)), (105,(-258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-62831853/10000000))], (1/3125000)⟩ := by
  rw [Advance.paid_iff]
  change ((((646879/12500000) : ℚ) : ℝ)*(point H (.site 0)).1+((((19973201/20000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((-62831853/10000000) : ℚ) : ℝ)*((Ray.rad (P:=P) (.inner 0))*(Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase0 H prior
  push_cast at actualPhase
  have range : (Ray.phase H (.inner 0))∈Set.Icc (-103/12500) (2169/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := AngularSector.Tangent.sound (Scalars.Block700.entry 10) (H:=H) (.inner 0) (Scalars.Block700.checked 10) (by rw [show (Scalars.Block700.entry 10).cert.lower = ((-103/12500) : ℚ) by rfl, show (Scalars.Block700.entry 10).cert.upper = ((2169/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 10).x = ((646879/12500000) : ℚ) by rfl, show (Scalars.Block700.entry 10).y = ((19973201/20000000) : ℚ) by rfl, show (Scalars.Block700.entry 10).intercept = ((258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 10).slope = ((62831853/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_13 H prior, row_14 H prior, row_15 H prior, row_16 H prior, row_17 H prior, row_18 H prior, row_19 H prior, row_20 H prior, row_21 H prior, row_22 H prior, row_23 H prior, row_24 H prior, row_25 H prior, row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_43 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block131
