module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block010

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block130
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0ssSn1@cBIBSi/Y0svG)&kFzmV=:a!zRdl57yF!fpbuf3(4Y=+hT+Z?-Q](90qhU~6anrO8e9kO/[K5@KnH]exKIbQ2fR/R(~Im,JvGaChyd@[@X+??0QZUjoOyi-FQ~ci!2li*9;;J?z.%LC]JalM=PPg40QQIgiU9Wt1aJcPFMNM*=qj!)m-/HB8lVqCXPbb%@viZXpaa4JDxeQW?y+]-1JtSjpbu84!3c.aA3%TmDS$je(W(ISFG]Eb]1npQ3(#MI0ALRY"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block130
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block131
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry ++
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block065.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block061.checked j
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block065.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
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

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨259, r"00C1&0RRGn1q1?EL@!D#0]_HM,VXp!g.iQW;%.3GIVc0!gD^t@J=won0qin:pbuk^w*h,Bj46fQdLS/h1KDH%KpxL1$?iD6d@V[abF#8wJDJMl(MXg+9F0aIYB+]HW;Gpcw2+lDu+v6l2eS^$pbvXc+[t~zQ^Wy%9;ce$0QR?*PzSckx5=zYJ-qQ6j[G2Pv^tl+Cn][]IA+UH&T?+606)q"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(473778266967/67570000000)), (1,(473778266967/67570000000)), (2,(473778266967/67570000000)), (3,(473778266967/67570000000)), (25,-2), (105,(50809467/100000000)), (109,(50809467/100000000))], (55432057235139/46600000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((473778266967/67570000000) : ℚ) : ℝ)*P.X 0+((((473778266967/67570000000) : ℚ) : ℝ)*P.Y 0+((((473778266967/67570000000) : ℚ) : ℝ)*P.X 1+((((473778266967/67570000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((50809467/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((50809467/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((55432057235139/46600000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(3393/20000),(11861/50000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (55719/20000) (94303/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block502.entry 10) (Scalars.Block502.checked 10) angles (55719/20000) (94303/25000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 10).lower = ((3393/20000) : ℚ) by rfl, show (Scalars.Block502.entry 10).upper = ((11861/50000) : ℚ) by rfl, show (Scalars.Block502.entry 10).left = ((50809467/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 10).right = ((67815453/100000000) : ℚ) by rfl, show min ((50809467/100000000) : ℚ) ((67815453/100000000) : ℚ) = ((50809467/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(801857748879/84462500000)), (1,(801857748879/84462500000)), (2,(801857748879/84462500000)), (3,(801857748879/84462500000)), (25,-2), (105,(67815453/100000000)), (109,(67815453/100000000))], (327959819291511/145625000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((801857748879/84462500000) : ℚ) : ℝ)*P.X 0+((((801857748879/84462500000) : ℚ) : ℝ)*P.Y 0+((((801857748879/84462500000) : ℚ) : ℝ)*P.X 1+((((801857748879/84462500000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((67815453/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((67815453/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((327959819291511/145625000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(3393/20000),(11861/50000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (55719/20000) (94303/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false true (Scalars.Block502.entry 10) (Scalars.Block502.checked 10) angles (55719/20000) (94303/25000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 10).lower = ((3393/20000) : ℚ) by rfl, show (Scalars.Block502.entry 10).upper = ((11861/50000) : ℚ) by rfl, show (Scalars.Block502.entry 10).left = ((50809467/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 10).right = ((67815453/100000000) : ℚ) by rfl, show max ((50809467/100000000) : ℚ) ((67815453/100000000) : ℚ) = ((67815453/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(194289349403/253600000000)), (1,(194289349403/253600000000)), (2,(194289349403/253600000000)), (3,(194289349403/253600000000)), (4,(194289349403/253600000000)), (5,(194289349403/253600000000)), (6,(194289349403/253600000000)), (7,(194289349403/253600000000)), (105,(97936273/100000000)), (113,(97936273/100000000)), (121,-2), (127,-2)], (4227930532358683/12680000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((194289349403/253600000000) : ℚ) : ℝ)*P.X 0+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 0+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 1+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 1+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 2+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 2+((((194289349403/253600000000) : ℚ) : ℝ)*P.X 3+((((194289349403/253600000000) : ℚ) : ℝ)*P.Y 3+((((97936273/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((97936273/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((4227930532358683/12680000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(21761/50000),(5113/10000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (291329/100000) (49713/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true false (Scalars.Block502.entry 11) (Scalars.Block502.checked 11) angles (291329/100000) (49713/12500) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 11).lower = ((21761/50000) : ℚ) by rfl, show (Scalars.Block502.entry 11).upper = ((5113/10000) : ℚ) by rfl, show (Scalars.Block502.entry 11).left = ((97936273/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 11).right = ((49968497/50000000) : ℚ) by rfl, show min ((97936273/100000000) : ℚ) ((49968497/50000000) : ℚ) = ((97936273/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(33153947691/31700000000)), (1,(33153947691/31700000000)), (2,(33153947691/31700000000)), (3,(33153947691/31700000000)), (4,(33153947691/31700000000)), (5,(33153947691/31700000000)), (6,(33153947691/31700000000)), (7,(33153947691/31700000000)), (105,(49968497/50000000)), (113,(49968497/50000000)), (121,-2), (127,-2)], (169516134544083/317000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((33153947691/31700000000) : ℚ) : ℝ)*P.X 0+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 0+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 1+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 1+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 2+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 2+((((33153947691/31700000000) : ℚ) : ℝ)*P.X 3+((((33153947691/31700000000) : ℚ) : ℝ)*P.Y 3+((((49968497/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((49968497/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((169516134544083/317000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-103/12500),(2169/50000)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(21761/50000),(5113/10000)⟩)
    (Frame.Block009.phase0 H prior) (Frame.Block009.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad0 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (291329/100000) (49713/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true true (Scalars.Block502.entry 11) (Scalars.Block502.checked 11) angles (291329/100000) (49713/12500) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 11).lower = ((21761/50000) : ℚ) by rfl, show (Scalars.Block502.entry 11).upper = ((5113/10000) : ℚ) by rfl, show (Scalars.Block502.entry 11).left = ((97936273/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 11).right = ((49968497/50000000) : ℚ) by rfl, show max ((97936273/100000000) : ℚ) ((49968497/50000000) : ℚ) = ((49968497/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(2,(4494867757289/509000000000)), (3,(4494867757289/509000000000)), (29,-2), (107,(3617659/12500000)), (109,(3617659/12500000))], (21004517029811497/25450000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4494867757289/509000000000) : ℚ) : ℝ)*P.X 1+((((4494867757289/509000000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2+((((3617659/12500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((3617659/12500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))≤(((21004517029811497/25450000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 1 1 (by decide) ⟨(4029/50000),(378/3125)⟩ ⟨(20417/100000),(24279/100000)⟩ (some ⟨(4673/50000),(3609/25000)⟩)
    (Frame.Block009.phase2 H prior) (Frame.Block009.phase4 H prior) (prior ⟨48,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad2 H prior
  have radRight := Frame.Block009.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 1 2∈Set.Icc (302237/100000) (97831/20000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 2 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 1 1 (by decide) false false (Scalars.Block503.entry 0) (Scalars.Block503.checked 0) angles (302237/100000) (97831/20000) rad
  rw [show Contraction.Diameter.finish 1 1 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (1 : Fin 8) = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (1 : Fin 8).val = 2 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block503.entry 0).lower = ((4673/50000) : ℚ) by rfl, show (Scalars.Block503.entry 0).upper = ((3609/25000) : ℚ) by rfl, show (Scalars.Block503.entry 0).left = ((3617659/12500000) : ℚ) by rfl, show (Scalars.Block503.entry 0).right = ((43813269/100000000) : ℚ) by rfl, show min ((3617659/12500000) : ℚ) ((43813269/100000000) : ℚ) = ((3617659/12500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(376931887851/42280000000)), (5,(376931887851/42280000000)), (31,-2), (109,(33178247/100000000)), (111,(33178247/100000000))], (811534354543203/845600000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((376931887851/42280000000) : ℚ) : ℝ)*P.X 2+((((376931887851/42280000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((33178247/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((33178247/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))))≤(((811534354543203/845600000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 1 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(34011/100000),(943/2500)⟩ (some ⟨(2153/20000),(14993/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad6 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 3∈Set.Icc (30893/10000) (12843/3125) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 1 (by decide) false false (Scalars.Block503.entry 1) (Scalars.Block503.checked 1) angles (30893/10000) (12843/3125) rad
  rw [show Contraction.Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block503.entry 1).lower = ((2153/20000) : ℚ) by rfl, show (Scalars.Block503.entry 1).upper = ((14993/100000) : ℚ) by rfl, show (Scalars.Block503.entry 1).left = ((33178247/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 1).right = ((22689727/50000000) : ℚ) by rfl, show min ((33178247/100000000) : ℚ) ((22689727/50000000) : ℚ) = ((33178247/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(-357628121383/305950000000)), (5,(-357628121383/305950000000)), (6,(-357628121383/305950000000)), (7,(-357628121383/305950000000)), (8,(-357628121383/305950000000)), (9,(-357628121383/305950000000)), (10,(-357628121383/305950000000)), (11,(-357628121383/305950000000)), (109,(97633301/100000000)), (117,(97633301/100000000)), (123,-2), (131,-2)], (-20362987603426637/30595000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 2+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 2+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 3+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 3+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 4+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 4+((((-357628121383/305950000000) : ℚ) : ℝ)*P.X 5+((((-357628121383/305950000000) : ℚ) : ℝ)*P.Y 5+((((97633301/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((97633301/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-20362987603426637/30595000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(2541/5000),(56939/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (153257/50000) (406701/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true false (Scalars.Block503.entry 2) (Scalars.Block503.checked 2) angles (153257/50000) (406701/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 2).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 2).upper = ((56939/100000) : ℚ) by rfl, show (Scalars.Block503.entry 2).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 2).right = ((97633301/100000000) : ℚ) by rfl, show min ((4998341/5000000) : ℚ) ((97633301/100000000) : ℚ) = ((97633301/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(4,(-949044510819/611900000000)), (5,(-949044510819/611900000000)), (6,(-949044510819/611900000000)), (7,(-949044510819/611900000000)), (8,(-949044510819/611900000000)), (9,(-949044510819/611900000000)), (10,(-949044510819/611900000000)), (11,(-949044510819/611900000000)), (109,(4998341/5000000)), (117,(4998341/5000000)), (123,-2), (131,-2)], (-2411522101991079/3059500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 2+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 2+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 3+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 3+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 4+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 4+((((-949044510819/611900000000) : ℚ) : ℝ)*P.X 5+((((-949044510819/611900000000) : ℚ) : ℝ)*P.Y 5+((((4998341/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((4998341/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-2411522101991079/3059500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(20417/100000),(24279/100000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(2541/5000),(56939/100000)⟩)
    (Frame.Block009.phase4 H prior) (Frame.Block009.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad4 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (153257/50000) (406701/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true true (Scalars.Block503.entry 2) (Scalars.Block503.checked 2) angles (153257/50000) (406701/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 2).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 2).upper = ((56939/100000) : ℚ) by rfl, show (Scalars.Block503.entry 2).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 2).right = ((97633301/100000000) : ℚ) by rfl, show max ((4998341/5000000) : ℚ) ((97633301/100000000) : ℚ) = ((4998341/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(15436748341/1661328125)), (7,(15436748341/1661328125)), (33,-2), (111,(16460143/50000000)), (113,(16460143/50000000))], (82416799392599/83066406250000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((15436748341/1661328125) : ℚ) : ℝ)*P.X 3+((((15436748341/1661328125) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((16460143/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((16460143/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((82416799392599/83066406250000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(5339/50000),(14931/100000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (10052/3125) (107867/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false false (Scalars.Block503.entry 3) (Scalars.Block503.checked 3) angles (10052/3125) (107867/25000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block503.entry 3).lower = ((5339/50000) : ℚ) by rfl, show (Scalars.Block503.entry 3).upper = ((14931/100000) : ℚ) by rfl, show (Scalars.Block503.entry 3).left = ((16460143/50000000) : ℚ) by rfl, show (Scalars.Block503.entry 3).right = ((226029/500000) : ℚ) by rfl, show min ((16460143/50000000) : ℚ) ((226029/500000) : ℚ) = ((16460143/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(662600769319/53162500000)), (7,(662600769319/53162500000)), (33,-2), (111,(226029/500000)), (113,(226029/500000))], (9893292086701989/5316250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((662600769319/53162500000) : ℚ) : ℝ)*P.X 3+((((662600769319/53162500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((226029/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((226029/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((9893292086701989/5316250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(5913/12500),(50981/100000)⟩ (some ⟨(5339/50000),(14931/100000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (10052/3125) (107867/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block503.entry 3) (Scalars.Block503.checked 3) angles (10052/3125) (107867/25000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block503.entry 3).lower = ((5339/50000) : ℚ) by rfl, show (Scalars.Block503.entry 3).upper = ((14931/100000) : ℚ) by rfl, show (Scalars.Block503.entry 3).left = ((16460143/50000000) : ℚ) by rfl, show (Scalars.Block503.entry 3).right = ((226029/500000) : ℚ) by rfl, show max ((16460143/50000000) : ℚ) ((226029/500000) : ℚ) = ((226029/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(-348611261933/293750000000)), (7,(-348611261933/293750000000)), (8,(-348611261933/293750000000)), (9,(-348611261933/293750000000)), (10,(-348611261933/293750000000)), (11,(-348611261933/293750000000)), (12,(-348611261933/293750000000)), (13,(-348611261933/293750000000)), (111,(48898107/50000000)), (119,(48898107/50000000)), (125,-2), (133,-2)], (-3952903099058287/5875000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 3+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 3+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 4+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 4+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 5+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 5+((((-348611261933/293750000000) : ℚ) : ℝ)*P.X 6+((((-348611261933/293750000000) : ℚ) : ℝ)*P.Y 6+((((48898107/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((48898107/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-3952903099058287/5875000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(2541/5000),(11339/20000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (321211/100000) (431147/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true false (Scalars.Block503.entry 4) (Scalars.Block503.checked 4) angles (321211/100000) (431147/100000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 4).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 4).upper = ((11339/20000) : ℚ) by rfl, show (Scalars.Block503.entry 4).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 4).right = ((48898107/50000000) : ℚ) by rfl, show min ((4998341/5000000) : ℚ) ((48898107/50000000) : ℚ) = ((48898107/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(6,(-467925132541/293750000000)), (7,(-467925132541/293750000000)), (8,(-467925132541/293750000000)), (9,(-467925132541/293750000000)), (10,(-467925132541/293750000000)), (11,(-467925132541/293750000000)), (12,(-467925132541/293750000000)), (13,(-467925132541/293750000000)), (111,(4998341/5000000)), (119,(4998341/5000000)), (125,-2), (133,-2)], (-1188997761786681/1468750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 3+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 3+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 4+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 4+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 5+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 5+((((-467925132541/293750000000) : ℚ) : ℝ)*P.X 6+((((-467925132541/293750000000) : ℚ) : ℝ)*P.Y 6+((((4998341/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((4998341/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-1188997761786681/1468750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(34011/100000),(943/2500)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(2541/5000),(11339/20000)⟩)
    (Frame.Block009.phase6 H prior) (Frame.Block009.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad6 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (321211/100000) (431147/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true true (Scalars.Block503.entry 4) (Scalars.Block503.checked 4) angles (321211/100000) (431147/100000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 4).lower = ((2541/5000) : ℚ) by rfl, show (Scalars.Block503.entry 4).upper = ((11339/20000) : ℚ) by rfl, show (Scalars.Block503.entry 4).left = ((4998341/5000000) : ℚ) by rfl, show (Scalars.Block503.entry 4).right = ((48898107/50000000) : ℚ) by rfl, show max ((4998341/5000000) : ℚ) ((48898107/50000000) : ℚ) = ((4998341/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(8,(1891507930679/202700000000)), (9,(1891507930679/202700000000)), (35,-2), (113,(33752573/100000000)), (115,(33752573/100000000))], (20729035412311161/20270000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1891507930679/202700000000) : ℚ) : ℝ)*P.X 4+((((1891507930679/202700000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((33752573/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((33752573/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((20729035412311161/20270000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(5913/12500),(50981/100000)⟩ ⟨(60849/100000),(3219/5000)⟩ (some ⟨(10959/100000),(15013/100000)⟩)
    (Frame.Block009.phase8 H prior) (Frame.Block009.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad8 H prior
  have radRight := Frame.Block009.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (323809/100000) (435759/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false false (Scalars.Block503.entry 5) (Scalars.Block503.checked 5) angles (323809/100000) (435759/100000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block503.entry 5).lower = ((10959/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).upper = ((15013/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).left = ((33752573/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 5).right = ((9087087/20000000) : ℚ) by rfl, show min ((33752573/100000000) : ℚ) ((9087087/20000000) : ℚ) = ((33752573/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(8,(2545456131129/202700000000)), (9,(2545456131129/202700000000)), (35,-2), (113,(9087087/20000000)), (115,(9087087/20000000))], (38214932896639677/20270000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((2545456131129/202700000000) : ℚ) : ℝ)*P.X 4+((((2545456131129/202700000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((9087087/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((9087087/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((38214932896639677/20270000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(5913/12500),(50981/100000)⟩ ⟨(60849/100000),(3219/5000)⟩ (some ⟨(10959/100000),(15013/100000)⟩)
    (Frame.Block009.phase8 H prior) (Frame.Block009.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad8 H prior
  have radRight := Frame.Block009.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (323809/100000) (435759/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block503.entry 5) (Scalars.Block503.checked 5) angles (323809/100000) (435759/100000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block503.entry 5).lower = ((10959/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).upper = ((15013/100000) : ℚ) by rfl, show (Scalars.Block503.entry 5).left = ((33752573/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 5).right = ((9087087/20000000) : ℚ) by rfl, show max ((33752573/100000000) : ℚ) ((9087087/20000000) : ℚ) = ((9087087/20000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(10,(372240320907/40120000000)), (11,(372240320907/40120000000)), (37,-2), (115,(8467709/25000000)), (117,(8467709/25000000))], (240839487626829/236000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((372240320907/40120000000) : ℚ) : ℝ)*P.X 5+((((372240320907/40120000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((8467709/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((8467709/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((240839487626829/236000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60849/100000),(3219/5000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(10999/100000),(15011/100000)⟩)
    (Frame.Block009.phase10 H prior) (Frame.Block009.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad10 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (64407/20000) (108213/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false false (Scalars.Block503.entry 6) (Scalars.Block503.checked 6) angles (64407/20000) (108213/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 6).lower = ((10999/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).upper = ((15011/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).left = ((8467709/25000000) : ℚ) by rfl, show (Scalars.Block503.entry 6).right = ((22714919/50000000) : ℚ) by rfl, show min ((8467709/25000000) : ℚ) ((22714919/50000000) : ℚ) = ((8467709/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(10,(625417141713/50150000000)), (11,(625417141713/50150000000)), (37,-2), (115,(22714919/50000000)), (117,(22714919/50000000))], (552243336132579/295000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((625417141713/50150000000) : ℚ) : ℝ)*P.X 5+((((625417141713/50150000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((22714919/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((22714919/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((552243336132579/295000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60849/100000),(3219/5000)⟩ ⟨(9291/12500),(38969/50000)⟩ (some ⟨(10999/100000),(15011/100000)⟩)
    (Frame.Block009.phase10 H prior) (Frame.Block009.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad10 H prior
  have radRight := Frame.Block009.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (64407/20000) (108213/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block503.entry 6) (Scalars.Block503.checked 6) angles (64407/20000) (108213/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block503.entry 6).lower = ((10999/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).upper = ((15011/100000) : ℚ) by rfl, show (Scalars.Block503.entry 6).left = ((8467709/25000000) : ℚ) by rfl, show (Scalars.Block503.entry 6).right = ((22714919/50000000) : ℚ) by rfl, show max ((8467709/25000000) : ℚ) ((22714919/50000000) : ℚ) = ((22714919/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(12,(26090459089/2834000000)), (13,(26090459089/2834000000)), (39,-2), (117,(32988507/100000000)), (119,(32988507/100000000))], (279194002711389/283400000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((26090459089/2834000000) : ℚ) : ℝ)*P.X 6+((((26090459089/2834000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((32988507/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((32988507/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((279194002711389/283400000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(9291/12500),(38969/50000)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(10701/100000),(1869/12500)⟩)
    (Frame.Block009.phase12 H prior) (Frame.Block009.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad12 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (63759/20000) (53359/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false false (Scalars.Block503.entry 7) (Scalars.Block503.checked 7) angles (63759/20000) (53359/12500) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 7).lower = ((10701/100000) : ℚ) by rfl, show (Scalars.Block503.entry 7).upper = ((1869/12500) : ℚ) by rfl, show (Scalars.Block503.entry 7).left = ((32988507/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 7).right = ((45264637/100000000) : ℚ) by rfl, show min ((32988507/100000000) : ℚ) ((45264637/100000000) : ℚ) = ((32988507/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(12,(65504202067/5313750000)), (13,(65504202067/5313750000)), (39,-2), (117,(45264637/100000000)), (119,(45264637/100000000))], (40809117887741/22140625000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65504202067/5313750000) : ℚ) : ℝ)*P.X 6+((((65504202067/5313750000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((45264637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((45264637/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((40809117887741/22140625000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(9291/12500),(38969/50000)⟩ ⟨(87639/100000),(91277/100000)⟩ (some ⟨(10701/100000),(1869/12500)⟩)
    (Frame.Block009.phase12 H prior) (Frame.Block009.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block503.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block009.rad12 H prior
  have radRight := Frame.Block009.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (63759/20000) (53359/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block503.entry 7) (Scalars.Block503.checked 7) angles (63759/20000) (53359/12500) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block503.entry 7).lower = ((10701/100000) : ℚ) by rfl, show (Scalars.Block503.entry 7).upper = ((1869/12500) : ℚ) by rfl, show (Scalars.Block503.entry 7).left = ((32988507/100000000) : ℚ) by rfl, show (Scalars.Block503.entry 7).right = ((45264637/100000000) : ℚ) by rfl, show max ((32988507/100000000) : ℚ) ((45264637/100000000) : ℚ) = ((45264637/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(646879/12500000)), (42,(19973201/20000000)), (105,(-258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-62831853/10000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((646879/12500000) : ℚ) : ℝ)*(point H (.site 0)).1+((((19973201/20000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((-62831853/10000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 0))*(Contraction.Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (-103/12500) (2169/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 10) (H:=H) (.inner 0) (Scalars.Block700.checked 10) (by rw [show (Scalars.Block700.entry 10).cert.lower = ((-103/12500) : ℚ) by rfl, show (Scalars.Block700.entry 10).cert.upper = ((2169/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 10).x = ((646879/12500000) : ℚ) by rfl, show (Scalars.Block700.entry 10).y = ((19973201/20000000) : ℚ) by rfl, show (Scalars.Block700.entry 10).intercept = ((258867286213051269694416514448879388822578843959417196488740853071252582694828721783312519749264798192625009042730351743561/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 10).slope = ((62831853/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_13 H prior, row_14 H prior, row_15 H prior, row_16 H prior, row_17 H prior, row_18 H prior, row_19 H prior, row_20 H prior, row_21 H prior, row_22 H prior, row_23 H prior, row_24 H prior, row_25 H prior, row_26 H prior, row_27 H prior, row_28 H prior, row_29 H prior, row_30 H prior, row_43 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block131
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block132
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block061.entry ++
  (List.finRange 12).map Scalars.Block062.entry ++
  (List.finRange 12).map Scalars.Block065.entry ++
  (List.finRange 12).map Scalars.Block066.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block061.checked j
  · rw [← hj]; exact Scalars.Block062.checked j
  · rw [← hj]; exact Scalars.Block065.checked j
  · rw [← hj]; exact Scalars.Block066.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(43,(37681281/100000000)), (44,(-46314471/50000000)), (106,(-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (156,(628318531/100000000))], (1/3125000)⟩,
  ⟨#[(45,(48296291/50000000)), (46,(-1617619/6250000)), (107,(-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(490202519/100000000))], (1/3125000)⟩,
  ⟨#[(45,(-24247197/50000000)), (46,(87454523/100000000)), (107,(2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(-155817399/25000000))], (1/3125000)⟩,
  ⟨#[(45,(34446583/50000000)), (46,(-7248263/10000000)), (107,(-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(623269597/100000000))], (1/3125000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨333, r"00C1&0RRHc1q1?EG(,pn0su2Z?;;8Y*lRld:vNT/:Hy;h&rk.9&ia5k@l(Q^&w6&8Ip.E=J!flO?Uj[MKSluL+l]B+0CIY=m--~jL-_OvZh#g*?!+]W&Y!#9&(@L&oxJ]n:Hy~VzeWJ$Tn*+E0CIx1r~]D?g+LsP/Sl$N0m#Y#r~]Lf#XuaCE5,oi-+-cID;;ju#ne:#w.C$1Kpdj2DgfmKR!^2ia,yIP1C?BkKpe2BDgfoBUN8qPRq8r*:YYb,OGjI,s&!TRx,bVPx*W~w0OciaQ~_Jw0ALPY"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(43,(37681281/100000000)), (44,(-46314471/50000000)), (106,(-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (156,(628318531/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((37681281/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((-46314471/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((-37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1))+(((628318531/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 1))*(Contraction.Ray.phase H (.inner 1))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase1 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 1))∈Set.Icc (177/20000) (6149/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 11) (H:=H) (.inner 1) (Scalars.Block700.checked 11) (by rw [show (Scalars.Block700.entry 11).cert.lower = ((177/20000) : ℚ) by rfl, show (Scalars.Block700.entry 11).cert.upper = ((6149/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 1) : Ray).knot = (.witness (.outer 0)) by decide] at h
  rw [show (Scalars.Block700.entry 11).x = ((37681281/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).y = ((-46314471/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).intercept = ((37729792466832672642055947715657610971847852112714280107926583795539646679254567601384505702580644530061847864618360201947/97656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 11).slope = ((-628318531/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(48296291/50000000)), (46,(-1617619/6250000)), (107,(-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(490202519/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((490202519/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 0) (H:=H) (.inner 2) (Scalars.Block701.checked 0) (by rw [show (Scalars.Block701.entry 0).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 0).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 0).x = ((48296291/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 0).y = ((-1617619/6250000) : ℚ) by rfl, show (Scalars.Block701.entry 0).intercept = ((54664562917110676372032959282288170698209812435128692302222651496379286529585364249000051330473208576315121183021098117407/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 0).slope = ((-490202519/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(-24247197/50000000)), (46,(87454523/100000000)), (107,(2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(-155817399/25000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-24247197/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((87454523/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((-155817399/25000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 1) (H:=H) (.inner 2) (Scalars.Block701.checked 1) (by rw [show (Scalars.Block701.entry 1).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 1).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 1).x = ((-24247197/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).y = ((87454523/100000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).intercept = ((-2507756159327113287152622942872509530342667414592380701766853012308100206693362954224467169030504387501164757630787511262593/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 1).slope = ((155817399/25000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(45,(34446583/50000000)), (46,(-7248263/10000000)), (107,(-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(623269597/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((34446583/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-7248263/10000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((623269597/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (4029/50000) (378/3125) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 2) (H:=H) (.inner 2) (Scalars.Block701.checked 2) (by rw [show (Scalars.Block701.entry 2).cert.lower = ((4029/50000) : ℚ) by rfl, show (Scalars.Block701.entry 2).cert.upper = ((378/3125) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block701.entry 2).x = ((34446583/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).y = ((-7248263/10000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).intercept = ((5895205572475958261175973348238296141160417835305453558329416811443554544873309428932503663822778865368826224152769263311/7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 2).slope = ((-623269597/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_5 H prior, row_12 H prior, row_13 H prior, row_15 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block132
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block133
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block062.entry ++
  (List.finRange 12).map Scalars.Block063.entry ++
  (List.finRange 12).map Scalars.Block067.entry ++
  (List.finRange 12).map Scalars.Block068.entry ++
  (List.finRange 12).map Scalars.Block069.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block062.checked j
  · rw [← hj]; exact Scalars.Block063.checked j
  · rw [← hj]; exact Scalars.Block067.checked j
  · rw [← hj]; exact Scalars.Block068.checked j
  · rw [← hj]; exact Scalars.Block069.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨353, r"00C1&0RRHw1@cBIGermo0su5Lb%6j,(B?S.s-MsLfH^A1T7WpxZqxzI?1NUUo:!=B?U8HC:8&l?ODWk_?60/E=3GYKAP!SqwE%Or]ip+-.OM(+2O%l^@5EHjp3ke)=Okw*uXPrl4kgs;F%Z6B7lZJ3od?S!2O_s0fH=gZQ(qeKRN2P8yk2pqY+Y5U4ka3N$YXS1UN6z)QXmdhlNA7R9Gs]F0ObWhPzNb0%78ghSX2SZa;+p.zIEdOvz:abJLgWTy31F2$%XmZ0mPI6X7uiivhsfqmk^JR9K5IlfI0a.Q~_Hi0ALPc"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block133
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block134
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block063.entry ++
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block069.entry ++
  (List.finRange 12).map Scalars.Block070.entry ++
  (List.finRange 12).map Scalars.Block071.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block063.checked j
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block069.checked j
  · rw [← hj]; exact Scalars.Block070.checked j
  · rw [← hj]; exact Scalars.Block071.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(61,(-4330127/5000000)), (62,(-49999999/100000000)), (115,(-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(98901507/100000000))], (1/3125000)⟩,
  ⟨#[(61,(-35355339/50000000)), (62,(-35355339/50000000)), (115,(-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(-65062031/100000000))], (1/3125000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨341, r"00C1&0s#Wm1@cBIB~%Cp0su5LS%ClmMU_L4bV*xhb*-SK/#q@Hf0zT)[1*Bp2dl3)fIYhq%mMCNcIf]YKjwfFs14q@1wbDCp(+6MJrPg[0qDwrzK+WbE9~sD@oL3qS,Y?c0DFCs.?c5df6e[$))%9^4]wMApbuD_!vK0hB(bx;V^u*&]v5k2=Lp4gtglyuJuwgm0qM$spbt.~lAsT0)fE7G9-~PX//89@&d*CMdpz[#ox4kC2e-[aU/L4FH;ZmcOWEQ)T0]Zsdg7oD1J])RKpw!TDggE+EHDSM1I0@"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-4330127/5000000)), (62,(-49999999/100000000)), (115,(-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(98901507/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((-1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((98901507/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 10))*(Contraction.Ray.phase H (.inner 10))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase10 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 10))∈Set.Icc (60849/100000) (3219/5000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 3) (H:=H) (.inner 10) (Scalars.Block701.checked 3) (by rw [show (Scalars.Block701.entry 3).cert.lower = ((60849/100000) : ℚ) by rfl, show (Scalars.Block701.entry 3).cert.upper = ((3219/5000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  rw [show (Scalars.Block701.entry 3).x = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).y = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).intercept = ((1241671609603147889952091193740863809558444192546984397951578304834534376861576920169428748570498293954378115777391541454611/781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 3).slope = ((-98901507/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-35355339/50000000)), (62,(-35355339/50000000)), (115,(-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (174,(-65062031/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((-1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((-65062031/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 10))*(Contraction.Ray.phase H (.inner 10))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase10 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 10))∈Set.Icc (60849/100000) (3219/5000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 4) (H:=H) (.inner 10) (Scalars.Block701.checked 4) (by rw [show (Scalars.Block701.entry 4).cert.lower = ((60849/100000) : ℚ) by rfl, show (Scalars.Block701.entry 4).cert.upper = ((3219/5000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 10) : Ray).knot = (.site 5) by decide] at h
  rw [show (Scalars.Block701.entry 4).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).intercept = ((1197456715637896937191090780340076285069114936789309607794191064066585978745169462580552121999703184274354643724908047849699/2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 4).slope = ((65062031/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_7 H prior, row_9 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block134
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block135
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block064.entry ++
  (List.finRange 12).map Scalars.Block071.entry ++
  (List.finRange 12).map Scalars.Block072.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block064.checked j
  · rw [← hj]; exact Scalars.Block071.checked j
  · rw [← hj]; exact Scalars.Block072.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(71,(6175559/20000000)), (72,(19022683/20000000)), (120,(59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (184,(-62831853/10000000))], (1/3125000)⟩,
  ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩,
  ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩,
  ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩,
  ⟨#[(105,-1), (264,1), (276,-2)], 0⟩,
  ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨323, r"0RdA(0]]ZU2nGcNG&39u0]~MqlL260UgIYed6vqx[Ehgc;lFca5C:~zWdL?uCQt[)D.c4RNiEe+b;[cQm)UTucPEsWZ!U8H41ta@0ovhwKpoM9)B)XDj,U;dzI6b1JF@SQ1G_.,,dx_qETAIr0*C=HIENYuA.i+yLWoHS3Lw%_gsdH5&~9=KT;3qS4&f?Z0Pk!dU/H_o$65?pAnG6x(+C8!zcYYKOZzwk3TdK%Rf-T,0o*:3DNlqDZ&@E#ydV!ly/9)hSwZ~[-.#3fKrQGTLK2R/n3jNe:%si+uLuF@7GM@dmPtYa3Mjh8=O02p20AZ8v30[-82Umg1=1tff&c+vS_o,kBB)f323WEd0J"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(71,(6175559/20000000)), (72,(19022683/20000000)), (120,(59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (184,(-62831853/10000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((6175559/20000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+((((19022683/20000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2+((((59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15))+(((-62831853/10000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 15))*(Contraction.Ray.phase H (.inner 15))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block009.phase15 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 15))∈Set.Icc (23751/25000) (98137/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 5) (H:=H) (.inner 15) (Scalars.Block701.checked 5) (by rw [show (Scalars.Block701.entry 5).cert.lower = ((23751/25000) : ℚ) by rfl, show (Scalars.Block701.entry 5).cert.upper = ((98137/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 15) : Ray).knot = (.witness (.outer 7)) by decide] at h
  rw [show (Scalars.Block701.entry 5).x = ((6175559/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).y = ((19022683/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).intercept = ((-59692773521870635556779307656037063492762053654349146037737611355028192816124409769334708204426793253491865884025232781087727/10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 5).slope = ((62831853/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((548537/200000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-39419/12500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 8) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((14419/12500) : ℚ) : ℝ)+(((548537/200000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((21207/4000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-3082217/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 16) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((1082217/1000000) : ℚ) : ℝ)+(((21207/4000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-47058/15625) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 24) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-736859/250000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 32) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((494351/50000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-1439299/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 40) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((439299/500000) : ℚ) : ℝ)+(((494351/50000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-5221809/14000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 33 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-2589271/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-510717/1400000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 35 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t2 H]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-5721809/14000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 33 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-2839271/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-560717/1400000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 35 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block009.t14 H]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(105,-1), (264,1), (276,-2)], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer))+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 9))≤((0 : ℚ) : ℝ)
  push_cast
  have h := radial_triangle (point H (.site 9)) (point H (.site 0))
  have dist := scaled_chord H 9 0
  dsimp only [halfLength] at dist
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 9 0] at dist
  have lA := ray_length H (.outer)
  dsimp only [Contraction.Ray.knot] at lA
  have lB := ray_length H (.inner 0)
  rw [show ((.inner 0) : Ray).knot = .site 0 by decide] at lB
  linarith only [h,dist,lA,lB]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩ := by
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 8+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 9))))≤(((3/2) : ℚ) : ℝ)
  push_cast
  have h := ((DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).2 mark).spokes
  simp only [Fin.sum_univ_five] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 0 = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 2 = (8 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 3 = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 4 = (9 : Fin 10) by decide] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked ⟨row_16 H prior, row_19 H, row_20 H, row_21 H, row_22 H, row_23 H, row_24 H, row_25 H, row_26 H, row_27 H, row_28 H, row_29 H, row_40 H, row_46 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block135
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block136
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨945, r"0RdA(0]]oH2nPlPL[575aR60AHvw:Wo+;wHzPumTeRx0*cpgXF4WrTI*O1~jPn$7vWnUEOfISVp022D_.A~5Oq-fco=*GB;38yY.CLkv[YP[q5TCTKRItL&oeRx05[tX1sp!zzFq.pWVQsl0ow/4jX0Ft&gkK1j1IG&I6fSSPFjr0yKvjH%GY/-r]h$2/3v2wTx34#@3hY^S5E7)_$KqREPbm4jio]#$jF(dZdQvoyq):,Ht2m]dD00A$rKUP6t08Oy!IUANWi3I3=Be3c)7fpQ+C!7S-1CSFC1G5KVQKkZ8NBY.;PzgF7-3Ob*0%$-Z1i%Q8L&(M;Rs24Wa1&NtKukbRf*6Djm.b#XU/VaxT!2gg,w&dJYjaQp0tXlK(UeRqOM.@LYYVQph!~CnAUkjgL-)Zs1n:fgd8PtqhX8dTXf;.L1dx]nJ9B$bAYu?365y@Jt_?1TfSS@m0%8Uu0P7%fz)1jfyNNTjGUBZYohg8tuuhUQp[:Dq$3pY2I0:v8KqeqNfRRNxA?^A/KqMew0WgAXfr9_qj9GFha1&fMfK0(S3H?aP0AR31*bU,lC[60^K$@4JAr,(#fB/w6CQ$+tfJva]0U,ie1k5RF/,jznT%p8OfSZBb0%8Jl)v:XzAy.F^2eC3a0F"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block136
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block137
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨276, r"0RdA(1ONh*2nPlQMI]?xasWp&!.SG78/;pZ3$Qm%+rGRYFG&5ijSx[4qtNm(-PyWcaJzt/bVuvN-YAJt1:yoP/su34A4XB/7)u3yfSmz.3B(6-oIrPQd^[ut$se_eD:$efmMX$nbVY[,5FO3_]BYnW[tX0O0%+*I%N2Gqb*O0/U/pM(0Vsf$4z#X#q+*Bc(7D#32U.W*+2]n~)%D:1hzVW.!XOgAWOyD&05vR"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block009.before Frame.Block009.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block009.cols Frame.Block009.before Frame.Block009.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block009.cols Frame.Block009.before Frame.Block009.other
    sectors itemsPayload manualRows prior (Frame.Block009.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block137
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block138
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(65,(-1617619/6250000)), (66,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(69,(48296291/50000000)), (70,(-1617619/6250000)), (89,(-48296291/50000000)), (90,(1617619/6250000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(4330127/5000000)), (89,(49999999/100000000)), (90,(-4330127/5000000))], 1⟩,
  ⟨#[(41,(-48296291/50000000)), (42,(-1617619/6250000)), (43,(48296291/50000000)), (44,(1617619/6250000))], 1⟩,
  ⟨#[(45,(49999999/100000000)), (46,(-4330127/5000000)), (47,(-49999999/100000000)), (48,(4330127/5000000))], 1⟩,
  ⟨#[(45,(35355339/50000000)), (46,(-35355339/50000000)), (47,(-35355339/50000000)), (48,(35355339/50000000))], 1⟩,
  ⟨#[(49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000)), (52,(49999999/100000000))], 1⟩,
  ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (53,(-35355339/50000000)), (54,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (61,(4330127/5000000)), (62,(-49999999/100000000))], 1⟩,
  ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (69,(49999999/100000000)), (70,(4330127/5000000))], 1⟩,
  ⟨#[(69,(-35355339/50000000)), (70,(-35355339/50000000)), (71,(35355339/50000000)), (72,(35355339/50000000))], 1⟩,
  ⟨#[(41,(-4330127/5000000)), (42,(49999999/100000000)), (71,(4330127/5000000)), (72,(-49999999/100000000))], 1⟩,
  ⟨#[(27,-2), (42,(99999999/100000000)), (70,(-99999999/100000000))], 0⟩,
  ⟨#[(35,-2), (57,(-1617619/6250000)), (58,(48296291/50000000)), (61,(1617619/6250000)), (62,(-48296291/50000000))], 0⟩,
  ⟨#[(37,-2), (61,(-48296291/50000000)), (62,(1617619/6250000)), (65,(48296291/50000000)), (66,(-1617619/6250000))], 0⟩,
  ⟨#[(39,-2), (65,(-4330127/5000000)), (66,(-49999999/100000000)), (69,(4330127/5000000)), (70,(49999999/100000000))], 0⟩,
  ⟨#[(43,(-4330127/5000000)), (44,(49999999/100000000)), (103,(4330127/5000000)), (104,(-49999999/100000000))], 1⟩,
  ⟨#[(0,(626527635561/88506250000)), (1,(626527635561/88506250000)), (2,(626527635561/88506250000)), (3,(626527635561/88506250000)), (4,(208842545187/35402500000)), (5,(208842545187/35402500000)), (6,(208842545187/44253125000)), (7,(208842545187/44253125000)), (8,(626527635561/177012500000)), (9,(626527635561/177012500000)), (10,(208842545187/88506250000)), (11,(208842545187/88506250000)), (12,(208842545187/177012500000)), (13,(208842545187/177012500000)), (41,(-1617619/6250000)), (42,(48296291/50000000)), (105,(331959/50000000))], (64547597632981651/17701250000000000)⟩,
  ⟨#[(16,(1448953/125000)), (108,-1)], (-111651/62500)⟩,
  ⟨#[(0,(5111295093/2975000000)), (1,(5111295093/2975000000)), (2,(5111295093/2975000000)), (3,(-15333885279/1487500000)), (4,(-5111295093/595000000)), (5,(-5111295093/595000000)), (6,(-5111295093/743750000)), (7,(-5111295093/743750000)), (8,(-15333885279/2975000000)), (9,(-15333885279/2975000000)), (10,(-5111295093/1487500000)), (11,(-5111295093/1487500000)), (12,(-5111295093/2975000000)), (13,(-5111295093/2975000000)), (47,(49999999/100000000)), (48,(-4330127/5000000)), (108,(867293/2000000))], (-292872073733807/74375000000000)⟩,
  ⟨#[(0,(5728909257/2975000000)), (1,(5728909257/2975000000)), (2,(5728909257/2975000000)), (3,(-17186727771/1487500000)), (4,(-5728909257/595000000)), (5,(-5728909257/595000000)), (6,(-5728909257/743750000)), (7,(-5728909257/743750000)), (8,(-17186727771/2975000000)), (9,(-17186727771/2975000000)), (10,(-5728909257/1487500000)), (11,(-5728909257/1487500000)), (12,(-5728909257/2975000000)), (13,(-5728909257/2975000000)), (47,(35355339/50000000)), (48,(-35355339/50000000)), (108,(18565289/100000000))], (-328260747716843/74375000000000)⟩,
  ⟨#[(4,(25578053/1000000)), (17,(328389/25000)), (109,-1)], (246127/500000)⟩,
  ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (109,-1)], (23321/200000)⟩,
  ⟨#[(3,(18441111/1000000)), (16,(17634909/1000000)), (109,-1)], (139209/500000)⟩,
  ⟨#[(17,(21207/4000)), (110,-1)], (-2082217/1000000)⟩,
  ⟨#[(17,(3550983/500000)), (110,-1)], (-31433/15625)⟩,
  ⟨#[(0,(29089160647/52412500000)), (1,(29089160647/52412500000)), (2,(29089160647/52412500000)), (3,(29089160647/52412500000)), (4,(29089160647/26206250000)), (5,(-29089160647/10482500000)), (6,(-29089160647/13103125000)), (7,(-29089160647/13103125000)), (8,(-87267481941/52412500000)), (9,(-87267481941/52412500000)), (10,(-29089160647/26206250000)), (11,(-29089160647/26206250000)), (12,(-29089160647/52412500000)), (13,(-29089160647/52412500000)), (51,(49999999/100000000)), (52,(-4330127/5000000)), (110,(93539219/100000000))], (-4201433062528151/5241250000000000)⟩,
  ⟨#[(0,(171795175561/167720000000)), (1,(171795175561/167720000000)), (2,(171795175561/167720000000)), (3,(171795175561/167720000000)), (4,(171795175561/83860000000)), (5,(-171795175561/33544000000)), (6,(-171795175561/41930000000)), (7,(-171795175561/41930000000)), (8,(-515385526683/167720000000)), (9,(-515385526683/167720000000)), (10,(-171795175561/83860000000)), (11,(-171795175561/83860000000)), (12,(-171795175561/167720000000)), (13,(-171795175561/167720000000)), (51,(35355339/50000000)), (52,(-35355339/50000000)), (110,(20299949/25000000))], (-24812887224761913/16772000000000000)⟩,
  ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (111,-1)], (37707/20000)⟩,
  ⟨#[(5,(62985577/1000000)), (17,(428973/25000)), (111,-1)], (3234813/1000000)⟩,
  ⟨#[(8,(8174997/200000)), (19,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩,
  ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(7,(8174997/200000)), (18,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩,
  ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(19,(8512043/1000000)), (114,-1)], (-486859/250000)⟩,
  ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (115,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(65864333/1000000)), (20,(26753721/1000000)), (115,-1)], (479789/125000)⟩,
  ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (115,-1)], (479789/125000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  decide +kernel

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(65,(-1617619/6250000)), (66,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 6)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 7) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(69,(48296291/50000000)), (70,(-1617619/6250000)), (89,(-48296291/50000000)), (90,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 7)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 7) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(73,(-49999999/100000000)), (74,(4330127/5000000)), (89,(49999999/100000000)), (90,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 8)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 7) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(-48296291/50000000)), (42,(-1617619/6250000)), (43,(48296291/50000000)), (44,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 0)) (point H (.witness (.outer 0))) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 0 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(45,(49999999/100000000)), (46,(-4330127/5000000)), (47,(-49999999/100000000)), (48,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(45,(35355339/50000000)), (46,(-35355339/50000000)), (47,(-35355339/50000000)), (48,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(49,(4330127/5000000)), (50,(-49999999/100000000)), (51,(-4330127/5000000)), (52,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(51,(35355339/50000000)), (52,(35355339/50000000)), (53,(-35355339/50000000)), (54,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (61,(4330127/5000000)), (62,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(67,(-49999999/100000000)), (68,(-4330127/5000000)), (69,(49999999/100000000)), (70,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(69,(-35355339/50000000)), (70,(-35355339/50000000)), (71,(35355339/50000000)), (72,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 7)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 7)) (point H (.witness (.outer 7))) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 7) 7 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(-4330127/5000000)), (42,(49999999/100000000)), (71,(4330127/5000000)), (72,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 7))) (point H (.site 0)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 7) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(27,-2), (42,(99999999/100000000)), (70,(-99999999/100000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).2))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H (0,(99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(99999999/100000000))≤1) 0 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(35,-2), (57,(-1617619/6250000)), (58,(48296291/50000000)), (61,(1617619/6250000)), (62,(-48296291/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 4 5
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(37,-2), (61,(-48296291/50000000)), (62,(1617619/6250000)), (65,(48296291/50000000)), (66,(-1617619/6250000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) 5 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(39,-2), (65,(-4330127/5000000)), (66,(-49999999/100000000)), (69,(4330127/5000000)), (70,(49999999/100000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) 6 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(43,(-4330127/5000000)), (44,(49999999/100000000)), (103,(4330127/5000000)), (104,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 0))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 9)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 9)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 9)) (point H (.witness (.outer 0))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 0) 9 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(626527635561/88506250000)), (1,(626527635561/88506250000)), (2,(626527635561/88506250000)), (3,(626527635561/88506250000)), (4,(208842545187/35402500000)), (5,(208842545187/35402500000)), (6,(208842545187/44253125000)), (7,(208842545187/44253125000)), (8,(626527635561/177012500000)), (9,(626527635561/177012500000)), (10,(208842545187/88506250000)), (11,(208842545187/88506250000)), (12,(208842545187/177012500000)), (13,(208842545187/177012500000)), (41,(-1617619/6250000)), (42,(48296291/50000000)), (105,(331959/50000000))], (64547597632981651/17701250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((626527635561/88506250000) : ℚ) : ℝ)*P.X 0+((((626527635561/88506250000) : ℚ) : ℝ)*P.Y 0+((((626527635561/88506250000) : ℚ) : ℝ)*P.X 1+((((626527635561/88506250000) : ℚ) : ℝ)*P.Y 1+((((208842545187/35402500000) : ℚ) : ℝ)*P.X 2+((((208842545187/35402500000) : ℚ) : ℝ)*P.Y 2+((((208842545187/44253125000) : ℚ) : ℝ)*P.X 3+((((208842545187/44253125000) : ℚ) : ℝ)*P.Y 3+((((626527635561/177012500000) : ℚ) : ℝ)*P.X 4+((((626527635561/177012500000) : ℚ) : ℝ)*P.Y 4+((((208842545187/88506250000) : ℚ) : ℝ)*P.X 5+((((208842545187/88506250000) : ℚ) : ℝ)*P.Y 5+((((208842545187/177012500000) : ℚ) : ℝ)*P.X 6+((((208842545187/177012500000) : ℚ) : ℝ)*P.Y 6+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+(((331959/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))))))))))))))))))≤(((64547597632981651/17701250000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (3/20000) (4061/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨16,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((16623/12500) : ℚ) : ℝ) (((7051/4000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (16623/12500)≤(Contraction.Ray.rad (P:=P) (.inner 0)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 0) (Scalars.Block072.entry 8) (Scalars.Block072.checked 8) zlow (by rw [show (Scalars.Block072.entry 8).lo = ((3/20000) : ℚ) by rfl, show (Scalars.Block072.entry 8).hi = ((4061/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 8).x = ((1617619/6250000) : ℚ) by rfl, show (Scalars.Block072.entry 8).y = ((-48296291/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 8).lo = ((3/20000) : ℚ) by rfl, show (Scalars.Block072.entry 8).hi = ((4061/100000) : ℚ) by rfl, show (Scalars.Block072.entry 8).first = ((3223857/12500000) : ℚ) by rfl, show (Scalars.Block072.entry 8).last = ((331959/50000000) : ℚ) by rfl, show min ((3223857/12500000) : ℚ) ((331959/50000000) : ℚ) = ((331959/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block010.t0 H]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(16,(1448953/125000)), (108,-1)], (-111651/62500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1448953/125000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)))≤(((-111651/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 1 48
  change (((49151/62500) : ℚ) : ℝ)+(((1448953/125000) : ℚ) : ℝ)*P.arc 1+1≤(Contraction.Ray.rad (P:=P) (.inner 3)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(5111295093/2975000000)), (1,(5111295093/2975000000)), (2,(5111295093/2975000000)), (3,(-15333885279/1487500000)), (4,(-5111295093/595000000)), (5,(-5111295093/595000000)), (6,(-5111295093/743750000)), (7,(-5111295093/743750000)), (8,(-15333885279/2975000000)), (9,(-15333885279/2975000000)), (10,(-5111295093/1487500000)), (11,(-5111295093/1487500000)), (12,(-5111295093/2975000000)), (13,(-5111295093/2975000000)), (47,(49999999/100000000)), (48,(-4330127/5000000)), (108,(867293/2000000))], (-292872073733807/74375000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((5111295093/2975000000) : ℚ) : ℝ)*P.X 0+((((5111295093/2975000000) : ℚ) : ℝ)*P.Y 0+((((5111295093/2975000000) : ℚ) : ℝ)*P.X 1+((((-15333885279/1487500000) : ℚ) : ℝ)*P.Y 1+((((-5111295093/595000000) : ℚ) : ℝ)*P.X 2+((((-5111295093/595000000) : ℚ) : ℝ)*P.Y 2+((((-5111295093/743750000) : ℚ) : ℝ)*P.X 3+((((-5111295093/743750000) : ℚ) : ℝ)*P.Y 3+((((-15333885279/2975000000) : ℚ) : ℝ)*P.X 4+((((-15333885279/2975000000) : ℚ) : ℝ)*P.Y 4+((((-5111295093/1487500000) : ℚ) : ℝ)*P.X 5+((((-5111295093/1487500000) : ℚ) : ℝ)*P.Y 5+((((-5111295093/2975000000) : ℚ) : ℝ)*P.X 6+((((-5111295093/2975000000) : ℚ) : ℝ)*P.Y 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+(((867293/2000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3))))))))))))))))))≤(((-292872073733807/74375000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase3 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 3))∈Set.Icc (967/6250) (9181/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨19,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((11169/5000) : ℚ) : ℝ) (((268399/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11169/5000)≤(Contraction.Ray.rad (P:=P) (.inner 3)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 3) (Scalars.Block072.entry 9) (Scalars.Block072.checked 9) zlow (by rw [show (Scalars.Block072.entry 9).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 9).hi = ((9181/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 3) : Ray).knot = (.witness (.outer 1)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 9).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 9).hi = ((9181/50000) : ℚ) by rfl, show (Scalars.Block072.entry 9).first = ((867293/2000000) : ℚ) by rfl, show (Scalars.Block072.entry 9).last = ((14731037/25000000) : ℚ) by rfl, show min ((867293/2000000) : ℚ) ((14731037/25000000) : ℚ) = ((867293/2000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block010.t3 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(5728909257/2975000000)), (1,(5728909257/2975000000)), (2,(5728909257/2975000000)), (3,(-17186727771/1487500000)), (4,(-5728909257/595000000)), (5,(-5728909257/595000000)), (6,(-5728909257/743750000)), (7,(-5728909257/743750000)), (8,(-17186727771/2975000000)), (9,(-17186727771/2975000000)), (10,(-5728909257/1487500000)), (11,(-5728909257/1487500000)), (12,(-5728909257/2975000000)), (13,(-5728909257/2975000000)), (47,(35355339/50000000)), (48,(-35355339/50000000)), (108,(18565289/100000000))], (-328260747716843/74375000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((5728909257/2975000000) : ℚ) : ℝ)*P.X 0+((((5728909257/2975000000) : ℚ) : ℝ)*P.Y 0+((((5728909257/2975000000) : ℚ) : ℝ)*P.X 1+((((-17186727771/1487500000) : ℚ) : ℝ)*P.Y 1+((((-5728909257/595000000) : ℚ) : ℝ)*P.X 2+((((-5728909257/595000000) : ℚ) : ℝ)*P.Y 2+((((-5728909257/743750000) : ℚ) : ℝ)*P.X 3+((((-5728909257/743750000) : ℚ) : ℝ)*P.Y 3+((((-17186727771/2975000000) : ℚ) : ℝ)*P.X 4+((((-17186727771/2975000000) : ℚ) : ℝ)*P.Y 4+((((-5728909257/1487500000) : ℚ) : ℝ)*P.X 5+((((-5728909257/1487500000) : ℚ) : ℝ)*P.Y 5+((((-5728909257/2975000000) : ℚ) : ℝ)*P.X 6+((((-5728909257/2975000000) : ℚ) : ℝ)*P.Y 6+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+(((18565289/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3))))))))))))))))))≤(((-328260747716843/74375000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase3 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 3))∈Set.Icc (967/6250) (9181/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨19,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 3))∈Set.Icc (((11169/5000) : ℚ) : ℝ) (((268399/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (11169/5000)≤(Contraction.Ray.rad (P:=P) (.inner 3)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 3) (Scalars.Block072.entry 10) (Scalars.Block072.checked 10) zlow (by rw [show (Scalars.Block072.entry 10).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 10).hi = ((9181/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 3) : Ray).knot = (.witness (.outer 1)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 10).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).lo = ((967/6250) : ℚ) by rfl, show (Scalars.Block072.entry 10).hi = ((9181/50000) : ℚ) by rfl, show (Scalars.Block072.entry 10).first = ((18565289/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 10).last = ((36004891/100000000) : ℚ) by rfl, show min ((18565289/100000000) : ℚ) ((36004891/100000000) : ℚ) = ((18565289/100000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block010.t3 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(4,(25578053/1000000)), (17,(328389/25000)), (109,-1)], (246127/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((25578053/1000000) : ℚ) : ℝ)*P.X 2+((((328389/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((246127/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 false 28
  change (((-246127/500000) : ℚ) : ℝ)+(((328389/25000) : ℚ) : ℝ)*P.arc 2+(((25578053/1000000) : ℚ) : ℝ)*P.X 2≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (109,-1)], (23321/200000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17985487/1000000) : ℚ) : ℝ)*P.Y 1+((((756467/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((23321/200000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 true 43
  change (((-23321/200000) : ℚ) : ℝ)+(((756467/50000) : ℚ) : ℝ)*P.arc 1+(((17985487/1000000) : ℚ) : ℝ)*P.Y 1≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(3,(18441111/1000000)), (16,(17634909/1000000)), (109,-1)], (139209/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((18441111/1000000) : ℚ) : ℝ)*P.Y 1+((((17634909/1000000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((139209/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 true 51
  change (((-139209/500000) : ℚ) : ℝ)+(((17634909/1000000) : ℚ) : ℝ)*P.arc 1+(((18441111/1000000) : ℚ) : ℝ)*P.Y 1≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(17,(21207/4000)), (110,-1)], (-2082217/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((21207/4000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)))≤(((-2082217/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 2 16
  change (((1082217/1000000) : ℚ) : ℝ)+(((21207/4000) : ℚ) : ℝ)*P.arc 2+1≤(Contraction.Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(17,(3550983/500000)), (110,-1)], (-31433/15625)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 2 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 2+1≤(Contraction.Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(29089160647/52412500000)), (1,(29089160647/52412500000)), (2,(29089160647/52412500000)), (3,(29089160647/52412500000)), (4,(29089160647/26206250000)), (5,(-29089160647/10482500000)), (6,(-29089160647/13103125000)), (7,(-29089160647/13103125000)), (8,(-87267481941/52412500000)), (9,(-87267481941/52412500000)), (10,(-29089160647/26206250000)), (11,(-29089160647/26206250000)), (12,(-29089160647/52412500000)), (13,(-29089160647/52412500000)), (51,(49999999/100000000)), (52,(-4330127/5000000)), (110,(93539219/100000000))], (-4201433062528151/5241250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((29089160647/52412500000) : ℚ) : ℝ)*P.X 0+((((29089160647/52412500000) : ℚ) : ℝ)*P.Y 0+((((29089160647/52412500000) : ℚ) : ℝ)*P.X 1+((((29089160647/52412500000) : ℚ) : ℝ)*P.Y 1+((((29089160647/26206250000) : ℚ) : ℝ)*P.X 2+((((-29089160647/10482500000) : ℚ) : ℝ)*P.Y 2+((((-29089160647/13103125000) : ℚ) : ℝ)*P.X 3+((((-29089160647/13103125000) : ℚ) : ℝ)*P.Y 3+((((-87267481941/52412500000) : ℚ) : ℝ)*P.X 4+((((-87267481941/52412500000) : ℚ) : ℝ)*P.Y 4+((((-29089160647/26206250000) : ℚ) : ℝ)*P.X 5+((((-29089160647/26206250000) : ℚ) : ℝ)*P.Y 5+((((-29089160647/52412500000) : ℚ) : ℝ)*P.X 6+((((-29089160647/52412500000) : ℚ) : ℝ)*P.Y 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((93539219/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5))))))))))))))))))≤(((-4201433062528151/5241250000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase5 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 5))∈Set.Icc (27581/100000) (29977/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨21,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((109631/50000) : ℚ) : ℝ) (((246653/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (109631/50000)≤(Contraction.Ray.rad (P:=P) (.inner 5)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 5) (Scalars.Block072.entry 11) (Scalars.Block072.checked 11) zlow (by rw [show (Scalars.Block072.entry 11).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).hi = ((29977/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block072.entry 11).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).hi = ((29977/100000) : ℚ) by rfl, show (Scalars.Block072.entry 11).first = ((93539219/100000000) : ℚ) by rfl, show (Scalars.Block072.entry 11).last = ((97784611/100000000) : ℚ) by rfl, show min ((93539219/100000000) : ℚ) ((97784611/100000000) : ℚ) = ((93539219/100000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block010.t5 H]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(171795175561/167720000000)), (1,(171795175561/167720000000)), (2,(171795175561/167720000000)), (3,(171795175561/167720000000)), (4,(171795175561/83860000000)), (5,(-171795175561/33544000000)), (6,(-171795175561/41930000000)), (7,(-171795175561/41930000000)), (8,(-515385526683/167720000000)), (9,(-515385526683/167720000000)), (10,(-171795175561/83860000000)), (11,(-171795175561/83860000000)), (12,(-171795175561/167720000000)), (13,(-171795175561/167720000000)), (51,(35355339/50000000)), (52,(-35355339/50000000)), (110,(20299949/25000000))], (-24812887224761913/16772000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((171795175561/167720000000) : ℚ) : ℝ)*P.X 0+((((171795175561/167720000000) : ℚ) : ℝ)*P.Y 0+((((171795175561/167720000000) : ℚ) : ℝ)*P.X 1+((((171795175561/167720000000) : ℚ) : ℝ)*P.Y 1+((((171795175561/83860000000) : ℚ) : ℝ)*P.X 2+((((-171795175561/33544000000) : ℚ) : ℝ)*P.Y 2+((((-171795175561/41930000000) : ℚ) : ℝ)*P.X 3+((((-171795175561/41930000000) : ℚ) : ℝ)*P.Y 3+((((-515385526683/167720000000) : ℚ) : ℝ)*P.X 4+((((-515385526683/167720000000) : ℚ) : ℝ)*P.Y 4+((((-171795175561/83860000000) : ℚ) : ℝ)*P.X 5+((((-171795175561/83860000000) : ℚ) : ℝ)*P.Y 5+((((-171795175561/167720000000) : ℚ) : ℝ)*P.X 6+((((-171795175561/167720000000) : ℚ) : ℝ)*P.Y 6+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((20299949/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5))))))))))))))))))≤(((-24812887224761913/16772000000000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase5 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 5))∈Set.Icc (27581/100000) (29977/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨21,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 5))∈Set.Icc (((109631/50000) : ℚ) : ℝ) (((246653/100000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (109631/50000)≤(Contraction.Ray.rad (P:=P) (.inner 5)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 5) (Scalars.Block073.entry 0) (Scalars.Block073.checked 0) zlow (by rw [show (Scalars.Block073.entry 0).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).hi = ((29977/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block073.entry 0).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).lo = ((27581/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).hi = ((29977/100000) : ℚ) by rfl, show (Scalars.Block073.entry 0).first = ((20299949/25000000) : ℚ) by rfl, show (Scalars.Block073.entry 0).last = ((89034951/100000000) : ℚ) by rfl, show min ((20299949/25000000) : ℚ) ((89034951/100000000) : ℚ) = ((20299949/25000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block010.t5 H]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (111,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(5,(62985577/1000000)), (17,(428973/25000)), (111,-1)], (3234813/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((62985577/1000000) : ℚ) : ℝ)*P.Y 2+((((428973/25000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((3234813/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 22
  change (((-3234813/1000000) : ℚ) : ℝ)+(((428973/25000) : ℚ) : ℝ)*P.arc 2+(((62985577/1000000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(8,(8174997/200000)), (19,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.X 4+((((16911481/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 false 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 4+(((8174997/200000) : ℚ) : ℝ)*P.X 4≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.X 4≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(7,(8174997/200000)), (18,(16911481/1000000)), (113,-1)], (1677499/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8174997/200000) : ℚ) : ℝ)*P.Y 3+((((16911481/1000000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((1677499/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 true 29
  change (((-1677499/1000000) : ℚ) : ℝ)+(((16911481/1000000) : ℚ) : ℝ)*P.arc 3+(((8174997/200000) : ℚ) : ℝ)*P.Y 3≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(19,(8512043/1000000)), (114,-1)], (-486859/250000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)))≤(((-486859/250000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 4 32
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 4+1≤(Contraction.Ray.rad (P:=P) (.inner 9)) at h
  push_cast at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (115,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(10,(65864333/1000000)), (20,(26753721/1000000)), (115,-1)], (479789/125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 5+((((26753721/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 5+(((65864333/1000000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (115,-1)], (479789/125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.Y 4+((((26753721/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 true 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 4+(((65864333/1000000) : ℚ) : ℝ)*P.Y 4≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.pays (coordinates H Frame.Block010.cols) data := by
  classical
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have sameArc : P.arc 0=P.arc 7 := P.double_arc_eq 0 domain.2
  have marked : (0 : Fin 8)∈P.repeats := by rw [domain.2]; decide
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · exact row_1 H
  · exact row_2 H
  · exact row_3 H
  · exact row_4 H
  · exact row_5 H
  · exact row_6 H
  · exact row_7 H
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
  · exact row_27 H prior
  · exact row_28 H
  · exact row_29 H prior
  · exact row_30 H prior
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H prior
  · exact row_37 H prior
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block138
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block139
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block073.entry ++
  (List.finRange 5).map Scalars.Block074.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block073.checked j
  · rw [← hj]; exact Scalars.Block074.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(41,(49590631/50000000)), (42,(2554033/20000000)), (105,(-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(1/100000000))], (1/3125000)⟩,
  ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩,
  ⟨#[(0,(-2689227/3500000)), (1,(-2689227/3500000)), (2,(-2689227/3500000)), (3,(-2689227/3500000)), (4,(-2689227/1750000)), (5,(-2689227/1750000)), (6,(-8067681/3500000)), (7,(-8067681/3500000)), (8,(-2689227/875000)), (9,(-2689227/875000)), (10,(-2689227/700000)), (11,(-2689227/700000)), (12,(-8067681/1750000)), (13,(-8067681/1750000)), (14,(-2689227/500000)), (120,-1), (263,(2689227/500000)), (264,1)], (-1942931/1120000)⟩,
  ⟨#[(0,(-7740109/7000000)), (1,(-7740109/7000000)), (2,(-7740109/7000000)), (3,(-7740109/7000000)), (4,(-7740109/3500000)), (5,(-7740109/3500000)), (6,(-23220327/7000000)), (7,(-23220327/7000000)), (8,(-7740109/1750000)), (9,(-7740109/1750000)), (10,(-7740109/1400000)), (11,(-7740109/1400000)), (12,(-23220327/3500000)), (13,(-23220327/3500000)), (14,(-7740109/1000000)), (120,-1), (263,(7740109/1000000)), (264,1)], (-162842721/56000000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨409, r"0RdA(0ssS.2nPiOGDI8,1OR0+AyRM$Dv01zy6j+j(O=s;3hY_)Rtd@FUKRCKsH]!ZLk0([SW5+K3:OjgRYwBBv7,aoEJcR3UW/&vMCDcSV0)?ou~xV?c?[F*/-49k!?MClSqmL&1LE2EfJ?b;ufV_VKYe&Vo%P[WUY9HSXrfZdZ&@F1ct9URzyMu+]JlsM1Au?Ao&YZAVJsCv3K:f!A0mOG(4Y=N[H+B.VFY:*sDgvR0C$l@O0c5/0ic+fKl-GIb4f6OpidA#Kt0e$GvIK*gES%NC5nNA96).lyDe0Xf#U.,SEb6K$ngSvOXBTVXn2u6HTin5Hat+DVnN9Ilknj2b)E;Z1p:jK3!P8J4tyZ_AfQ[rg#ed93Fncn+tyj^EO.ZA/UbJk2WP[V=PD5&!T?5yD5x9j!u8Q!=Tj!Zwf,:RKhi&K2I.857hoUug0rCt8Dgv=cv=R4xdEe]PfY*,Q[U#Av^w/S5LbnYx?TZl0G.7TMvMvE%hl55ULG#jMg9~~j0D@3EAsV91?q%-zZ@SDrBR45Z90=rQll(YBrJ8Q"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block010.before Frame.Block010.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block010.cols Frame.Block010.before Frame.Block010.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(41,(49590631/50000000)), (42,(2554033/20000000)), (105,(-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(1/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49590631/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((2554033/20000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((1/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 0))*(Contraction.Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block010.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (3/20000) (4061/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block701.entry 6) (H:=H) (.inner 0) (Scalars.Block701.checked 6) (by rw [show (Scalars.Block701.entry 6).cert.lower = ((3/20000) : ℚ) by rfl, show (Scalars.Block701.entry 6).cert.upper = ((4061/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block701.entry 6).x = ((49590631/50000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).y = ((2554033/20000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).intercept = ((5000000053042000000000000000000000000000000000001557868094568925128300648892537196500442164840280002612816890078823518627363/5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block701.entry 6).slope = ((-1/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((21207/4000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-3082217/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 16) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((1082217/1000000) : ℚ) : ℝ)+(((21207/4000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(-2689227/3500000)), (1,(-2689227/3500000)), (2,(-2689227/3500000)), (3,(-2689227/3500000)), (4,(-2689227/1750000)), (5,(-2689227/1750000)), (6,(-8067681/3500000)), (7,(-8067681/3500000)), (8,(-2689227/875000)), (9,(-2689227/875000)), (10,(-2689227/700000)), (11,(-2689227/700000)), (12,(-8067681/1750000)), (13,(-8067681/1750000)), (14,(-2689227/500000)), (120,-1), (263,(2689227/500000)), (264,1)], (-1942931/1120000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-2689227/3500000) : ℚ) : ℝ)*P.X 0+((((-2689227/3500000) : ℚ) : ℝ)*P.Y 0+((((-2689227/3500000) : ℚ) : ℝ)*P.X 1+((((-2689227/3500000) : ℚ) : ℝ)*P.Y 1+((((-2689227/1750000) : ℚ) : ℝ)*P.X 2+((((-2689227/1750000) : ℚ) : ℝ)*P.Y 2+((((-8067681/3500000) : ℚ) : ℝ)*P.X 3+((((-8067681/3500000) : ℚ) : ℝ)*P.Y 3+((((-2689227/875000) : ℚ) : ℝ)*P.X 4+((((-2689227/875000) : ℚ) : ℝ)*P.Y 4+((((-2689227/700000) : ℚ) : ℝ)*P.X 5+((((-2689227/700000) : ℚ) : ℝ)*P.Y 5+((((-8067681/1750000) : ℚ) : ℝ)*P.X 6+((((-8067681/1750000) : ℚ) : ℝ)*P.Y 6+((((-2689227/500000) : ℚ) : ℝ)*P.X 7+(((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15))+((((2689227/500000) : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer))+((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))))))))))))))))))≤(((-1942931/1120000) : ℚ) : ℝ)
  push_cast
  norm_num [Contraction.Ray.rad, Contraction.Ray.phase]
  linarith only [Contraction.OwnerLens.first H (by decide),Frame.Block010.t15 H]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block010.cols) ⟨#[(0,(-7740109/7000000)), (1,(-7740109/7000000)), (2,(-7740109/7000000)), (3,(-7740109/7000000)), (4,(-7740109/3500000)), (5,(-7740109/3500000)), (6,(-23220327/7000000)), (7,(-23220327/7000000)), (8,(-7740109/1750000)), (9,(-7740109/1750000)), (10,(-7740109/1400000)), (11,(-7740109/1400000)), (12,(-23220327/3500000)), (13,(-23220327/3500000)), (14,(-7740109/1000000)), (120,-1), (263,(7740109/1000000)), (264,1)], (-162842721/56000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-7740109/7000000) : ℚ) : ℝ)*P.X 0+((((-7740109/7000000) : ℚ) : ℝ)*P.Y 0+((((-7740109/7000000) : ℚ) : ℝ)*P.X 1+((((-7740109/7000000) : ℚ) : ℝ)*P.Y 1+((((-7740109/3500000) : ℚ) : ℝ)*P.X 2+((((-7740109/3500000) : ℚ) : ℝ)*P.Y 2+((((-23220327/7000000) : ℚ) : ℝ)*P.X 3+((((-23220327/7000000) : ℚ) : ℝ)*P.Y 3+((((-7740109/1750000) : ℚ) : ℝ)*P.X 4+((((-7740109/1750000) : ℚ) : ℝ)*P.Y 4+((((-7740109/1400000) : ℚ) : ℝ)*P.X 5+((((-7740109/1400000) : ℚ) : ℝ)*P.Y 5+((((-23220327/3500000) : ℚ) : ℝ)*P.X 6+((((-23220327/3500000) : ℚ) : ℝ)*P.Y 6+((((-7740109/1000000) : ℚ) : ℝ)*P.X 7+(((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15))+((((7740109/1000000) : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer))+((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))))))))))))))))))≤(((-162842721/56000000) : ℚ) : ℝ)
  push_cast
  norm_num [Contraction.Ray.rad, Contraction.Ray.phase]
  linarith only [Contraction.OwnerLens.second H (by decide),Frame.Block010.t15 H]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block010.before) :
    Contraction.Replay.pays (coordinates H Frame.Block010.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block010.cols Frame.Block010.before Frame.Block010.other
    sectors itemsPayload manualRows prior (Frame.Block010.other_actual H prior)
    sectors_checked items_checked ⟨row_22 H prior, row_30 H, row_31 H, row_32 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block139
end
