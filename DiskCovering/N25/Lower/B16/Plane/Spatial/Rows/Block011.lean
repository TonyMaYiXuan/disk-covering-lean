module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block009

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block110
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block053.entry ++
  (List.finRange 12).map Scalars.Block054.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block053.checked j
  · rw [← hj]; exact Scalars.Block054.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨419, r"0RdA(0]]b~2nPiOGc@Cu0suxcO9fy67pSRrIo#D.1B$4CfH..Kr~]5FDu6iZBB%q8lB$3;IWnjN1C_a)fH[WYr~]WOs(;A7+NcAXo+?MjIr?vr2O*k(0OUhZKpd885CfGB%J;49FKE0P!k7YxkSTyDDMFY6kBkU@$T-SeJ^#cF1eiWBJPYe6J=w%Kef8l0)U:aY1rm,)4-C^suLuLKitRJ6@2C17WMCEra4$*mWtXG!Vyu7-bO0G3-/arP5P:.805cy00pP$We$ECW1Cg=$cpR%B@4VNWLQ&?uiD(B1y06m,.RDCJx2&tc%RV2W1Ns^!fcRh*:A:ZX3~Jwx-PGO,]$dP52hNw3[tUJ;JeSvl=L&[G0~#/Zv-qI-Ac2uuSQFp;z)bml3Go2nR:_zc/B$7YzzfH~BZ6:e48jK@07nEP0$])@eg[&TE9mV"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block110
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block111
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨387, r"0RdA(0]]bq2L/TMGesN-0suopmJ48avd.05AP$D!vaY@opuUFQjHs&$Sd?(M5^225OF%e6=P4:V-Q%[NW&vgOxkG#[-g%I)kO9hAh8i2[Gt#~-7Y&XbXT?S4E*cg(&&vR=Ts0@EpcV-axNKCZK[bK7aNMy^gji*v7x&^1j]^W/GJrYl7,9hDFb@02.OF~m2O/r_fH=&hQ~_9~qM!~;mK6YU9Jr@h0OkciCx_T3Y.wM$Ig^m*-p1/*IRgGT$N/Dk(.lR+aD+5p1LRAEV-_:9Ijo/#1Lrb-u9PZHKzxyL&13*=2RW1hEKjyjnR2fc0B_HjlmX3T0Z.1ye6oN!oqVx!f)3:i4qG4tfH]ny2mt1;"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block111
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block112
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(0,(80158437489/11900000000)), (1,(80158437489/11900000000)), (2,(80158437489/11900000000)), (3,(80158437489/11900000000)), (25,-2), (105,(48499889/100000000)), (109,(48499889/100000000))], (645996847723851/595000000000000)⟩,
  ⟨#[(0,(89200532359/8925000000)), (1,(89200532359/8925000000)), (2,(89200532359/8925000000)), (3,(89200532359/8925000000)), (25,-2), (105,(4474603/6250000)), (109,(4474603/6250000))], (11328467609593/4462500000000)⟩,
  ⟨#[(0,(120336124721/209500000000)), (1,(120336124721/209500000000)), (2,(120336124721/209500000000)), (3,(120336124721/209500000000)), (4,(120336124721/209500000000)), (5,(120336124721/209500000000)), (6,(120336124721/209500000000)), (7,(120336124721/209500000000)), (105,(48684081/50000000)), (113,(48684081/50000000)), (121,-2), (127,-2)], (5136066139217001/20950000000000000)⟩,
  ⟨#[(0,(916956860497/1047500000000)), (1,(916956860497/1047500000000)), (2,(916956860497/1047500000000)), (3,(916956860497/1047500000000)), (4,(916956860497/1047500000000)), (5,(916956860497/1047500000000)), (6,(916956860497/1047500000000)), (7,(916956860497/1047500000000)), (105,(99508879/100000000)), (113,(99508879/100000000)), (121,-2), (127,-2)], (12185439719144633/26187500000000000)⟩,
  ⟨#[(4,(2427734587091/281200000000)), (5,(2427734587091/281200000000)), (31,-2), (109,(3687513/12500000)), (111,(3687513/12500000))], (5785291521037853/7030000000000000)⟩,
  ⟨#[(4,(376245690343/29600000000)), (5,(376245690343/29600000000)), (31,-2), (109,(1833407/4000000)), (111,(1833407/4000000))], (1425594920709627/740000000000000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨349, r"00C1&0ssQt1@cBIGc*VX0sur))(,$s^84Q]dDRb]qq3k5)%mz4PzNyU-,C&[[Q..y,NBRq5D%X(fcRhz4~78X3SbTh.Z6I9-OkBS1JBp;l^Tmsa&.r)0m=YXPzNhi-LS1dCy):R3V-p:.Z6I950a@;UJchc0rCmpBTxas9F.T90CIIe4%-6U=)6+PPyxXLjZg.6=:M@@-Qc27A0eI.H2=qC$yESy2PaekKpdq^RRD6ee9!?QJsgce6k/"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(80158437489/11900000000)), (1,(80158437489/11900000000)), (2,(80158437489/11900000000)), (3,(80158437489/11900000000)), (25,-2), (105,(48499889/100000000)), (109,(48499889/100000000))], (645996847723851/595000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((80158437489/11900000000) : ℚ) : ℝ)*P.X 0+((((80158437489/11900000000) : ℚ) : ℝ)*P.Y 0+((((80158437489/11900000000) : ℚ) : ℝ)*P.X 1+((((80158437489/11900000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((48499889/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((48499889/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((645996847723851/595000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(19989/100000),(25211/100000)⟩ (some ⟨(8059/50000),(127/500)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (135369/50000) (50213/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block502.entry 1) (Scalars.Block502.checked 1) angles (135369/50000) (50213/12500) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 1).lower = ((8059/50000) : ℚ) by rfl, show (Scalars.Block502.entry 1).upper = ((127/500) : ℚ) by rfl, show (Scalars.Block502.entry 1).left = ((48499889/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 1).right = ((4474603/6250000) : ℚ) by rfl, show min ((48499889/100000000) : ℚ) ((4474603/6250000) : ℚ) = ((48499889/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(89200532359/8925000000)), (1,(89200532359/8925000000)), (2,(89200532359/8925000000)), (3,(89200532359/8925000000)), (25,-2), (105,(4474603/6250000)), (109,(4474603/6250000))], (11328467609593/4462500000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((89200532359/8925000000) : ℚ) : ℝ)*P.X 0+((((89200532359/8925000000) : ℚ) : ℝ)*P.Y 0+((((89200532359/8925000000) : ℚ) : ℝ)*P.X 1+((((89200532359/8925000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((4474603/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((4474603/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((11328467609593/4462500000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(19989/100000),(25211/100000)⟩ (some ⟨(8059/50000),(127/500)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (135369/50000) (50213/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false true (Scalars.Block502.entry 1) (Scalars.Block502.checked 1) angles (135369/50000) (50213/12500) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 1).lower = ((8059/50000) : ℚ) by rfl, show (Scalars.Block502.entry 1).upper = ((127/500) : ℚ) by rfl, show (Scalars.Block502.entry 1).left = ((48499889/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 1).right = ((4474603/6250000) : ℚ) by rfl, show max ((48499889/100000000) : ℚ) ((4474603/6250000) : ℚ) = ((4474603/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(120336124721/209500000000)), (1,(120336124721/209500000000)), (2,(120336124721/209500000000)), (3,(120336124721/209500000000)), (4,(120336124721/209500000000)), (5,(120336124721/209500000000)), (6,(120336124721/209500000000)), (7,(120336124721/209500000000)), (105,(48684081/50000000)), (113,(48684081/50000000)), (121,-2), (127,-2)], (5136066139217001/20950000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((120336124721/209500000000) : ℚ) : ℝ)*P.X 0+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 0+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 1+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 1+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 2+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 2+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 3+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 3+((((48684081/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((48684081/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((5136066139217001/20950000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(42681/100000),(13289/25000)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (56213/20000) (428341/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true false (Scalars.Block502.entry 2) (Scalars.Block502.checked 2) angles (56213/20000) (428341/100000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 2).lower = ((42681/100000) : ℚ) by rfl, show (Scalars.Block502.entry 2).upper = ((13289/25000) : ℚ) by rfl, show (Scalars.Block502.entry 2).left = ((48684081/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 2).right = ((99508879/100000000) : ℚ) by rfl, show min ((48684081/50000000) : ℚ) ((99508879/100000000) : ℚ) = ((48684081/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(916956860497/1047500000000)), (1,(916956860497/1047500000000)), (2,(916956860497/1047500000000)), (3,(916956860497/1047500000000)), (4,(916956860497/1047500000000)), (5,(916956860497/1047500000000)), (6,(916956860497/1047500000000)), (7,(916956860497/1047500000000)), (105,(99508879/100000000)), (113,(99508879/100000000)), (121,-2), (127,-2)], (12185439719144633/26187500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 0+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 0+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 1+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 1+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 2+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 2+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 3+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 3+((((99508879/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((99508879/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((12185439719144633/26187500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(42681/100000),(13289/25000)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (56213/20000) (428341/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true true (Scalars.Block502.entry 2) (Scalars.Block502.checked 2) angles (56213/20000) (428341/100000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 2).lower = ((42681/100000) : ℚ) by rfl, show (Scalars.Block502.entry 2).upper = ((13289/25000) : ℚ) by rfl, show (Scalars.Block502.entry 2).left = ((48684081/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 2).right = ((99508879/100000000) : ℚ) by rfl, show max ((48684081/50000000) : ℚ) ((99508879/100000000) : ℚ) = ((99508879/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(2427734587091/281200000000)), (5,(2427734587091/281200000000)), (31,-2), (109,(3687513/12500000)), (111,(3687513/12500000))], (5785291521037853/7030000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((2427734587091/281200000000) : ℚ) : ℝ)*P.X 2+((((2427734587091/281200000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((3687513/12500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((3687513/12500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))))≤(((5785291521037853/7030000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 1 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(33521/100000),(1541/4000)⟩ (some ⟨(2383/25000),(3789/25000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad6 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 3∈Set.Icc (148621/50000) (437627/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 1 (by decide) false false (Scalars.Block502.entry 3) (Scalars.Block502.checked 3) angles (148621/50000) (437627/100000) rad
  rw [show Contraction.Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block502.entry 3).lower = ((2383/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).upper = ((3789/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).left = ((3687513/12500000) : ℚ) by rfl, show (Scalars.Block502.entry 3).right = ((1833407/4000000) : ℚ) by rfl, show min ((3687513/12500000) : ℚ) ((1833407/4000000) : ℚ) = ((3687513/12500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(376245690343/29600000000)), (5,(376245690343/29600000000)), (31,-2), (109,(1833407/4000000)), (111,(1833407/4000000))], (1425594920709627/740000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((376245690343/29600000000) : ℚ) : ℝ)*P.X 2+((((376245690343/29600000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((1833407/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((1833407/4000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))))≤(((1425594920709627/740000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 1 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(33521/100000),(1541/4000)⟩ (some ⟨(2383/25000),(3789/25000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad6 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 3∈Set.Icc (148621/50000) (437627/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 1 (by decide) false true (Scalars.Block502.entry 3) (Scalars.Block502.checked 3) angles (148621/50000) (437627/100000) rad
  rw [show Contraction.Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block502.entry 3).lower = ((2383/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).upper = ((3789/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).left = ((3687513/12500000) : ℚ) by rfl, show (Scalars.Block502.entry 3).right = ((1833407/4000000) : ℚ) by rfl, show max ((3687513/12500000) : ℚ) ((1833407/4000000) : ℚ) = ((1833407/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_42 H prior, row_43 H prior, row_44 H prior, row_45 H prior, row_46 H prior, row_47 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block112
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block113
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block051.entry ++
  (List.finRange 12).map Scalars.Block054.entry ++
  (List.finRange 12).map Scalars.Block055.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block051.checked j
  · rw [← hj]; exact Scalars.Block054.checked j
  · rw [← hj]; exact Scalars.Block055.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(4,(-2977623721/2716000000)), (5,(-2977623721/2716000000)), (6,(-2977623721/2716000000)), (7,(-2977623721/2716000000)), (8,(-2977623721/2716000000)), (9,(-2977623721/2716000000)), (10,(-2977623721/2716000000)), (11,(-2977623721/2716000000)), (109,(96962917/100000000)), (117,(96962917/100000000)), (123,-2), (131,-2)], (-34460039323133/54320000000000)⟩,
  ⟨#[(4,(-131501047837/81480000000)), (5,(-131501047837/81480000000)), (6,(-131501047837/81480000000)), (7,(-131501047837/81480000000)), (8,(-131501047837/81480000000)), (9,(-131501047837/81480000000)), (10,(-131501047837/81480000000)), (11,(-131501047837/81480000000)), (109,(99996047/100000000)), (117,(99996047/100000000)), (123,-2), (131,-2)], (-6537837595312129/8148000000000000)⟩,
  ⟨#[(6,(5086661318613/569180000000)), (7,(5086661318613/569180000000)), (33,-2), (111,(29301923/100000000)), (113,(29301923/100000000))], (24075168020995329/28459000000000000)⟩,
  ⟨#[(6,(959765829141/71147500000)), (7,(959765829141/71147500000)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (72739692424767249/35573750000000000)⟩,
  ⟨#[(6,(-426634941743/393050000000)), (7,(-426634941743/393050000000)), (8,(-426634941743/393050000000)), (9,(-426634941743/393050000000)), (10,(-426634941743/393050000000)), (11,(-426634941743/393050000000)), (12,(-426634941743/393050000000)), (13,(-426634941743/393050000000)), (111,(97176531/100000000)), (119,(97176531/100000000)), (125,-2), (133,-2)], (-1754749515388959/2807500000000000)⟩,
  ⟨#[(6,(-1292113810139/786100000000)), (7,(-1292113810139/786100000000)), (8,(-1292113810139/786100000000)), (9,(-1292113810139/786100000000)), (10,(-1292113810139/786100000000)), (11,(-1292113810139/786100000000)), (12,(-1292113810139/786100000000)), (13,(-1292113810139/786100000000)), (111,(49998079/50000000)), (119,(49998079/50000000)), (125,-2), (133,-2)], (-9177884393417317/11230000000000000)⟩,
  ⟨#[(8,(629049955941/69897500000)), (9,(629049955941/69897500000)), (35,-2), (113,(7400537/25000000)), (115,(7400537/25000000))], (3008745939265803/3494875000000000)⟩,
  ⟨#[(8,(189940553757/13979500000)), (9,(189940553757/13979500000)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (14395404628689273/6989750000000000)⟩,
  ⟨#[(10,(986079578609/110916000000)), (11,(986079578609/110916000000)), (37,-2), (115,(29740153/100000000)), (117,(29740153/100000000))], (87761082496201/102700000000000)⟩,
  ⟨#[(10,(1865721746501/138645000000)), (11,(1865721746501/138645000000)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (5237080942428307/2567500000000000)⟩,
  ⟨#[(12,(2483401998501/284990000000)), (13,(2483401998501/284990000000)), (39,-2), (117,(29277893/100000000)), (119,(29277893/100000000))], (11744008050911229/14249500000000000)⟩,
  ⟨#[(12,(7522252030953/569980000000)), (13,(7522252030953/569980000000)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (570103959173896917/284990000000000000)⟩,
  ⟨#[(41,(12620589/100000000)), (42,(49600203/50000000)), (105,(-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-613766599/100000000))], (1/3125000)⟩,
  ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (107,(-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(12738821/20000000))], (1/3125000)⟩,
  ⟨#[(45,(71285887/100000000)), (46,(-280523/400000)), (107,(-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(38714267/6250000))], (1/3125000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨271, r"00C1&0RRGz1q1?EGeZal0]_HM#t#5ya8O(;Lm?OzSWXd#%:wn^(:CJtX0+Rh6mT.EPzQVvIxq)xYJD%.x%sNo$?h(u^0n~#JB*+XM@GY=5_+dBz2g9PqVuNcXDr/n.ZspDwOb!sA?[4k&QJ$);u9=d2X!g]fIG2J)3j3YcD2z,:XI^o&$ah7cRgC^1H2IcnsvAs/%=(1FJ(X,)2@$?c)%s@.:~r4j!vJqptJR^=5$Vm4(Ol[01B"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_0 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(-2977623721/2716000000)), (5,(-2977623721/2716000000)), (6,(-2977623721/2716000000)), (7,(-2977623721/2716000000)), (8,(-2977623721/2716000000)), (9,(-2977623721/2716000000)), (10,(-2977623721/2716000000)), (11,(-2977623721/2716000000)), (109,(96962917/100000000)), (117,(96962917/100000000)), (123,-2), (131,-2)], (-34460039323133/54320000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 2+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 2+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 3+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 3+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 4+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 4+((((-2977623721/2716000000) : ℚ) : ℝ)*P.X 5+((((-2977623721/2716000000) : ℚ) : ℝ)*P.Y 5+((((96962917/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((96962917/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-34460039323133/54320000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(49717/100000),(11573/20000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (29451/10000) (433549/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true false (Scalars.Block502.entry 4) (Scalars.Block502.checked 4) angles (29451/10000) (433549/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 4).lower = ((49717/100000) : ℚ) by rfl, show (Scalars.Block502.entry 4).upper = ((11573/20000) : ℚ) by rfl, show (Scalars.Block502.entry 4).left = ((99996047/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 4).right = ((96962917/100000000) : ℚ) by rfl, show min ((99996047/100000000) : ℚ) ((96962917/100000000) : ℚ) = ((96962917/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(-131501047837/81480000000)), (5,(-131501047837/81480000000)), (6,(-131501047837/81480000000)), (7,(-131501047837/81480000000)), (8,(-131501047837/81480000000)), (9,(-131501047837/81480000000)), (10,(-131501047837/81480000000)), (11,(-131501047837/81480000000)), (109,(99996047/100000000)), (117,(99996047/100000000)), (123,-2), (131,-2)], (-6537837595312129/8148000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 2+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 2+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 3+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 3+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 4+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 4+((((-131501047837/81480000000) : ℚ) : ℝ)*P.X 5+((((-131501047837/81480000000) : ℚ) : ℝ)*P.Y 5+((((99996047/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((99996047/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-6537837595312129/8148000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(49717/100000),(11573/20000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (29451/10000) (433549/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true true (Scalars.Block502.entry 4) (Scalars.Block502.checked 4) angles (29451/10000) (433549/100000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 4).lower = ((49717/100000) : ℚ) by rfl, show (Scalars.Block502.entry 4).upper = ((11573/20000) : ℚ) by rfl, show (Scalars.Block502.entry 4).left = ((99996047/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 4).right = ((96962917/100000000) : ℚ) by rfl, show max ((99996047/100000000) : ℚ) ((96962917/100000000) : ℚ) = ((99996047/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(5086661318613/569180000000)), (7,(5086661318613/569180000000)), (33,-2), (111,(29301923/100000000)), (113,(29301923/100000000))], (24075168020995329/28459000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((5086661318613/569180000000) : ℚ) : ℝ)*P.X 3+((((5086661318613/569180000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((29301923/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((29301923/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((24075168020995329/28459000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(4733/50000),(7579/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (307569/100000) (58033/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false false (Scalars.Block502.entry 5) (Scalars.Block502.checked 5) angles (307569/100000) (58033/12500) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 5).lower = ((4733/50000) : ℚ) by rfl, show (Scalars.Block502.entry 5).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 5).left = ((29301923/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 5).right = ((229201/500000) : ℚ) by rfl, show min ((29301923/100000000) : ℚ) ((229201/500000) : ℚ) = ((29301923/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(959765829141/71147500000)), (7,(959765829141/71147500000)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (72739692424767249/35573750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((959765829141/71147500000) : ℚ) : ℝ)*P.X 3+((((959765829141/71147500000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((72739692424767249/35573750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(4733/50000),(7579/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (307569/100000) (58033/12500) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block502.entry 5) (Scalars.Block502.checked 5) angles (307569/100000) (58033/12500) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 5).lower = ((4733/50000) : ℚ) by rfl, show (Scalars.Block502.entry 5).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 5).left = ((29301923/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 5).right = ((229201/500000) : ℚ) by rfl, show max ((29301923/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(-426634941743/393050000000)), (7,(-426634941743/393050000000)), (8,(-426634941743/393050000000)), (9,(-426634941743/393050000000)), (10,(-426634941743/393050000000)), (11,(-426634941743/393050000000)), (12,(-426634941743/393050000000)), (13,(-426634941743/393050000000)), (111,(97176531/100000000)), (119,(97176531/100000000)), (125,-2), (133,-2)], (-1754749515388959/2807500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 3+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 3+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 4+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 4+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 5+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 5+((((-426634941743/393050000000) : ℚ) : ℝ)*P.X 6+((((-426634941743/393050000000) : ℚ) : ℝ)*P.Y 6+((((97176531/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((97176531/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-1754749515388959/2807500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(49721/100000),(28791/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (151309/50000) (458257/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true false (Scalars.Block502.entry 6) (Scalars.Block502.checked 6) angles (151309/50000) (458257/100000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 6).lower = ((49721/100000) : ℚ) by rfl, show (Scalars.Block502.entry 6).upper = ((28791/50000) : ℚ) by rfl, show (Scalars.Block502.entry 6).left = ((49998079/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 6).right = ((97176531/100000000) : ℚ) by rfl, show min ((49998079/50000000) : ℚ) ((97176531/100000000) : ℚ) = ((97176531/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(6,(-1292113810139/786100000000)), (7,(-1292113810139/786100000000)), (8,(-1292113810139/786100000000)), (9,(-1292113810139/786100000000)), (10,(-1292113810139/786100000000)), (11,(-1292113810139/786100000000)), (12,(-1292113810139/786100000000)), (13,(-1292113810139/786100000000)), (111,(49998079/50000000)), (119,(49998079/50000000)), (125,-2), (133,-2)], (-9177884393417317/11230000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 3+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 3+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 4+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 4+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 5+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 5+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.X 6+((((-1292113810139/786100000000) : ℚ) : ℝ)*P.Y 6+((((49998079/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((49998079/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-9177884393417317/11230000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(33521/100000),(1541/4000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(49721/100000),(28791/50000)⟩)
    (Frame.Block008.phase6 H prior) (Frame.Block008.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad6 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (151309/50000) (458257/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true true (Scalars.Block502.entry 6) (Scalars.Block502.checked 6) angles (151309/50000) (458257/100000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 6).lower = ((49721/100000) : ℚ) by rfl, show (Scalars.Block502.entry 6).upper = ((28791/50000) : ℚ) by rfl, show (Scalars.Block502.entry 6).left = ((49998079/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 6).right = ((97176531/100000000) : ℚ) by rfl, show max ((49998079/50000000) : ℚ) ((97176531/100000000) : ℚ) = ((49998079/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(8,(629049955941/69897500000)), (9,(629049955941/69897500000)), (35,-2), (113,(7400537/25000000)), (115,(7400537/25000000))], (3008745939265803/3494875000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((629049955941/69897500000) : ℚ) : ℝ)*P.X 4+((((629049955941/69897500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((7400537/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((7400537/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((3008745939265803/3494875000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(23419/50000),(51879/100000)⟩ ⟨(60273/100000),(32607/50000)⟩ (some ⟨(4783/50000),(7579/50000)⟩)
    (Frame.Block008.phase8 H prior) (Frame.Block008.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad8 H prior
  have radRight := Frame.Block008.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (154957/50000) (46789/10000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false false (Scalars.Block502.entry 7) (Scalars.Block502.checked 7) angles (154957/50000) (46789/10000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block502.entry 7).lower = ((4783/50000) : ℚ) by rfl, show (Scalars.Block502.entry 7).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 7).left = ((7400537/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 7).right = ((229201/500000) : ℚ) by rfl, show min ((7400537/25000000) : ℚ) ((229201/500000) : ℚ) = ((7400537/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(8,(189940553757/13979500000)), (9,(189940553757/13979500000)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (14395404628689273/6989750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((189940553757/13979500000) : ℚ) : ℝ)*P.X 4+((((189940553757/13979500000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((14395404628689273/6989750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(23419/50000),(51879/100000)⟩ ⟨(60273/100000),(32607/50000)⟩ (some ⟨(4783/50000),(7579/50000)⟩)
    (Frame.Block008.phase8 H prior) (Frame.Block008.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad8 H prior
  have radRight := Frame.Block008.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (154957/50000) (46789/10000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block502.entry 7) (Scalars.Block502.checked 7) angles (154957/50000) (46789/10000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block502.entry 7).lower = ((4783/50000) : ℚ) by rfl, show (Scalars.Block502.entry 7).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 7).left = ((7400537/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 7).right = ((229201/500000) : ℚ) by rfl, show max ((7400537/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(10,(986079578609/110916000000)), (11,(986079578609/110916000000)), (37,-2), (115,(29740153/100000000)), (117,(29740153/100000000))], (87761082496201/102700000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((986079578609/110916000000) : ℚ) : ℝ)*P.X 5+((((986079578609/110916000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((29740153/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((29740153/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((87761082496201/102700000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60273/100000),(32607/50000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(2403/25000),(7579/50000)⟩)
    (Frame.Block008.phase10 H prior) (Frame.Block008.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad10 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (61247/20000) (115883/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false false (Scalars.Block502.entry 8) (Scalars.Block502.checked 8) angles (61247/20000) (115883/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 8).lower = ((2403/25000) : ℚ) by rfl, show (Scalars.Block502.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 8).left = ((29740153/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 8).right = ((229201/500000) : ℚ) by rfl, show min ((29740153/100000000) : ℚ) ((229201/500000) : ℚ) = ((29740153/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(10,(1865721746501/138645000000)), (11,(1865721746501/138645000000)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (5237080942428307/2567500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1865721746501/138645000000) : ℚ) : ℝ)*P.X 5+((((1865721746501/138645000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((5237080942428307/2567500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60273/100000),(32607/50000)⟩ ⟨(2949/4000),(15733/20000)⟩ (some ⟨(2403/25000),(7579/50000)⟩)
    (Frame.Block008.phase10 H prior) (Frame.Block008.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad10 H prior
  have radRight := Frame.Block008.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (61247/20000) (115883/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block502.entry 8) (Scalars.Block502.checked 8) angles (61247/20000) (115883/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block502.entry 8).lower = ((2403/25000) : ℚ) by rfl, show (Scalars.Block502.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 8).left = ((29740153/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 8).right = ((229201/500000) : ℚ) by rfl, show max ((29740153/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(12,(2483401998501/284990000000)), (13,(2483401998501/284990000000)), (39,-2), (117,(29277893/100000000)), (119,(29277893/100000000))], (11744008050911229/14249500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((2483401998501/284990000000) : ℚ) : ℝ)*P.X 6+((((2483401998501/284990000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((29277893/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((29277893/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((11744008050911229/14249500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(2949/4000),(15733/20000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(4729/50000),(7579/50000)⟩)
    (Frame.Block008.phase12 H prior) (Frame.Block008.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad12 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (149943/50000) (454179/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false false (Scalars.Block502.entry 9) (Scalars.Block502.checked 9) angles (149943/50000) (454179/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 9).lower = ((4729/50000) : ℚ) by rfl, show (Scalars.Block502.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 9).left = ((29277893/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 9).right = ((229201/500000) : ℚ) by rfl, show min ((29277893/100000000) : ℚ) ((229201/500000) : ℚ) = ((29277893/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(12,(7522252030953/569980000000)), (13,(7522252030953/569980000000)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (570103959173896917/284990000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((7522252030953/569980000000) : ℚ) : ℝ)*P.X 6+((((7522252030953/569980000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((570103959173896917/284990000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(2949/4000),(15733/20000)⟩ ⟨(87137/100000),(45919/50000)⟩ (some ⟨(4729/50000),(7579/50000)⟩)
    (Frame.Block008.phase12 H prior) (Frame.Block008.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad12 H prior
  have radRight := Frame.Block008.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (149943/50000) (454179/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block502.entry 9) (Scalars.Block502.checked 9) angles (149943/50000) (454179/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 9).lower = ((4729/50000) : ℚ) by rfl, show (Scalars.Block502.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 9).left = ((29277893/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 9).right = ((229201/500000) : ℚ) by rfl, show max ((29277893/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(41,(12620589/100000000)), (42,(49600203/50000000)), (105,(-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (154,(-613766599/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((12620589/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((49600203/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((-613766599/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 0))*(Contraction.Ray.phase H (.inner 0))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (-1007/50000) (97/2000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 7) (H:=H) (.inner 0) (Scalars.Block700.checked 7) (by rw [show (Scalars.Block700.entry 7).cert.lower = ((-1007/50000) : ℚ) by rfl, show (Scalars.Block700.entry 7).cert.upper = ((97/2000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  rw [show (Scalars.Block700.entry 7).x = ((12620589/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).y = ((49600203/50000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).intercept = ((79337185585956814697965672756120503833875790493323471228682428636218559830717876616271530877520065257165052406403134062639/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 7).slope = ((613766599/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(45,(4330127/5000000)), (46,(49999999/100000000)), (107,(-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(12738821/20000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((12738821/20000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (7269/100000) (1263/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 8) (H:=H) (.inner 2) (Scalars.Block700.checked 8) (by rw [show (Scalars.Block700.entry 8).cert.lower = ((7269/100000) : ℚ) by rfl, show (Scalars.Block700.entry 8).cert.upper = ((1263/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 8).x = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).y = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).intercept = ((165347032813626677564367858622694203177526795758247388388270183342264802670906094698689429664230499169430770223727433962347/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 8).slope = ((-12738821/20000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(45,(71285887/100000000)), (46,(-280523/400000)), (107,(-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (158,(38714267/6250000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((71285887/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-280523/400000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((38714267/6250000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block008.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (7269/100000) (1263/10000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 9) (H:=H) (.inner 2) (Scalars.Block700.checked 9) (by rw [show (Scalars.Block700.entry 9).cert.lower = ((7269/100000) : ℚ) by rfl, show (Scalars.Block700.entry 9).cert.upper = ((1263/10000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 9).x = ((71285887/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 9).y = ((-280523/400000) : ℚ) by rfl, show (Scalars.Block700.entry 9).intercept = ((153110517440394436819408115721284358530900070593391069776290978543036316265083304005443423060242900115146608749284002615403/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 9).slope = ((-38714267/6250000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_0 H prior, row_1 H prior, row_2 H prior, row_3 H prior, row_4 H prior, row_5 H prior, row_6 H prior, row_7 H prior, row_8 H prior, row_9 H prior, row_10 H prior, row_11 H prior, row_22 H prior, row_37 H prior, row_41 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block113
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block114
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block052.entry ++
  (List.finRange 12).map Scalars.Block055.entry ++
  (List.finRange 12).map Scalars.Block056.entry ++
  (List.finRange 12).map Scalars.Block057.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block052.checked j
  · rw [← hj]; exact Scalars.Block055.checked j
  · rw [← hj]; exact Scalars.Block056.checked j
  · rw [← hj]; exact Scalars.Block057.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨369, r"00C1&0ssQ:1@cBILq!M&0su5K?;;9T-BPV6)?rzRpbkrCdVo1R98EwRKpc%gvjB3LZic/q8=1DlQBzS[M,yEaIYoB90OhcNC.B+uW_psZIh:#l0OqoQm---2banMzx-mX#cXPg_:aL[-0C75^qX2R:Lz(8Q9HhIS0CTuNlmX9WDo@VM2Qp9xKnFTdvDCnFSyNr@0CE$Tr~]D^g+LsPB[N?qIWbTN0m-gMdj77/gTJY^zNobKb5.AnQFuQG./B8Z2Pi54069reJerJJx~s+d.z@Fa2P[T8fH[SU3.1lE"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block114
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block115
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block053.entry ++
  (List.finRange 12).map Scalars.Block057.entry ++
  (List.finRange 12).map Scalars.Block058.entry ++
  (List.finRange 12).map Scalars.Block059.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block053.checked j
  · rw [← hj]; exact Scalars.Block057.checked j
  · rw [← hj]; exact Scalars.Block058.checked j
  · rw [← hj]; exact Scalars.Block059.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨349, r"00C1&0RRHs1@cBHB_NDb0su5LIe[FR/.-uH$SSWFfIW+W3.2!gWnF$tl2zHs)!t70e.p6S3.2%o9;q?u?/0J#0D58o:HzfhZqxzodzPRN1KqU%+Wi(7t+S%a,fuc2My^Tn0qOKfPp*dyb:]yczhVIOJpoV$0q9DAeSXUfSJ~NR,j4l_X70k*0D5*wh5+]UKjtH2:kHA~4=N[*0D3~87z5IkC5=gI8[bCGFy+_:-Jn8NSzfORdU7BS1Jo4&z#gQiS/aQiC7qs=o$T,Fns)6iPzR=?IA9NN5#hX/4@aQ&0D7Vzr~_oNp+Fw6?[$=@0I6"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block115
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block116
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block054.entry ++
  (List.finRange 12).map Scalars.Block059.entry ++
  (List.finRange 12).map Scalars.Block060.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block054.checked j
  · rw [← hj]; exact Scalars.Block059.checked j
  · rw [← hj]; exact Scalars.Block060.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩,
  ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩,
  ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩,
  ⟨#[(22,(1448953/125000)), (264,-1)], (-174151/62500)⟩,
  ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-3003447/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩,
  ⟨#[(105,-1), (264,1), (276,-2)], 0⟩,
  ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨388, r"0RdA(0]]br2nPlQGDI8,0]~Mr#s?;[3sG0XJ/$Lh=hydFtXv#$@h[)(2m]ry5[aCq$tVNd-/zDDi3=R8Zay1dc/-][1KEBgv^bz,@,PFt2m]r;5[aC~:8JzV9[uv_0q//G)rI[bpgm@SaBK_hK-#;)q+mM,afAuLHf^Cy;ec**7(nQ3aR7S:oj=MIM?Fc@ddvarK!OAPxTwVjXaMyF=)fAi*Vlvf,(C-]2trZk6B5u5k7;q.cSC1u):YyG2m]dDS!b[W&^gDuEa(?oZ-hgXTEl@*5DQWVM7%@x:OCj9OKXp5.?pzO:.!a_;YBQ;PJ-SJ0$VRY$siNZiRwKkm.imEe@nFcCVu+x$zZZh+.Q-b7*zmD4FFD_oC&A?3E9mxbby^;)Mi[)t5I4CdBBhp[^H8_SJ#99(xG&!qtbsZ)^Ap(1X6"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(548537/200000)), (264,-1)], (-39419/12500)⟩ := by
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

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(21207/4000)), (264,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(3550983/500000)), (264,-1)], (-47058/15625)⟩ := by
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

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(8512043/1000000)), (264,-1)], (-736859/250000)⟩ := by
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

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(494351/50000)), (264,-1)], (-1439299/500000)⟩ := by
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

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(22,(1448953/125000)), (264,-1)], (-174151/62500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1448953/125000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.outer)))≤(((-174151/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.Energy.RadialPlane.profile_lower (DiskCovering.N25.Lower.B16.Plane.Radial.checked 48) Residual.Capacity.upper_sq
    Residual.CentralSevenCapacity.maxArc_le (by norm_num [DiskCovering.N25.Lower.B16.LensEnvelope.B]) (P.arc_physical 0)
  change (((49151/62500) : ℚ) : ℝ)+(((1448953/125000) : ℚ) : ℝ)*P.arc 0+2≤DiskCovering.Energy.SupportCapacity.radialT U (P.arc 0) at h
  have far := (Contraction.Owner.radial_window (P:=P)).2.1
  rw [sameSupport] at h far
  push_cast at h
  norm_num [Contraction.Ray.rad]
  linarith only [h,far]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-3003447/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-3003447/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 1 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 25 0 .D rfl
  change DiskCovering.Energy.SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block008.t1 H]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (263,-1)], (-5221809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t2 H]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (263,-1)], (-2589271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t2 H]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (263,-1)], (-510717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t2 H]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (263,1)], (-5721809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t14 H]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (263,1)], (-2839271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t14 H]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (263,1)], (-560717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block008.t14 H]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(105,-1), (264,1), (276,-2)], 0⟩ := by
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

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(24,1), (26,1), (28,1), (122,1), (277,1)], (3/2)⟩ := by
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
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_15 H, row_16 H, row_17 H, row_18 H, row_19 H, row_20 H, row_21 H, row_22 H, row_23 H, row_24 H, row_25 H, row_26 H, row_27 H, row_35 H, row_39 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block116
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block117
open DiskCovering.Geometry.Basic (dot length sqNorm)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(33,(16/21)), (125,(16/21)), (127,(16/21))], (97/49)⟩,
  ⟨#[(23,(16/21)), (276,(16/21)), (278,(16/21))], (97/49)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨909, r"0RdA(0]]n&2nPlPG(]W/f&f)Amw.4FIt1v;eRx05[tX1sR~J[~Y7~zv%~;w&?8qSy/?wV*x?X/hdIEKUfD*@U;MMWp0#,v2c*IaN]Q#8@fy?Lo6WjuEe@7$!YwN,Nq,-.V##pOR[E(X~.Ku?nAQFHCMne(tC8E0x983aL10W;3fx2+LZO/vh0%Vc.CQ1Ty$ABdWy/9((=PIuHzyLD(qw0@e:-&zGk,+4799w]$5(&C5/+JsKM#E7EMW($DM9u.reZVIWG6Hb^x2&tsUJwVNH~.D-%mn8K?.hk+30)3Hlt4:R[DZ$S6X5~~,T/mc4n$yqs]B12I0=C30GvR13B(7tL]:n?1fvBB5Q;hIfn5W,0(ZmE[E@^]3]Zi;@.AJ.U12O0oCNC&fKDJ]1mXj[Y7r[/-]?EwAwHx8n/SxOsttA*0F;.~cV1sw5IaOiVJsD#*-vaJrvW.B-1h=)0XTr_PMDM@tiVbz6;Ya(of%=P#1S/sInl5QLJ5zfNVu3Mi,n=0AQP+/y9UgWT7=Dg0XstH5^n5qfJ%SRB=i%3a^Rti-2m57K]+H*F121@%dJ-hPPkek5D^QUC_Dr2v~*Zr#zPTs7zx,52_B?t15(8"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(33,(16/21)), (125,(16/21)), (127,(16/21))], (97/49)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+(((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.central 4) 3 4 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((-99999999/100000000),0) 0 (6/7) (by norm_num [sqNorm] : sqNorm ((-99999999/100000000),0)≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(23,(16/21)), (276,(16/21)), (278,(16/21))], (97/49)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 9+(((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 9))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.outer 0) 0 1 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) ((92387953/100000000),(38268343/100000000)) 0 (6/7) (by norm_num [sqNorm] : sqNorm ((92387953/100000000),(38268343/100000000))≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_19 H, row_45 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block117
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block118
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨472, r"0RdA(0]]cq2nPlPGesN.asXFC!,ZgGo)_l7zPumneRx0=R^_QnE*6fi0eHw@-loFVs)z^#uU3oIYBCs)D;ymp297oX7eGp*qOVx0ZMUEj/)RHrtPRtOfKKox9y.bf,8gRtb.uvn!z6y&hN2K)ZaN%^xxh_~xCG(=z)m1LCsBh1Z~_^~aw7x:W8vuNoCNO&fKDJg1mXj[ei_4ff!rV:]vL=z]vj;3&H]7/z$XwL0&xM^KaLzO!0r%.CBa.aTxG:v0(3:gClC^PD].oBASR9;8F5#&$6Z2?%mP$_03]GG!0RPXg(4@?;F,JjAWftM+n#@.n!dar=c_Eq4nzW11pz3B"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block118
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block119
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(1,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(5,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (19,(21/100))], (80157/1000000)⟩,
  ⟨#[(10,1), (20,(13/40))], (171299/2000000)⟩,
  ⟨#[(14,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(1/5))], (218313/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(21/50))], (112247/500000)⟩,
  ⟨#[(23,(222861/500000)), (24,-1)], (6519/100000)⟩,
  ⟨#[(25,(145959/200000)), (26,-1)], (30039/100000)⟩,
  ⟨#[(25,(125257/125000)), (26,-1)], (553271/1000000)⟩,
  ⟨#[(31,(222861/500000)), (32,-1)], (6519/100000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(24,1), (26,1), (30,1)], 1⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1), (14,1), (15,1)], 1⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩,
  ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩,
  ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩,
  ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩,
  ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩,
  ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩,
  ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩,
  ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩,
  ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩,
  ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩,
  ⟨#[(73,(49999999/100000000)), (74,(-4330127/5000000)), (81,(-49999999/100000000)), (82,(4330127/5000000))], 1⟩,
  ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩,
  ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩,
  ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩,
  ⟨#[(57,(-4330127/5000000)), (58,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩,
  ⟨#[(61,(-49999999/100000000)), (62,(-4330127/5000000)), (85,(49999999/100000000)), (86,(4330127/5000000))], 1⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  decide +kernel

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(1617619/6250000)), (42,(-48296291/50000000)), (75,(-1617619/6250000)), (76,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(35355339/50000000)), (42,(-35355339/50000000)), (77,(-35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(41,(4330127/5000000)), (42,(-49999999/100000000)), (77,(-4330127/5000000)), (78,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(-1617619/6250000)), (50,(48296291/50000000)), (77,(1617619/6250000)), (78,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(-49999999/100000000)), (50,(4330127/5000000)), (77,(49999999/100000000)), (78,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(-35355339/50000000)), (74,(-35355339/50000000)), (77,(35355339/50000000)), (78,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(-49999999/100000000)), (74,(-4330127/5000000)), (77,(49999999/100000000)), (78,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(35355339/50000000)), (50,(35355339/50000000)), (81,(-35355339/50000000)), (82,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(49,(49999999/100000000)), (50,(4330127/5000000)), (81,(-49999999/100000000)), (82,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 2)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 3) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(53,(-4330127/5000000)), (54,(49999999/100000000)), (81,(4330127/5000000)), (82,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 3)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 3) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(1617619/6250000)), (74,(-48296291/50000000)), (81,(-1617619/6250000)), (82,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(49999999/100000000)), (74,(-4330127/5000000)), (81,(-49999999/100000000)), (82,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 3))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 3))) (point H (.site 8)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 3) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(54,(99999999/100000000)), (84,(-99999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(53,(-1617619/6250000)), (54,(48296291/50000000)), (83,(1617619/6250000)), (84,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-48296291/50000000)), (58,(-1617619/6250000)), (83,(48296291/50000000)), (84,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-4330127/5000000)), (58,(-49999999/100000000)), (83,(4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(73,(4330127/5000000)), (74,(-49999999/100000000)), (83,(-4330127/5000000)), (84,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(57,(-4330127/5000000)), (58,(49999999/100000000)), (85,(4330127/5000000)), (86,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block009.cols) ⟨#[(61,(-49999999/100000000)), (62,(-4330127/5000000)), (85,(49999999/100000000)), (86,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 5)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 5) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block009.before) :
    Contraction.Replay.pays (coordinates H Frame.Block009.cols) data := by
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
    change (((-1 : ℚ) : ℝ)*P.arc 1+(((-1 : ℚ) : ℝ)*P.arc 2+(((-1 : ℚ) : ℝ)*P.arc 3+(((-1 : ℚ) : ℝ)*P.arc 4+(((-1 : ℚ) : ℝ)*P.arc 5+(((-1 : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*P.arc 7))))))≤(((-770479/2500000) : ℚ) : ℝ)
    push_cast
    have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
      have original := P.double_arc_budget 0 domain.2
      simp only [Fin.sum_univ_eight] at original
      linarith only [original]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1/10) : ℚ) : ℝ)*P.arc 1)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((21/100) : ℚ) : ℝ)*P.arc 1)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 1 true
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
    change (((1 : ℚ) : ℝ)*P.Y 2+(((21/100) : ℚ) : ℝ)*P.arc 2)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 2 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 4+(((21/100) : ℚ) : ℝ)*P.arc 4)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((13/40) : ℚ) : ℝ)*P.arc 5)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1/10) : ℚ) : ℝ)*P.arc 7)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((21/100) : ℚ) : ℝ)*P.arc 7)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 7 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((1/5) : ℚ) : ℝ)*P.arc 7))))≤(((218313/1000000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
      exact P.dual_price 33 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((21/50) : ℚ) : ℝ)*P.arc 7))))≤(((112247/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
      exact P.dual_price 34 0 marked true rfl
    rw [sameArc] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr01.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2)≤(((30039/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr02.2
    change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2)≤(((553271/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
    change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr34.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr45.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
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
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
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
    change ((((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7)≤(((6519/100000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr67.2
    change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr67.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr01.1.1
    change DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 0≤1 at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 2 0] at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((1 : ℚ) : ℝ)
    push_cast
    have h : 1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤1 := by
      linarith only [hw]
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block119
end
