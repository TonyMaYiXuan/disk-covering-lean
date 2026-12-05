module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block112

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(0,(80158437489/11900000000)), (1,(80158437489/11900000000)), (2,(80158437489/11900000000)), (3,(80158437489/11900000000)), (25,-2), (105,(48499889/100000000)), (109,(48499889/100000000))], (645996847723851/595000000000000)⟩,
  ⟨#[(0,(89200532359/8925000000)), (1,(89200532359/8925000000)), (2,(89200532359/8925000000)), (3,(89200532359/8925000000)), (25,-2), (105,(4474603/6250000)), (109,(4474603/6250000))], (11328467609593/4462500000000)⟩,
  ⟨#[(0,(120336124721/209500000000)), (1,(120336124721/209500000000)), (2,(120336124721/209500000000)), (3,(120336124721/209500000000)), (4,(120336124721/209500000000)), (5,(120336124721/209500000000)), (6,(120336124721/209500000000)), (7,(120336124721/209500000000)), (105,(48684081/50000000)), (113,(48684081/50000000)), (121,-2), (127,-2)], (5136066139217001/20950000000000000)⟩,
  ⟨#[(0,(916956860497/1047500000000)), (1,(916956860497/1047500000000)), (2,(916956860497/1047500000000)), (3,(916956860497/1047500000000)), (4,(916956860497/1047500000000)), (5,(916956860497/1047500000000)), (6,(916956860497/1047500000000)), (7,(916956860497/1047500000000)), (105,(99508879/100000000)), (113,(99508879/100000000)), (121,-2), (127,-2)], (12185439719144633/26187500000000000)⟩,
  ⟨#[(4,(2427734587091/281200000000)), (5,(2427734587091/281200000000)), (31,-2), (109,(3687513/12500000)), (111,(3687513/12500000))], (5785291521037853/7030000000000000)⟩,
  ⟨#[(4,(376245690343/29600000000)), (5,(376245690343/29600000000)), (31,-2), (109,(1833407/4000000)), (111,(1833407/4000000))], (1425594920709627/740000000000000)⟩]

private def itemsPayload : CompactData.Payload := ⟨349,
    "1c 3 e 0 7 6 7 13 14 3 f @8,7 b 0 1 0 8 3d 3e 3 c @8,7 d @8,7 e @8,7 f @w,a 2 8 3f 3g @w,4 @8,5 @w,3 @8,5 @w,3 @8,5 g @8,7 h @g,9 3 3 8 3h 3i \
      @g,3 @8,6 i @8,7 j @8,7 k @8,7 l @8,7 e 0 4 4 8 3j 3k 3 f @8,7 g @8,7 h @8,7 i @w,9 5 5 8 3l 3m @w,3 @8,6 h @8,7 i @8,7 j @8,7 e 0 6 6 8 3n 3o 3 \
      f @8,7 g @8,7 h @8,7 i @w,9 2 7 8 3p 3q @w,3 @8,6 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 m @8,6 0 0 0 1 0 2 0 3 0 4 0 5"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block008.before Frame.Block008.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 282))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block008.cols Frame.Block008.before Frame.Block008.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(80158437489/11900000000)), (1,(80158437489/11900000000)), (2,(80158437489/11900000000)), (3,(80158437489/11900000000)), (25,-2), (105,(48499889/100000000)), (109,(48499889/100000000))], (645996847723851/595000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((80158437489/11900000000) : ℚ) : ℝ)*P.X 0+((((80158437489/11900000000) : ℚ) : ℝ)*P.Y 0+((((80158437489/11900000000) : ℚ) : ℝ)*P.X 1+((((80158437489/11900000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((48499889/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((48499889/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((645996847723851/595000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(19989/100000),(25211/100000)⟩ (some ⟨(8059/50000),(127/500)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (135369/50000) (50213/12500) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false false (Scalars.Block502.entry 1) (Scalars.Block502.checked 1) angles (135369/50000) (50213/12500) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 1).lower = ((8059/50000) : ℚ) by rfl, show (Scalars.Block502.entry 1).upper = ((127/500) : ℚ) by rfl, show (Scalars.Block502.entry 1).left = ((48499889/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 1).right = ((4474603/6250000) : ℚ) by rfl, show min ((48499889/100000000) : ℚ) ((4474603/6250000) : ℚ) = ((48499889/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(89200532359/8925000000)), (1,(89200532359/8925000000)), (2,(89200532359/8925000000)), (3,(89200532359/8925000000)), (25,-2), (105,(4474603/6250000)), (109,(4474603/6250000))], (11328467609593/4462500000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((89200532359/8925000000) : ℚ) : ℝ)*P.X 0+((((89200532359/8925000000) : ℚ) : ℝ)*P.Y 0+((((89200532359/8925000000) : ℚ) : ℝ)*P.X 1+((((89200532359/8925000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*Faces.chord P 0 2+((((4474603/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+(((4474603/6250000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))))))))≤(((11328467609593/4462500000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 2 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(19989/100000),(25211/100000)⟩ (some ⟨(8059/50000),(127/500)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad4 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 2∈Set.Icc (135369/50000) (50213/12500) := by
    change Short.radiusAt P 0 + Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 2 (by decide) false true (Scalars.Block502.entry 1) (Scalars.Block502.checked 1) angles (135369/50000) (50213/12500) rad
  rw [show Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block502.entry 1).lower = ((8059/50000) : ℚ) by rfl, show (Scalars.Block502.entry 1).upper = ((127/500) : ℚ) by rfl, show (Scalars.Block502.entry 1).left = ((48499889/100000000) : ℚ) by rfl, show (Scalars.Block502.entry 1).right = ((4474603/6250000) : ℚ) by rfl, show max ((48499889/100000000) : ℚ) ((4474603/6250000) : ℚ) = ((4474603/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(120336124721/209500000000)), (1,(120336124721/209500000000)), (2,(120336124721/209500000000)), (3,(120336124721/209500000000)), (4,(120336124721/209500000000)), (5,(120336124721/209500000000)), (6,(120336124721/209500000000)), (7,(120336124721/209500000000)), (105,(48684081/50000000)), (113,(48684081/50000000)), (121,-2), (127,-2)], (5136066139217001/20950000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((120336124721/209500000000) : ℚ) : ℝ)*P.X 0+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 0+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 1+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 1+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 2+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 2+((((120336124721/209500000000) : ℚ) : ℝ)*P.X 3+((((120336124721/209500000000) : ℚ) : ℝ)*P.Y 3+((((48684081/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((48684081/50000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((5136066139217001/20950000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(42681/100000),(13289/25000)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (56213/20000) (428341/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true false (Scalars.Block502.entry 2) (Scalars.Block502.checked 2) angles (56213/20000) (428341/100000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 2).lower = ((42681/100000) : ℚ) by rfl, show (Scalars.Block502.entry 2).upper = ((13289/25000) : ℚ) by rfl, show (Scalars.Block502.entry 2).left = ((48684081/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 2).right = ((99508879/100000000) : ℚ) by rfl, show min ((48684081/50000000) : ℚ) ((99508879/100000000) : ℚ) = ((48684081/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(0,(916956860497/1047500000000)), (1,(916956860497/1047500000000)), (2,(916956860497/1047500000000)), (3,(916956860497/1047500000000)), (4,(916956860497/1047500000000)), (5,(916956860497/1047500000000)), (6,(916956860497/1047500000000)), (7,(916956860497/1047500000000)), (105,(99508879/100000000)), (113,(99508879/100000000)), (121,-2), (127,-2)], (12185439719144633/26187500000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 0+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 0+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 1+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 1+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 2+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 2+((((916956860497/1047500000000) : ℚ) : ℝ)*P.X 3+((((916956860497/1047500000000) : ℚ) : ℝ)*P.Y 3+((((99508879/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 0))+((((99508879/100000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*Faces.chord P 0 8+((-2 : ℚ) : ℝ)*Faces.chord P 4 8)))))))))))≤(((12185439719144633/26187500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 0 4 (by decide) ⟨(-1007/50000),(97/2000)⟩ ⟨(23419/50000),(51879/100000)⟩ (some ⟨(42681/100000),(13289/25000)⟩)
    (Frame.Block008.phase0 H prior) (Frame.Block008.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad0 H prior
  have radRight := Frame.Block008.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 0 4∈Set.Icc (56213/20000) (428341/100000) := by
    change Short.radiusAt P 0 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 0 4 (by decide) true true (Scalars.Block502.entry 2) (Scalars.Block502.checked 2) angles (56213/20000) (428341/100000) rad
  rw [show Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block502.entry 2).lower = ((42681/100000) : ℚ) by rfl, show (Scalars.Block502.entry 2).upper = ((13289/25000) : ℚ) by rfl, show (Scalars.Block502.entry 2).left = ((48684081/50000000) : ℚ) by rfl, show (Scalars.Block502.entry 2).right = ((99508879/100000000) : ℚ) by rfl, show max ((48684081/50000000) : ℚ) ((99508879/100000000) : ℚ) = ((99508879/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(2427734587091/281200000000)), (5,(2427734587091/281200000000)), (31,-2), (109,(3687513/12500000)), (111,(3687513/12500000))], (5785291521037853/7030000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((2427734587091/281200000000) : ℚ) : ℝ)*P.X 2+((((2427734587091/281200000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*Faces.chord P 2 3+((((3687513/12500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((3687513/12500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))))≤(((5785291521037853/7030000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 1 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(33521/100000),(1541/4000)⟩ (some ⟨(2383/25000),(3789/25000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad6 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 3∈Set.Icc (148621/50000) (437627/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 1 (by decide) false false (Scalars.Block502.entry 3) (Scalars.Block502.checked 3) angles (148621/50000) (437627/100000) rad
  rw [show Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block502.entry 3).lower = ((2383/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).upper = ((3789/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).left = ((3687513/12500000) : ℚ) by rfl, show (Scalars.Block502.entry 3).right = ((1833407/4000000) : ℚ) by rfl, show min ((3687513/12500000) : ℚ) ((1833407/4000000) : ℚ) = ((3687513/12500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.paid (coordinates H Frame.Block008.cols) ⟨#[(4,(376245690343/29600000000)), (5,(376245690343/29600000000)), (31,-2), (109,(1833407/4000000)), (111,(1833407/4000000))], (1425594920709627/740000000000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((376245690343/29600000000) : ℚ) : ℝ)*P.X 2+((((376245690343/29600000000) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*Faces.chord P 2 3+((((1833407/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((1833407/4000000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))))≤(((1425594920709627/740000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 1 (by decide) ⟨(19989/100000),(25211/100000)⟩ ⟨(33521/100000),(1541/4000)⟩ (some ⟨(2383/25000),(3789/25000)⟩)
    (Frame.Block008.phase4 H prior) (Frame.Block008.phase6 H prior) (prior ⟨54,by decide⟩)
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block008.rad4 H prior
  have radRight := Frame.Block008.rad6 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 3∈Set.Icc (148621/50000) (437627/100000) := by
    change Short.radiusAt P 4 + Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 1 (by decide) false true (Scalars.Block502.entry 3) (Scalars.Block502.checked 3) angles (148621/50000) (437627/100000) rad
  rw [show Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block502.entry 3).lower = ((2383/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).upper = ((3789/25000) : ℚ) by rfl, show (Scalars.Block502.entry 3).left = ((3687513/12500000) : ℚ) by rfl, show (Scalars.Block502.entry 3).right = ((1833407/4000000) : ℚ) by rfl, show max ((3687513/12500000) : ℚ) ((1833407/4000000) : ℚ) = ((1833407/4000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block008.before) :
    Replay.pays (coordinates H Frame.Block008.cols) data := by
  exact Cert.soundWithManual H Frame.Block008.cols Frame.Block008.before Frame.Block008.other
    sectors itemsPayload manualRows prior (Frame.Block008.other_actual H prior)
    sectors_checked items_checked ⟨row_42 H prior, row_43 H prior, row_44 H prior, row_45 H prior, row_46 H prior, row_47 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block112
