module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block501
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block502

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Rows.Block093

open _root_.DiskCovering
open Classification Classification.B16CandidateSource B16 B16.Plane Entrance Contraction UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List LinearCertificate.Row := [
  ⟨#[(4,(27355179/923980)), (5,(27355179/923980)), (31,-2), (109,(229201/500000)), (111,(229201/500000))], (2073221661231/461990000000)⟩,
  ⟨#[(6,(13313527/450190)), (7,(13313527/450190)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (1009018897803/225095000000)⟩,
  ⟨#[(8,(8731871/295460)), (9,(8731871/295460)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (661779771219/147730000000)⟩,
  ⟨#[(10,(6482693/219445)), (11,(6482693/219445)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (491316819777/109722500000)⟩,
  ⟨#[(12,(6335007/214645)), (13,(6335007/214645)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (480123845523/107322500000)⟩]

private def itemsPayload : CompactData.Payload := ⟨351,
    "1c 3 f 0 1 2 8 3f 3g 3 g @8,7 h @8,7 i @8,7 e 0 3 3 8 3h 3i 3 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 e 0 4 4 8 3j 3k 3 f @8,7 g @8,7 h @8,7 i \
      @8,7 j @8,7 d 0 5 5 8 3l 3m 3 e @8,7 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 d 0 6 6 8 3n 3o 3 e @8,7 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k \
      @8,7 d 0 2 7 8 3p 3q 3 f @8,7 g @8,7 h @8,7 i @8,7 j @8,7 k @8,7 l @8,7 n @8,6 0 0 0 1 0 2 0 3 0 4 b 0 1 3r"⟩

@[no_expose] def data : List LinearCertificate.Row :=
  Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(4,(27355179/923980)), (5,(27355179/923980)), (31,-2), (109,(229201/500000)), (111,(229201/500000))], (2073221661231/461990000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((27355179/923980) : ℚ) : ℝ)*P.X 2+((((27355179/923980) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*Faces.chord P 2 3+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 4))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))))))≤(((2073221661231/461990000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 2 1 (by decide) ⟨(9533/50000),(6651/25000)⟩ ⟨(16261/50000),(39869/100000)⟩ none
    (Frame.Block007.phase4 H prior) (Frame.Block007.phase6 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad4 H prior
  have radRight := Frame.Block007.rad6 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 2 3∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 4 + Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 2 1 (by decide) false true (Scalars.Block501.entry 8) (Scalars.Block501.checked 8) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block501.entry 8).lower = ((2959/50000) : ℚ) by rfl, show (Scalars.Block501.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 8).left = ((18485021/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 8).right = ((229201/500000) : ℚ) by rfl, show max ((18485021/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(6,(13313527/450190)), (7,(13313527/450190)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (1009018897803/225095000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((13313527/450190) : ℚ) : ℝ)*P.X 3+((((13313527/450190) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))))))≤(((1009018897803/225095000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 3 1 (by decide) ⟨(16261/50000),(39869/100000)⟩ ⟨(46023/100000),(53173/100000)⟩ none
    (Frame.Block007.phase6 H prior) (Frame.Block007.phase8 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad6 H prior
  have radRight := Frame.Block007.rad8 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 3 4∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 6 + Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 9) (Scalars.Block501.checked 9) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 9).lower = ((3077/50000) : ℚ) by rfl, show (Scalars.Block501.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 9).left = ((9606573/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 9).right = ((229201/500000) : ℚ) by rfl, show max ((9606573/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(8,(8731871/295460)), (9,(8731871/295460)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (661779771219/147730000000)⟩ := by
  rw [Advance.paid_iff]
  change ((((8731871/295460) : ℚ) : ℝ)*P.X 4+((((8731871/295460) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))))))≤(((661779771219/147730000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 4 1 (by decide) ⟨(46023/100000),(53173/100000)⟩ ⟨(59467/100000),(66483/100000)⟩ none
    (Frame.Block007.phase8 H prior) (Frame.Block007.phase10 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad8 H prior
  have radRight := Frame.Block007.rad10 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 4 5∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 8 + Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 10) (Scalars.Block501.checked 10) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 10).lower = ((3147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 10).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 10).left = ((19644587/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 10).right = ((229201/500000) : ℚ) by rfl, show max ((19644587/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(10,(6482693/219445)), (11,(6482693/219445)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (491316819777/109722500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((6482693/219445) : ℚ) : ℝ)*P.X 5+((((6482693/219445) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))))))≤(((491316819777/109722500000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 5 1 (by decide) ⟨(59467/100000),(66483/100000)⟩ ⟨(72863/100000),(79617/100000)⟩ none
    (Frame.Block007.phase10 H prior) (Frame.Block007.phase12 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block501.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad10 H prior
  have radRight := Frame.Block007.rad12 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 5 6∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 10 + Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 11) (Scalars.Block501.checked 11) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 11).lower = ((319/5000) : ℚ) by rfl, show (Scalars.Block501.entry 11).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 11).left = ((4977357/25000000) : ℚ) by rfl, show (Scalars.Block501.entry 11).right = ((229201/500000) : ℚ) by rfl, show max ((4977357/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(12,(6335007/214645)), (13,(6335007/214645)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (480123845523/107322500000)⟩ := by
  rw [Advance.paid_iff]
  change ((((6335007/214645) : ℚ) : ℝ)*P.X 6+((((6335007/214645) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Ray.rad (P:=P) (.inner 14))))))≤(((480123845523/107322500000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := RegionBounds.valid H 6 1 (by decide) ⟨(72863/100000),(79617/100000)⟩ ⟨(86189/100000),(92603/100000)⟩ none
    (Frame.Block007.phase12 H prior) (Frame.Block007.phase14 H prior) True.intro
  have angles := RegionBounds.intoSine (c:=(Scalars.Block502.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad12 H prior
  have radRight := Frame.Block007.rad14 H prior
  norm_num [Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Diameter.radii (P:=P) 6 7∈Set.Icc (56512212957134/23914631173811) 10 := by
    change Short.radiusAt P 12 + Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Diameter.sector H 6 1 (by decide) false true (Scalars.Block502.entry 0) (Scalars.Block502.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Diameter.radii, Diameter.cost, PolarLinearCertificate.SineChord.intercept, PolarLinearCertificate.SineChord.slope, PolarLinearCertificate.SineChord.minimum, PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 0).lower = ((1643/25000) : ℚ) by rfl, show (Scalars.Block502.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 0).left = ((5125043/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((5125043/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_42 H prior, row_43 H prior, row_44 H prior, row_45 H prior, row_46 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.B16.Plane.Spatial.Rows.Block093
