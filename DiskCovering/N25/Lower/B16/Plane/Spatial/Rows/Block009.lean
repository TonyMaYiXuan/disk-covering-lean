module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block090
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨377, r"00C1&0RRH^1q1?EW=ZNl0RU1p=4)~7bNJ8y9p3hQfIF,_wE%aT(kcM&1Eo]_PzOw;YM:6WJ2gNZ0CtLifDVau)1PPFjzA8p;:c_x0n%y!r~^0fvrq;B9d=7&fIDqKwE%Y,,f95u1HRM&PzOe+DxeOLI%Pl^0Cj4BssQU1u2ccm2WF=PpbpVcWk4OOcWQt-0Pht5)B)eBx@~+zcTfjJPU,-Z](OKPUd-GELI3Cc3d1l3KotUD00"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block090
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block091
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block045.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block045.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨444, r"0RdA(0]]cO2nPiOGc@Cu0surb76V]+!+itoA85QPfe,~Sj-UtxQ~WH2;c)RDk@Esd0!bGDa0w@_1-8Y+O&0)=2]:E/co)[Cd+Wje[^H90q0&DpD3r2Rc(I&7ct9O+S81JnuLv9rBLJ]3fqGAiEWIz46/VQ&pa97OBle&J5GOJo24mo2JQxK4+Q7s:ayDNV1C;X^zPul/N.8eoEdb#NqxzvS5GFPr):Ytgp9j#_eGR:3d=u@EU~.SnTQAG;8nOU6JXo&,sDn@r&WFhV=G*o5m)C:(U/#pA8Zdz]0Ke,4Aaqu(fmi;t9zGwVAf#3h5QL+y6B5u41L1&J6?I7]/B)&]zzoO031F,mgD[-c0209oKzJ^.Yk^#_;OG9Vh&#W5RfSkD5FaBf0Ukj10bl^E(FhNQmkPKZ91w*eF+POAFU4qZ2easXmKkmi1C&%g-]I3%z]bjl?1v/3fvp-c3xZsOh%b~dCBiOY2exV$E*W$V]qi^N16*kZfH^X+PzMqkh(H^S9GV*/1yGs"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block091
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block092
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0RRJm1q1?EG,L+[0svGp;*]-2YYX#*/,%~n2c/X2Kpve;)c^?xtyBT(9/%WpPP3sv!=gbKdKEw(zRraJ;g#zuuuuoA2eeQJPzShBczcBCK%R,/djtS=0DDCMmjU~QM~&%*0pS7q6anoJrBng##OP25ndN+G0C+&YMF4vQdxZdd9!?C7:K/FJKnH]iuuuoAAGA-hUjg56fc=$I@6Pv*0QQOiiU9Wt(5e9U4=Rg1Sb=Bte1EsWfIL8N1HuOJJRolv031"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block092
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block093
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(4,(27355179/923980)), (5,(27355179/923980)), (31,-2), (109,(229201/500000)), (111,(229201/500000))], (2073221661231/461990000000)⟩,
  ⟨#[(6,(13313527/450190)), (7,(13313527/450190)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (1009018897803/225095000000)⟩,
  ⟨#[(8,(8731871/295460)), (9,(8731871/295460)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (661779771219/147730000000)⟩,
  ⟨#[(10,(6482693/219445)), (11,(6482693/219445)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (491316819777/109722500000)⟩,
  ⟨#[(12,(6335007/214645)), (13,(6335007/214645)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (480123845523/107322500000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨351, r"00C1&0RRHu1q1?EL_LgC0suuLHV*([iyia#Gx+~+q9@B.4=gi4/b7rDzd!5Z03Hx0B7i*s?o0O/0qKeWr~_j#-:(tLH/rN-0RSEldLn:50Q7^bQ~~LV=on2X8@,Vz[hX7zJpn),0D2-TiU9P5)D!]f)?;_?9u4B@9uPmFfIam9MF4sN/;Vb!1Je[%PzR@e-[=y4H/&*t0RSEldLn:50Q7^b6andqswe~04@r@O,wX19;6aASEc@#"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(4,(27355179/923980)), (5,(27355179/923980)), (31,-2), (109,(229201/500000)), (111,(229201/500000))], (2073221661231/461990000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((27355179/923980) : ℚ) : ℝ)*P.X 2+((((27355179/923980) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))))≤(((2073221661231/461990000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 1 (by decide) ⟨(9533/50000),(6651/25000)⟩ ⟨(16261/50000),(39869/100000)⟩ none
    (Frame.Block007.phase4 H prior) (Frame.Block007.phase6 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad4 H prior
  have radRight := Frame.Block007.rad6 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 3∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 1 (by decide) false true (Scalars.Block501.entry 8) (Scalars.Block501.checked 8) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block501.entry 8).lower = ((2959/50000) : ℚ) by rfl, show (Scalars.Block501.entry 8).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 8).left = ((18485021/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 8).right = ((229201/500000) : ℚ) by rfl, show max ((18485021/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(6,(13313527/450190)), (7,(13313527/450190)), (33,-2), (111,(229201/500000)), (113,(229201/500000))], (1009018897803/225095000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((13313527/450190) : ℚ) : ℝ)*P.X 3+((((13313527/450190) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((1009018897803/225095000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(16261/50000),(39869/100000)⟩ ⟨(46023/100000),(53173/100000)⟩ none
    (Frame.Block007.phase6 H prior) (Frame.Block007.phase8 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 9)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad6 H prior
  have radRight := Frame.Block007.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block501.entry 9) (Scalars.Block501.checked 9) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block501.entry 9).lower = ((3077/50000) : ℚ) by rfl, show (Scalars.Block501.entry 9).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 9).left = ((9606573/50000000) : ℚ) by rfl, show (Scalars.Block501.entry 9).right = ((229201/500000) : ℚ) by rfl, show max ((9606573/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(8,(8731871/295460)), (9,(8731871/295460)), (35,-2), (113,(229201/500000)), (115,(229201/500000))], (661779771219/147730000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8731871/295460) : ℚ) : ℝ)*P.X 4+((((8731871/295460) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((661779771219/147730000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(46023/100000),(53173/100000)⟩ ⟨(59467/100000),(66483/100000)⟩ none
    (Frame.Block007.phase8 H prior) (Frame.Block007.phase10 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 10)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad8 H prior
  have radRight := Frame.Block007.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block501.entry 10) (Scalars.Block501.checked 10) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block501.entry 10).lower = ((3147/50000) : ℚ) by rfl, show (Scalars.Block501.entry 10).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 10).left = ((19644587/100000000) : ℚ) by rfl, show (Scalars.Block501.entry 10).right = ((229201/500000) : ℚ) by rfl, show max ((19644587/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(10,(6482693/219445)), (11,(6482693/219445)), (37,-2), (115,(229201/500000)), (117,(229201/500000))], (491316819777/109722500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((6482693/219445) : ℚ) : ℝ)*P.X 5+((((6482693/219445) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((491316819777/109722500000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(59467/100000),(66483/100000)⟩ ⟨(72863/100000),(79617/100000)⟩ none
    (Frame.Block007.phase10 H prior) (Frame.Block007.phase12 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block501.entry 11)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad10 H prior
  have radRight := Frame.Block007.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block501.entry 11) (Scalars.Block501.checked 11) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block501.entry 11).lower = ((319/5000) : ℚ) by rfl, show (Scalars.Block501.entry 11).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block501.entry 11).left = ((4977357/25000000) : ℚ) by rfl, show (Scalars.Block501.entry 11).right = ((229201/500000) : ℚ) by rfl, show max ((4977357/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(12,(6335007/214645)), (13,(6335007/214645)), (39,-2), (117,(229201/500000)), (119,(229201/500000))], (480123845523/107322500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((6335007/214645) : ℚ) : ℝ)*P.X 6+((((6335007/214645) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((480123845523/107322500000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(72863/100000),(79617/100000)⟩ ⟨(86189/100000),(92603/100000)⟩ none
    (Frame.Block007.phase12 H prior) (Frame.Block007.phase14 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block502.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block007.rad12 H prior
  have radRight := Frame.Block007.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block502.entry 0) (Scalars.Block502.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block502.entry 0).lower = ((1643/25000) : ℚ) by rfl, show (Scalars.Block502.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block502.entry 0).left = ((5125043/25000000) : ℚ) by rfl, show (Scalars.Block502.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((5125043/25000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_42 H prior, row_43 H prior, row_44 H prior, row_45 H prior, row_46 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block093
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block094
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block042.entry ++
  (List.finRange 12).map Scalars.Block043.entry ++
  (List.finRange 12).map Scalars.Block045.entry ++
  (List.finRange 12).map Scalars.Block046.entry ++
  (List.finRange 12).map Scalars.Block047.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block042.checked j
  · rw [← hj]; exact Scalars.Block043.checked j
  · rw [← hj]; exact Scalars.Block045.checked j
  · rw [← hj]; exact Scalars.Block046.checked j
  · rw [← hj]; exact Scalars.Block047.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(45,(99999999/100000000)), (107,(-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(357660023/100000000))], (1/3125000)⟩,
  ⟨#[(45,(49999999/100000000)), (46,(4330127/5000000)), (107,(-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(-26854859/10000000))], (1/3125000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨349, r"0RdA(0ssQt2L%KJG(,sq0]_E5Er0+3ank(f$lHh*s8SmTJ%_AI1J;k6pbvQ]3IO%c=SqP~cE$kpT(n4;F(awxzE!sr@6o!T2eCt[0DA_!PzSLEbO3u8;iPszapMPD*+hOu5&0MdaG(!nwP*u2S~O2Rqp^0nv$q?E0quF?6b$=~4#(gxAV40+VUz*w@Mo5,I9A30Tq$Vr10FkHg~_6henSyh0qlV7Kpxlxi~-STNR4!=x%uf!HzYD6jA~q^hja89-2-lVZwdhR@W+-^2fWGv0DFi~KnJ,6VW[YvicojIJ.ww11KmP?fIZkKC.EQXv4B0[+Eh/K1gO[@"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(99999999/100000000)), (107,(-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(357660023/100000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((357660023/100000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2)))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block007.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (5663/100000) (13613/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 5) (H:=H) (.inner 2) (Scalars.Block700.checked 5) (by rw [show (Scalars.Block700.entry 5).cert.lower = ((5663/100000) : ℚ) by rfl, show (Scalars.Block700.entry 5).cert.upper = ((13613/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 5).x = ((99999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 5).y = (0 : ℚ) by rfl, show (Scalars.Block700.entry 5).intercept = ((36465267828822421947427176378090954129493101501714256706841729203244353019085933957673847000184119985305453708456623238361/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 5).slope = ((-357660023/100000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(45,(49999999/100000000)), (46,(4330127/5000000)), (107,(-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)), (140,(-26854859/10000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))+(((-26854859/10000000) : ℚ) : ℝ)*((Contraction.Ray.rad (P:=P) (.inner 2))*(Contraction.Ray.phase H (.inner 2))))))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block007.phase2 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 2))∈Set.Icc (5663/100000) (13613/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have h := Contraction.AngularSector.Tangent.sound (Scalars.Block700.entry 6) (H:=H) (.inner 2) (Scalars.Block700.checked 6) (by rw [show (Scalars.Block700.entry 6).cert.lower = ((5663/100000) : ℚ) by rfl, show (Scalars.Block700.entry 6).cert.upper = ((13613/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 2) : Ray).knot = (.site 1) by decide] at h
  rw [show (Scalars.Block700.entry 6).x = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).y = ((4330127/5000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).intercept = ((64523155927124394223399937395096475938796401902891772500829709892492186061750406119774692760293746557466126918009595239377/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) by rfl, show (Scalars.Block700.entry 6).slope = ((26854859/10000000) : ℚ) by rfl] at h
  norm_num at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_14 H prior, row_18 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block094
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block095
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block043.entry ++
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block047.entry ++
  (List.finRange 12).map Scalars.Block048.entry ++
  (List.finRange 12).map Scalars.Block049.entry ++
  (List.finRange 12).map Scalars.Block050.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block043.checked j
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block047.checked j
  · rw [← hj]; exact Scalars.Block048.checked j
  · rw [← hj]; exact Scalars.Block049.checked j
  · rw [← hj]; exact Scalars.Block050.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨365, r"0RdA(0RRH+2L%KJMO6t10su54BY*%.SAx&S.K9@i9;#:E7,4+CF9q-75Figr(FFi]9*igh0Q7,CPzR+7iGV#Y%c?[0701BHyu!.[aRbK#-/YF:1Oe%Vkf0Ax)dc]0$k:.zk+GRm85xyNGQ5?~]EqWWFbA]3*pZRrX;ZWf)qwzd9.V3@0QI3jFbA#*wNIh3xcV6xoLRNzD0t^1*YNaSfIT;86anl2AfOLo*=Xam9;&QQ0QR9kRQ5I^S;pwI&n)WnHavDaE&~4+0D5@PQ~~S_uuuoI;ZSXP4]#I#0DF+2r~_-vu%Hic3/]x+aF+#scr**u2fY^PfIaX~01"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block095
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block096
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block044.entry ++
  (List.finRange 12).map Scalars.Block045.entry ++
  (List.finRange 12).map Scalars.Block050.entry ++
  (List.finRange 12).map Scalars.Block051.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block044.checked j
  · rw [← hj]; exact Scalars.Block045.checked j
  · rw [← hj]; exact Scalars.Block050.checked j
  · rw [← hj]; exact Scalars.Block051.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩,
  ⟨#[(22,(8512043/1000000)), (246,-1)], (-736859/250000)⟩,
  ⟨#[(22,(494351/50000)), (246,-1)], (-1439299/500000)⟩,
  ⟨#[(22,(1448953/125000)), (246,-1)], (-174151/62500)⟩,
  ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-3003447/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (245,-1)], (-2617649/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-5221809/14000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (245,-1)], (-2589271/7000000)⟩,
  ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (245,-1)], (-510717/1400000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (245,1)], (-2867649/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (245,1)], (-5721809/14000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (245,1)], (-2839271/7000000)⟩,
  ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (245,1)], (-560717/1400000)⟩,
  ⟨#[(105,-1), (246,1), (258,-2)], 0⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨285, r"0RdA(0]]Y=2;z%TGBX;s0]~V,-]kApuvM^Zpg&cFxHueO(O^$Gv].1!Xpus79)$gsM2!bg!GJs4EHzP~/#SZA+oB*2J9tz92XBgis]rsoAG*d?9u7ECLZA,ej8p-K-/zDB#EMg[r9Xw+.H6L&7CNx,bjR;r9ncU50C!.PQ~_.Fihw(i[Y-D@vY9LwFiH]yQWON;76oBYKxA,Q],?djG7dZ3Fb8[etiph_]g0t=L-:Hq3V/JDwlD]DfdohW4EzZE06S5%A!QyCeRw_#@2B;Lge4w*F)aY@+Au=m/v;b;%Dg_/0D2pGEcNx@7wB#4DP]p^L,H0N1#8~"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩ := by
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

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩ := by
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

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(8512043/1000000)), (246,-1)], (-736859/250000)⟩ := by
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

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(494351/50000)), (246,-1)], (-1439299/500000)⟩ := by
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

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(22,(1448953/125000)), (246,-1)], (-174151/62500)⟩ := by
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

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(-6/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-3003447/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t1 H]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (245,-1)], (-2617649/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+((((-1/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer))))))))))))))))≤(((-2617649/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 32 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((108193/500000) : ℚ) : ℝ)-((0 : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(1/10)), (245,-1)], (-5221809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(21/100)), (245,-1)], (-2589271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(1/7)), (1,(1/7)), (2,(-6/7)), (3,(-6/7)), (4,(-5/7)), (5,(-5/7)), (6,(-4/7)), (7,(-4/7)), (8,(-3/7)), (9,(-3/7)), (10,(-2/7)), (11,(-2/7)), (12,(-1/7)), (13,(-1/7)), (22,(13/40)), (245,-1)], (-510717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t2 H]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (245,1)], (-2867649/7000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer))))))))))))))))≤(((-2867649/7000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 32 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((108193/500000) : ℚ) : ℝ)-((0 : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(1/10)), (245,1)], (-5721809/14000000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(21/100)), (245,1)], (-2839271/7000000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(0,(-1/7)), (1,(-1/7)), (2,(-1/7)), (3,(-1/7)), (4,(-2/7)), (5,(-2/7)), (6,(-3/7)), (7,(-3/7)), (8,(-4/7)), (9,(-4/7)), (10,(-5/7)), (11,(-5/7)), (12,(-6/7)), (13,(-6/7)), (22,(13/40)), (245,1)], (-560717/1400000)⟩ := by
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
  linarith only [h,cap,Frame.Block007.t14 H]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(105,-1), (246,1), (258,-2)], 0⟩ := by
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

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_22 H, row_23 H, row_24 H, row_25 H, row_26 H, row_27 H, row_28 H, row_29 H, row_30 H, row_31 H, row_32 H, row_33 H, row_34 H, row_35 H, row_36 H, row_44 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block096
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block097
open DiskCovering.Geometry.Basic (dot length sqNorm)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(24,1), (26,1), (28,1), (122,1), (259,1)], (3/2)⟩,
  ⟨#[(31,(16/21)), (123,(16/21)), (125,(16/21))], (97/49)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨876, r"0RdA(0]]l:2nPlPG(]W/0svJq$ADmWiZi3D3cL^;K*KtQ[d?Eo1VA!S16~Tge;D2y:nikNgaPPnth3kG2rr;x#9lEJqM/B*V#[~F!t((,0rm#zbMLPRFQk6kG.X7Vct5W?J!wCE(a7L(3[N4x(U1vQU.0Zdb$Gx4QZhAhS0RX~z)qaA1mXj!P9QtD&pHM[AANW~M*8r8dNdx5twNFI0F?0Z2_B9BBOqbGAWV([Sqw+DPA9kt?q-UdNguY@z$X^Jo*jWb)B#-_6pe^2Sj!b?pDu#WFsyL#=gO-b4Msx^RVAXk5E9G+[hP$r2Y?lxFiav6#$YEH0XRX=u+)82DN_%*Cm?Ok[Do6d?%ssT1RaqC$k/KjsI/Fi2+6/sJ,7tonm^q.kO^/jKu$1G1m?_;P9bBY.[_wwz$dr@)rI1VC3HC,Q31@B2oFvI1_s6_Ivj^:Emin::TnaQ;g2P_kQ0aw(u*]Km.dJ+R3Q-n.Ofg*z8,[MfS#_uEG@]!%WxBjFh9$yP+/7a!C!_:u(j3@1o?-DPq+l)DnL#kkVPRHKu$1E1m?_ie-](q6+y0~a1x-[0Xc:)3,;S"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(24,1), (26,1), (28,1), (122,1), (259,1)], (3/2)⟩ := by
  have key : P.row=20 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 8+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 9))))≤(((3/2) : ℚ) : ℝ)
  push_cast
  have h := ((DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).2 mark).spokes
  simp only [Fin.sum_univ_five] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 0 = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 2 = (8 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 3 = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner20 4 = (9 : Fin 10) by decide] at h
  linarith only [h]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) :
    Contraction.Replay.paid (coordinates H Frame.Block007.cols) ⟨#[(31,(16/21)), (123,(16/21)), (125,(16/21))], (97/49)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+(((16/21) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8))≤(((97/49) : ℚ) : ℝ)
  push_cast
  have h := barycenter H (.central 3) 2 3 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (0,(-99999999/100000000)) 0 (6/7) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1)
  dsimp only [dot,baryOffset] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked ⟨row_3 H, row_22 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block097
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block098
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨944, r"0RdA(0]]oG2nPlPL]%IL0RUA)7Xe?p?5XKZNd30keRx0=z_+~nt*b%)oO-;fql7pkJ0pxZw%]hTO,l.)V$;T)0Gcg(HuaUg:%swa+tym?0XQGf1mXcVAM2sIzJI:FgB*aEM+k6607)ov0U,e=9FX2v.p2Qy?4vEqhZJa0I,CU2H%/RXOkonRF#+3v*0r@)FofIIq-AszZW~6S0Gh$9ZMx_csA7?op[:6#n;Uo9Vghu4h#lMl6Xnne2]-abB-Yv+ZvfyRAvE-01RTIj1lJ9tHjr!@tp]3.xCxe]3B/e:-k0@zymA~y-eeX~gfSrm5GJ$)o11VF+Mr6;sN?[0XgQ9.K$c(.1#3V?I-sI76SxG,LhbF;0XP7]7(][DhmqKICg67,n1Gz%EG#R41mX?*L&(M;*!(@?X8^]ZxCF!ua1#(6FU6&$Ob)?VKZntj]_=Apvw)fa+yY@)xCw^3m,6D[a8=A*1knc!6A%,eLQwCZkO[ooBB3LvhzLDk#U9%h)HIA;5/b0zNI-rkAp_D_gb8f]$!g#P82/b6Ku(Yoku!iyZnXh3()#d!Aps^W1O%K12lF"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .paired Frame.Block007.before Frame.Block007.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block007.cols Frame.Block007.before Frame.Block007.other
      .paired sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block007.cols Frame.Block007.before Frame.Block007.other
    sectors itemsPayload manualRows prior (Frame.Block007.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block098
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block099
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(1,1)], (75789/1000000)⟩,
  ⟨#[(1,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (22,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(5,1), (17,(1/10))], (76823/1000000)⟩,
  ⟨#[(5,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(7,1), (18,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (19,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (19,(13/40))], (171299/2000000)⟩,
  ⟨#[(10,1), (20,(1/10))], (76823/1000000)⟩,
  ⟨#[(10,1), (20,(21/100))], (80157/1000000)⟩,
  ⟨#[(10,1), (20,(13/40))], (171299/2000000)⟩,
  ⟨#[(12,1), (21,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (22,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1)], (108193/500000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(1/5))], (218313/1000000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(21/50))], (112247/500000)⟩,
  ⟨#[(0,1), (1,1), (14,1), (15,1), (22,(13/20))], (23469/100000)⟩,
  ⟨#[(25,(145959/200000)), (26,-1)], (30039/100000)⟩,
  ⟨#[(25,(125257/125000)), (26,-1)], (553271/1000000)⟩,
  ⟨#[(31,(222861/500000)), (32,-1)], (6519/100000)⟩,
  ⟨#[(31,(132629/250000)), (32,-1)], (64623/500000)⟩,
  ⟨#[(33,(222861/500000)), (34,-1)], (6519/100000)⟩,
  ⟨#[(33,(132629/250000)), (34,-1)], (64623/500000)⟩,
  ⟨#[(35,(222861/500000)), (36,-1)], (6519/100000)⟩,
  ⟨#[(35,(132629/250000)), (36,-1)], (64623/500000)⟩,
  ⟨#[(37,(222861/500000)), (38,-1)], (6519/100000)⟩,
  ⟨#[(37,(132629/250000)), (38,-1)], (64623/500000)⟩,
  ⟨#[(39,(222861/500000)), (40,-1)], (6519/100000)⟩,
  ⟨#[(39,(132629/250000)), (40,-1)], (64623/500000)⟩,
  ⟨#[(26,1), (28,1), (32,1), (34,1), (36,1), (38,1), (40,1)], 2⟩,
  ⟨#[(2,1), (3,1), (16,(3/4)), (29,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(1/2)), (33,(-1/10))], (84169/1000000)⟩,
  ⟨#[(6,1), (7,1), (18,(3/4)), (33,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (18,1), (33,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (19,(3/4)), (35,(-1/10))], (3017/31250)⟩,
  ⟨#[(8,1), (9,1), (19,1), (35,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,(1/2)), (37,(-1/10))], (84169/1000000)⟩,
  ⟨#[(10,1), (11,1), (20,1), (37,(-1/10))], (111709/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(1/2)), (39,(-1/10))], (84169/1000000)⟩,
  ⟨#[(12,1), (13,1), (21,(3/4)), (39,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (21,1), (39,(-1/10))], (111709/1000000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 282))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired) (_prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) data := by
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
    change ((1 : ℚ) : ℝ)*P.Y 0≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+((0 : ℚ) : ℝ)/2*P.arc 0 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 0 false
    rw [sameArc] at h
    push_cast at h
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
    change (((1 : ℚ) : ℝ)*P.Y 0+(((13/40) : ℚ) : ℝ)*P.arc 7)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 0 false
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
    change (((1 : ℚ) : ℝ)*P.Y 2+(((1/10) : ℚ) : ℝ)*P.arc 2)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 2 false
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
    change (((1 : ℚ) : ℝ)*P.Y 3+(((21/100) : ℚ) : ℝ)*P.arc 3)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 3 false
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
    change (((1 : ℚ) : ℝ)*P.Y 4+(((13/40) : ℚ) : ℝ)*P.arc 4)≤(((171299/2000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
      exact P.half_price 3 rfl 4 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1/10) : ℚ) : ℝ)*P.arc 5)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 5 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((21/100) : ℚ) : ℝ)*P.arc 5)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 5 true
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1/10) : ℚ) : ℝ)*P.arc 6)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 6 true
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7)))≤(((108193/500000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((108193/500000) : ℚ) : ℝ) := by
      exact P.dual_price 32 0 marked true rfl
    rw [sameArc] at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+(((13/20) : ℚ) : ℝ)*P.arc 7))))≤(((23469/100000) : ℚ) : ℝ)
    push_cast
    have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
      exact P.dual_price 35 0 marked true rfl
    rw [sameArc] at h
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
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7))))))≤((2 : ℚ) : ℝ)
    push_cast
    linarith only [rim]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/4) : ℚ) : ℝ)*P.arc 1+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((3/4) : ℚ) : ℝ)*P.arc 1-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((72139/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.arc 3+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((111709/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block099
end
