module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block010
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block003.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block003.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨429, r"0RdA(0]]c92;qrPGc+6+0svMsO9gOni=vFLIPz+)1Cl6!fH?X#r~]L#s(;9q[lth&E_DQji?iZ1UeOQ(dNq~MX;F2_?l3(tUbl%(UJvu&ydVePwR..d!%I6BGsFUf2d)nmpI/=O2h3M#0;X?d71~$eERX[jvw;J-F--vxDgX^U/C7sz5P.oj02@_3[D9/e[fxEMayC!K1C;X^eRw_#qtCPbv-**jy1$&nLIlSP?@6=MpNI4^]SCck@+S.Tfyyv^R)9D27AxRmAj~cg-[Xp61~7p6@2B,#1pp7FhyW_w1@59LARGu4tpso-2q1h[[oWk02oHz]Ul3L+2jK_v0;CPJW)L3;4h,OHcpTNC-Y.Mh9uW,-Avk6b0bl^E*$7C6V_&:z2LuU,LSUgVX.$^qmIf!G7sGxwaeHQZ0f&~QV]u;aqM:]?0OD92Y?Yz31ad44Xw)zV2y,kACX@HoaK_Q3[?e/8g.Vn!KpdgT6##O=K~w;G#8p5XSy+St97%F%031"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block010
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block011
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0RRJm1q1?ELu3aA0svGaX9oaaBtrb/1JpC4PzS0gxS$VMJ%K.ToK7Nuk)9hhJuyHY0D6Le3IO#**AxNk2e2puAP,GYu6%U%@SFD,0q;2+8^HUZy5.M=LEcaYoznn#o)?qz2ZROapbtzy%gwX8Wz3Ho9=;M_fIZbf)c^?edvf)iK%SZ9@S67)0q&]*r~_j#:$mLg0[(6&rXT~tiQP~Kr/^Vt0pS699uUuvJLgoue1Esa06ZW+7yx=J]Qs^u0C+*3ssQ&;&/djh1BZ"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block011
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block012
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block000.entry ++
  (List.finRange 12).map Scalars.Block003.entry ++
  (List.finRange 12).map Scalars.Block004.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block000.checked j
  · rw [← hj]; exact Scalars.Block003.checked j
  · rw [← hj]; exact Scalars.Block004.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨377, r"0RdA(0]]Z~2L/TMG&Bha0su8bmInX=8YGS*FUS2pY=*LwPz(I]$?hp!fT#nW.V8Rn2P7&0fH?TxlmW?L8ZNB$atUBoPyxXMBA?aHk[(_Q9GIvB?3Pd777byl91w3I0CU*=r~]A]g+LsLCMp2rIYCedc?)!/%L/gB4hSQVfH_-7DgfuQ5l]yppIQJppJD4ckboccxb~icr4+jl1CYsedFnABi;sX;!xvmpmlXhV9Kfgp0OmzNYMxfcap#n=Dmi0U[W(9Q+.r&IL-/X.ET9f,&I*7z4s/uj069#c/6;)Yg6_?/j9*+@;Ti7:3/lE"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block012
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block013
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block001.entry ++
  (List.finRange 12).map Scalars.Block002.entry ++
  (List.finRange 12).map Scalars.Block003.entry ++
  (List.finRange 12).map Scalars.Block004.entry ++
  (List.finRange 12).map Scalars.Block005.entry ++
  (List.finRange 12).map Scalars.Block006.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block001.checked j
  · rw [← hj]; exact Scalars.Block002.checked j
  · rw [← hj]; exact Scalars.Block003.checked j
  · rw [← hj]; exact Scalars.Block004.checked j
  · rw [← hj]; exact Scalars.Block005.checked j
  · rw [← hj]; exact Scalars.Block006.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨377, r"0RdA(0RRH^2L/TMGi3.~0su2K+W[PzX%i(%p9Os:O8k+;4l./J7t,Wl9^hQTL;8_HISD[.8wU~q9~Izt99*$V-ZO%Hk0bzcOVIK+U,Fhd$N/Rq-PyDsZ4CZvT4diXPolnBEq,X[(bksb(ez)3oWcO)Ie=4G1CTm?068.L]y2:;IDJ+EA*SU[GZg=Hb3srC2Q;J]0CQnb1!#L==%C6tp4*kQvD5*^%bh;R9LdxH0nHsiHQaHK2i--U9Bx;Dkx&OXIu!tObFokdczt95@*lyoTb8vEQ~_QinE)L0LdRc+%_9P$bMfZo4nS1?0mv$#fH;@NPzNEZ$N/O-ER~AB)W@*%K7Vdr1xt"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block013
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block014
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block006.entry ++
  (List.finRange 12).map Scalars.Block007.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block006.checked j
  · rw [← hj]; exact Scalars.Block007.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩,
  ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩,
  ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩,
  ⟨#[(0,(1/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1090763/3000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1845061/6000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (245,-1)], (-913259/3000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(13/40)), (245,-1)], (-179593/600000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(1/10)), (245,1)], (-2845061/6000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (245,1)], (-1413259/3000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(13/40)), (245,1)], (-279593/600000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (14,-1), (22,(1/10)), (245,1)], (-1590763/3000000)⟩,
  ⟨#[(107,-1), (246,1), (258,-2)], 0⟩,
  ⟨#[(24,1), (26,1), (28,1), (30,1), (124,1), (259,1)], 2⟩,
  ⟨#[(32,1), (42,1), (126,1), (134,1), (261,1), (263,1)], 2⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨275, r"0RdA(0]]Y(2nGcNGcz0t0]~MrlA&OCGDe%*Q!k-E+k0~MFW^r(LqQ,/ki-nnFqRO*9B3bvy@Znw56H*5i~,)X7],C&W7R^gzF[2CCF;i=0WaCWnEn/uU[s3=JEf!z0Phlj%2Kun+tyX[uLuLsZ&@!r1W-c;NU#-,5DR*T5QL+zCMBRA[tW_^:%stfnivJU7Fj=~(;__85L$pcq(BbDyg,fe[ugyG#~3okLIv(X1&AHKYyoTl0LuUsX3PTE%W~u(HwRcUAOo/jOn;sY2M^$zQ)uW1hew8x5T?J))ejHLFn__htqi.8d2T[hfvg:TJg^WiK,LPl2-#:"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block000.before Frame.Block000.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 264))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block000.cols Frame.Block000.before Frame.Block000.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(548537/200000)), (246,-1)], (-39419/12500)⟩ := by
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

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(21207/4000)), (246,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(22,(3550983/500000)), (246,-1)], (-47058/15625)⟩ := by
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

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(-5/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1090763/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((-5/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))≤(((-1090763/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 1 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 25 0 .D rfl
  change DiskCovering.Energy.SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t1 H]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(1/10)), (245,-1)], (-1845061/6000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((1/10) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))≤(((-1845061/6000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 33 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (245,-1)], (-913259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((21/100) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))≤(((-913259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(13/40)), (245,-1)], (-179593/600000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((13/40) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))≤(((-179593/600000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 35 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t2 H]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(1/10)), (245,1)], (-2845061/6000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-2845061/6000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 33 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((218313/1000000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (245,1)], (-1413259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-1413259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(13/40)), (245,1)], (-279593/600000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((13/40) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-279593/600000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 35 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((23469/100000) : ℚ) : ℝ)-(((13/20) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t14 H]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (14,-1), (22,(1/10)), (245,1)], (-1590763/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((((1/10) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer))))))))))))))))))≤(((-1590763/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 15 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 25 0 .D rfl
  change DiskCovering.Energy.SupportCapacity.D U (P.arc 0)≤(((53079/500000) : ℚ) : ℝ)-(((1/5) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block000.t15 H]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(107,-1), (246,1), (258,-2)], 0⟩ := by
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

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(24,1), (26,1), (28,1), (30,1), (124,1), (259,1)], 2⟩ := by
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 8+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 9)))))≤((2 : ℚ) : ℝ)
  push_cast
  have h := (DiskCovering.N25.Lower.B16.Plane.Faces.row17 P key mark).2.spokes
  simp only [Fin.sum_univ_six] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 0 = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 2 = (8 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 3 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 4 = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 5 = (9 : Fin 10) by decide] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block000.cols) ⟨#[(32,1), (42,1), (126,1), (134,1), (261,1), (263,1)], 2⟩ := by
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  rw [Contraction.Advance.paid_iff]
  change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 8+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 8+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 9+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 7 9)))))≤((2 : ℚ) : ℝ)
  push_cast
  have h := (DiskCovering.N25.Lower.B16.Plane.Faces.row17 P key mark).2.rim
  simp only [Fin.sum_univ_six] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 1) = (8 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 2) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 3) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 4) = (9 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 (finRotate 6 5) = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 0 = (1 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 2 = (8 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 3 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 4 = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.corner17 5 = (9 : Fin 10) by decide] at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 8 6] at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 9 1] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block000.cols Frame.Block000.before Frame.Block000.other
    sectors itemsPayload manualRows prior (Frame.Block000.other_actual H prior)
    sectors_checked items_checked ⟨row_2 H, row_3 H, row_4 H, row_5 H, row_6 H, row_7 H, row_8 H, row_9 H, row_10 H, row_11 H, row_12 H, row_22 H, row_40 H, row_41 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block014
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block015
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1)], (-770479/2500000)⟩,
  ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩,
  ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩,
  ⟨#[(75,(4330127/5000000)), (76,(49999999/100000000)), (89,(-4330127/5000000)), (90,(-49999999/100000000))], 1⟩,
  ⟨#[(47,(49999999/100000000)), (48,(-4330127/5000000)), (49,(-49999999/100000000)), (50,(4330127/5000000))], 1⟩,
  ⟨#[(49,(4330127/5000000)), (50,(49999999/100000000)), (51,(-4330127/5000000)), (52,(-49999999/100000000))], 1⟩,
  ⟨#[(51,(4330127/5000000)), (52,(-49999999/100000000)), (53,(-4330127/5000000)), (54,(49999999/100000000))], 1⟩,
  ⟨#[(53,(35355339/50000000)), (54,(35355339/50000000)), (55,(-35355339/50000000)), (56,(-35355339/50000000))], 1⟩,
  ⟨#[(59,(1617619/6250000)), (60,(48296291/50000000)), (61,(-1617619/6250000)), (62,(-48296291/50000000))], 1⟩,
  ⟨#[(61,(-4330127/5000000)), (62,(49999999/100000000)), (63,(4330127/5000000)), (64,(-49999999/100000000))], 1⟩,
  ⟨#[(63,(-35355339/50000000)), (64,(35355339/50000000)), (65,(35355339/50000000)), (66,(-35355339/50000000))], 1⟩,
  ⟨#[(65,(-4330127/5000000)), (66,(-49999999/100000000)), (67,(4330127/5000000)), (68,(49999999/100000000))], 1⟩,
  ⟨#[(69,(-49999999/100000000)), (70,(-4330127/5000000)), (71,(49999999/100000000)), (72,(4330127/5000000))], 1⟩,
  ⟨#[(23,-2), (43,(-1617619/6250000)), (44,(-48296291/50000000)), (47,(1617619/6250000)), (48,(48296291/50000000))], 0⟩,
  ⟨#[(25,-2), (43,(49999999/100000000)), (44,(-4330127/5000000)), (51,(-49999999/100000000)), (52,(4330127/5000000))], 0⟩,
  ⟨#[(27,-2), (43,(49999999/100000000)), (44,(4330127/5000000)), (67,(-49999999/100000000)), (68,(-4330127/5000000))], 0⟩,
  ⟨#[(29,-2), (43,(-1617619/6250000)), (44,(48296291/50000000)), (71,(1617619/6250000)), (72,(-48296291/50000000))], 0⟩,
  ⟨#[(0,(18359/3125)), (22,(3017133/500000)), (107,-1)], (-14446/15625)⟩,
  ⟨#[(43,(-99999999/100000000)), (107,(19871089/20000000))], (1/3125000)⟩,
  ⟨#[(2,(16799381/250000)), (16,(6151583/200000)), (109,-1)], (1032333/250000)⟩,
  ⟨#[(1,(139174527/1000000)), (22,(7805521/250000)), (109,-1)], (576039/62500)⟩,
  ⟨#[(16,(494351/50000)), (110,-1)], (-939299/500000)⟩,
  ⟨#[(4,(24836177/1000000)), (17,(9903597/1000000)), (111,-1)], (316953/1000000)⟩,
  ⟨#[(4,(17185997/1000000)), (17,(10986473/1000000)), (111,-1)], (-8049/62500)⟩,
  ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (111,-1)], (23321/200000)⟩,
  ⟨#[(17,(3550983/500000)), (112,-1)], (-31433/15625)⟩,
  ⟨#[(0,(13757049628645569891/12531266735076964000)), (1,(13757049628645569891/12531266735076964000)), (2,(13757049628645569891/12531266735076964000)), (3,(13757049628645569891/12531266735076964000)), (4,(13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/3132816683769241000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/6265633367538482000)), (9,(-13757049628645569891/6265633367538482000)), (10,(-13757049628645569891/12531266735076964000)), (11,(-13757049628645569891/12531266735076964000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (112,(41707387/50000000))], (-55570206219924138894563/62656333675384820000000)⟩,
  ⟨#[(0,(9888276407295826923/6265633367538482000)), (1,(9888276407295826923/6265633367538482000)), (2,(9888276407295826923/6265633367538482000)), (3,(9888276407295826923/6265633367538482000)), (4,(9888276407295826923/3132816683769241000)), (5,(-9888276407295826923/1566408341884620500)), (6,(-29664829221887480769/6265633367538482000)), (7,(-29664829221887480769/6265633367538482000)), (8,(-9888276407295826923/3132816683769241000)), (9,(-9888276407295826923/3132816683769241000)), (10,(-9888276407295826923/6265633367538482000)), (11,(-9888276407295826923/6265633367538482000)), (53,(4330127/5000000)), (54,(-49999999/100000000)), (112,(4143597/6250000))], (-7988538738923475042239/6265633367538482000000)⟩,
  ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩,
  ⟨#[(6,(65864333/1000000)), (18,(26753721/1000000)), (113,-1)], (479789/125000)⟩,
  ⟨#[(5,(139174527/1000000)), (17,(7805521/250000)), (113,-1)], (576039/62500)⟩,
  ⟨#[(5,(32358307/500000)), (17,(22635581/1000000)), (113,-1)], (3571309/1000000)⟩,
  ⟨#[(5,(28731061/200000)), (17,(4123527/100000)), (113,-1)], (9929177/1000000)⟩,
  ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (115,-1)], (37707/20000)⟩,
  ⟨#[(8,(21311067/500000)), (19,(11555459/500000)), (115,-1)], (2090733/1000000)⟩,
  ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (115,-1)], (37707/20000)⟩,
  ⟨#[(59,(99999999/100000000)), (115,(49716043/50000000))], (1/3125000)⟩,
  ⟨#[(19,(8512043/1000000)), (116,-1)], (-486859/250000)⟩,
  ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (117,-1)], (3571309/1000000)⟩,
  ⟨#[(10,(28731061/200000)), (20,(4123527/100000)), (117,-1)], (9929177/1000000)⟩,
  ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (117,-1)], (479789/125000)⟩,
  ⟨#[(20,(3550983/500000)), (118,-1)], (-31433/15625)⟩,
  ⟨#[(0,(-13757049628645569891/12531266735076964000)), (1,(-13757049628645569891/12531266735076964000)), (2,(-13757049628645569891/12531266735076964000)), (3,(-13757049628645569891/12531266735076964000)), (4,(-13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/6265633367538482000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/3132816683769241000)), (9,(-13757049628645569891/3132816683769241000)), (10,(-13757049628645569891/2506253347015392800)), (11,(13757049628645569891/12531266735076964000)), (65,(35355339/50000000)), (66,(35355339/50000000)), (118,(41707387/50000000))], (-124355454363151988349563/62656333675384820000000)⟩,
  ⟨#[(0,(-34000113179324787813/62656333675384820000)), (1,(-34000113179324787813/62656333675384820000)), (2,(-34000113179324787813/62656333675384820000)), (3,(-34000113179324787813/62656333675384820000)), (4,(-34000113179324787813/31328166837692410000)), (5,(-34000113179324787813/31328166837692410000)), (6,(-102000339537974363439/62656333675384820000)), (7,(-102000339537974363439/62656333675384820000)), (8,(-34000113179324787813/15664083418846205000)), (9,(-34000113179324787813/15664083418846205000)), (10,(-34000113179324787813/12531266735076964000)), (11,(34000113179324787813/62656333675384820000)), (65,(49999999/100000000)), (66,(4330127/5000000)), (118,(47423709/50000000))], (-1536702614115273031705601/1566408341884620500000000)⟩,
  ⟨#[(12,(17607753/1000000)), (21,(13096319/1000000)), (119,-1)], (-3693/500000)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 284))) (data) = true := by
  decide +kernel

private theorem row_1 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(55,(-1617619/6250000)), (56,(48296291/50000000)), (87,(1617619/6250000)), (88,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 5) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(-4330127/5000000)), (60,(-49999999/100000000)), (87,(4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(75,(4330127/5000000)), (76,(-49999999/100000000)), (87,(-4330127/5000000)), (88,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(-4330127/5000000)), (60,(49999999/100000000)), (89,(4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(63,(-1617619/6250000)), (64,(-48296291/50000000)), (89,(1617619/6250000)), (90,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(75,(4330127/5000000)), (76,(49999999/100000000)), (89,(-4330127/5000000)), (90,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(47,(49999999/100000000)), (48,(-4330127/5000000)), (49,(-49999999/100000000)), (50,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 1)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 1)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 1)) (point H (.witness (.outer 1))) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 1) 1 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(49,(4330127/5000000)), (50,(49999999/100000000)), (51,(-4330127/5000000)), (52,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 1))).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 1))) (point H (.site 2)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(51,(4330127/5000000)), (52,(-49999999/100000000)), (53,(-4330127/5000000)), (54,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 2)) (point H (.witness (.outer 2))) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 2) 2 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(53,(35355339/50000000)), (54,(35355339/50000000)), (55,(-35355339/50000000)), (56,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 3)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 2))) (point H (.site 3)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.outer 2) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(1617619/6250000)), (60,(48296291/50000000)), (61,(-1617619/6250000)), (62,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 4)) (point H (.witness (.outer 4))) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 4) 4 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(61,(-4330127/5000000)), (62,(49999999/100000000)), (63,(4330127/5000000)), (64,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 4))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 4))) (point H (.site 5)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.outer 4) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(63,(-35355339/50000000)), (64,(35355339/50000000)), (65,(35355339/50000000)), (66,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.site 5)) (point H (.witness (.outer 5))) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) ((show sqDist _ _≤1 by rw [sqDist_swap]; exact rod H (.outer 5) 5 (by decide +kernel)))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(65,(-4330127/5000000)), (66,(-49999999/100000000)), (67,(4330127/5000000)), (68,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 5))) (point H (.site 6)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.outer 5) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(69,(-49999999/100000000)), (70,(-4330127/5000000)), (71,(49999999/100000000)), (72,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 6))).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 7)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 7)).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.outer 6))) (point H (.site 7)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.outer 6) 7 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(23,-2), (43,(-1617619/6250000)), (44,(-48296291/50000000)), (47,(1617619/6250000)), (48,(48296291/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 1)).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.site 1)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) 0 1
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(25,-2), (43,(49999999/100000000)), (44,(-4330127/5000000)), (51,(-49999999/100000000)), (52,(4330127/5000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) 0 2
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_18 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(27,-2), (43,(49999999/100000000)), (44,(4330127/5000000)), (67,(-49999999/100000000)), (68,(-4330127/5000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) 0 6
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_19 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(29,-2), (43,(-1617619/6250000)), (44,(48296291/50000000)), (71,(1617619/6250000)), (72,(-48296291/50000000))], 0⟩ := by
  rw [Contraction.Advance.paid_iff]
  change (((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 7)).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 7)).2))))≤((0 : ℚ) : ℝ)
  push_cast
  have h := half_projection H ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) 0 7
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_20 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(18359/3125)), (22,(3017133/500000)), (107,-1)], (-14446/15625)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((18359/3125) : ℚ) : ℝ)*P.X 0+((((3017133/500000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))))≤(((-14446/15625) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 0 false 17
  change (((14446/15625) : ℚ) : ℝ)+(((3017133/500000) : ℚ) : ℝ)*P.arc 0+(((18359/3125) : ℚ) : ℝ)*P.X 0≤(Contraction.Ray.rad (P:=P) (.inner 0)) at h
  rw [sameSupport] at h
  push_cast at h
  linarith only [h]

private theorem row_21 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(43,(-99999999/100000000)), (107,(19871089/20000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-99999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).1+(((19871089/20000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase0 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 0))∈Set.Icc (-113/6250) (113/6250) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨16,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 0))∈Set.Icc (((118429/100000) : ℚ) : ℝ) (((18631/12500) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (118429/100000)≤(Contraction.Ray.rad (P:=P) (.inner 0)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 0) (Scalars.Block007.entry 4) (Scalars.Block007.checked 4) zlow (by rw [show (Scalars.Block007.entry 4).lo = ((-113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).hi = ((113/6250) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 0) : Ray).knot = (.site 0) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 4).x = ((99999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 4).y = (0 : ℚ) by rfl, show (Scalars.Block007.entry 4).lo = ((-113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).hi = ((113/6250) : ℚ) by rfl, show (Scalars.Block007.entry 4).first = ((19871089/20000000) : ℚ) by rfl, show (Scalars.Block007.entry 4).last = ((19871089/20000000) : ℚ) by rfl, show min ((19871089/20000000) : ℚ) ((19871089/20000000) : ℚ) = ((19871089/20000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t0 H]

private theorem row_22 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(2,(16799381/250000)), (16,(6151583/200000)), (109,-1)], (1032333/250000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((16799381/250000) : ℚ) : ℝ)*P.X 1+((((6151583/200000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))))≤(((1032333/250000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 1 false 46
  change (((-1032333/250000) : ℚ) : ℝ)+(((6151583/200000) : ℚ) : ℝ)*P.arc 1+(((16799381/250000) : ℚ) : ℝ)*P.X 1≤(Contraction.Ray.rad (P:=P) (.inner 2)) at h
  push_cast at h
  linarith only [h]

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(1,(139174527/1000000)), (22,(7805521/250000)), (109,-1)], (576039/62500)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((139174527/1000000) : ℚ) : ℝ)*P.Y 0+((((7805521/250000) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2))))≤(((576039/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 1 true 23
  change (((-576039/62500) : ℚ) : ℝ)+(((7805521/250000) : ℚ) : ℝ)*P.arc 0+(((139174527/1000000) : ℚ) : ℝ)*P.Y 0≤(Contraction.Ray.rad (P:=P) (.inner 2)) at h
  rw [sameSupport] at h
  push_cast at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(16,(494351/50000)), (110,-1)], (-939299/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((494351/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)))≤(((-939299/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 1 40
  change (((439299/500000) : ℚ) : ℝ)+(((494351/50000) : ℚ) : ℝ)*P.arc 1+1≤(Contraction.Ray.rad (P:=P) (.inner 3)) at h
  push_cast at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(4,(24836177/1000000)), (17,(9903597/1000000)), (111,-1)], (316953/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((24836177/1000000) : ℚ) : ℝ)*P.X 2+((((9903597/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((316953/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 false 20
  change (((-316953/1000000) : ℚ) : ℝ)+(((9903597/1000000) : ℚ) : ℝ)*P.arc 2+(((24836177/1000000) : ℚ) : ℝ)*P.X 2≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(4,(17185997/1000000)), (17,(10986473/1000000)), (111,-1)], (-8049/62500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17185997/1000000) : ℚ) : ℝ)*P.X 2+((((10986473/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((-8049/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 false 27
  change (((8049/62500) : ℚ) : ℝ)+(((10986473/1000000) : ℚ) : ℝ)*P.arc 2+(((17185997/1000000) : ℚ) : ℝ)*P.X 2≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(3,(17985487/1000000)), (16,(756467/50000)), (111,-1)], (23321/200000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17985487/1000000) : ℚ) : ℝ)*P.Y 1+((((756467/50000) : ℚ) : ℝ)*P.arc 1+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))≤(((23321/200000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 2 true 43
  change (((-23321/200000) : ℚ) : ℝ)+(((756467/50000) : ℚ) : ℝ)*P.arc 1+(((17985487/1000000) : ℚ) : ℝ)*P.Y 1≤(Contraction.Ray.rad (P:=P) (.inner 4)) at h
  push_cast at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(17,(3550983/500000)), (112,-1)], (-31433/15625)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 2 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 2+1≤(Contraction.Ray.rad (P:=P) (.inner 5)) at h
  push_cast at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(13757049628645569891/12531266735076964000)), (1,(13757049628645569891/12531266735076964000)), (2,(13757049628645569891/12531266735076964000)), (3,(13757049628645569891/12531266735076964000)), (4,(13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/3132816683769241000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/6265633367538482000)), (9,(-13757049628645569891/6265633367538482000)), (10,(-13757049628645569891/12531266735076964000)), (11,(-13757049628645569891/12531266735076964000)), (53,(35355339/50000000)), (54,(-35355339/50000000)), (112,(41707387/50000000))], (-55570206219924138894563/62656333675384820000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 0+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 0+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 1+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 1+((((13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 2+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.Y 2+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.X 3+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.Y 3+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 4+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.Y 4+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 5+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 5+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((41707387/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5))))))))))))))))≤(((-55570206219924138894563/62656333675384820000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase5 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 5))∈Set.Icc (14101/50000) (15411/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := DiskCovering.N25.Lower.B16.Plane.Short.radius_min P 5
  norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Contraction.Ray.rad (P:=P) (.inner 5)) := by norm_num [Contraction.Ray.rad]; linarith only [rbase]
  have h := Contraction.AngularSector.affine H (.inner 5) (Scalars.Block007.entry 5) (Scalars.Block007.checked 5) zlow (by rw [show (Scalars.Block007.entry 5).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).hi = ((15411/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 5).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).y = ((35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).hi = ((15411/50000) : ℚ) by rfl, show (Scalars.Block007.entry 5).first = ((41707387/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 5).last = ((91325559/100000000) : ℚ) by rfl, show min ((41707387/50000000) : ℚ) ((91325559/100000000) : ℚ) = ((41707387/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t5 H]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(9888276407295826923/6265633367538482000)), (1,(9888276407295826923/6265633367538482000)), (2,(9888276407295826923/6265633367538482000)), (3,(9888276407295826923/6265633367538482000)), (4,(9888276407295826923/3132816683769241000)), (5,(-9888276407295826923/1566408341884620500)), (6,(-29664829221887480769/6265633367538482000)), (7,(-29664829221887480769/6265633367538482000)), (8,(-9888276407295826923/3132816683769241000)), (9,(-9888276407295826923/3132816683769241000)), (10,(-9888276407295826923/6265633367538482000)), (11,(-9888276407295826923/6265633367538482000)), (53,(4330127/5000000)), (54,(-49999999/100000000)), (112,(4143597/6250000))], (-7988538738923475042239/6265633367538482000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 0+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 0+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 1+((((9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 1+((((9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.X 2+((((-9888276407295826923/1566408341884620500) : ℚ) : ℝ)*P.Y 2+((((-29664829221887480769/6265633367538482000) : ℚ) : ℝ)*P.X 3+((((-29664829221887480769/6265633367538482000) : ℚ) : ℝ)*P.Y 3+((((-9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.X 4+((((-9888276407295826923/3132816683769241000) : ℚ) : ℝ)*P.Y 4+((((-9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.X 5+((((-9888276407295826923/6265633367538482000) : ℚ) : ℝ)*P.Y 5+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 2))).2+(((4143597/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5))))))))))))))))≤(((-7988538738923475042239/6265633367538482000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase5 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 5))∈Set.Icc (14101/50000) (15411/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := DiskCovering.N25.Lower.B16.Plane.Short.radius_min P 5
  norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Contraction.Ray.rad (P:=P) (.inner 5)) := by norm_num [Contraction.Ray.rad]; linarith only [rbase]
  have h := Contraction.AngularSector.affine H (.inner 5) (Scalars.Block007.entry 6) (Scalars.Block007.checked 6) zlow (by rw [show (Scalars.Block007.entry 6).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).hi = ((15411/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 5) : Ray).knot = (.witness (.outer 2)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 6).x = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block007.entry 6).y = ((49999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 6).lo = ((14101/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).hi = ((15411/50000) : ℚ) by rfl, show (Scalars.Block007.entry 6).first = ((4143597/6250000) : ℚ) by rfl, show (Scalars.Block007.entry 6).last = ((38834881/50000000) : ℚ) by rfl, show min ((4143597/6250000) : ℚ) ((38834881/50000000) : ℚ) = ((4143597/6250000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t5 H]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(6,(8362173/200000)), (18,(10042263/500000)), (113,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.X 3≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(6,(65864333/1000000)), (18,(26753721/1000000)), (113,-1)], (479789/125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.X 3+((((26753721/1000000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 false 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 3+(((65864333/1000000) : ℚ) : ℝ)*P.X 3≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(139174527/1000000)), (17,(7805521/250000)), (113,-1)], (576039/62500)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((139174527/1000000) : ℚ) : ℝ)*P.Y 2+((((7805521/250000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((576039/62500) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 23
  change (((-576039/62500) : ℚ) : ℝ)+(((7805521/250000) : ℚ) : ℝ)*P.arc 2+(((139174527/1000000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(32358307/500000)), (17,(22635581/1000000)), (113,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.Y 2+((((22635581/1000000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 2+(((32358307/500000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(5,(28731061/200000)), (17,(4123527/100000)), (113,-1)], (9929177/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((28731061/200000) : ℚ) : ℝ)*P.Y 2+((((4123527/100000) : ℚ) : ℝ)*P.arc 2+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))≤(((9929177/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 3 true 31
  change (((-9929177/1000000) : ℚ) : ℝ)+(((4123527/100000) : ℚ) : ℝ)*P.arc 2+(((28731061/200000) : ℚ) : ℝ)*P.Y 2≤(Contraction.Ray.rad (P:=P) (.inner 6)) at h
  push_cast at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(8,(8362173/200000)), (19,(10042263/500000)), (115,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.X 4+((((10042263/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 false 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 4+(((8362173/200000) : ℚ) : ℝ)*P.X 4≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(8,(21311067/500000)), (19,(11555459/500000)), (115,-1)], (2090733/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((21311067/500000) : ℚ) : ℝ)*P.X 4+((((11555459/500000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((2090733/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 false 45
  change (((-2090733/1000000) : ℚ) : ℝ)+(((11555459/500000) : ℚ) : ℝ)*P.arc 4+(((21311067/500000) : ℚ) : ℝ)*P.X 4≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(7,(8362173/200000)), (18,(10042263/500000)), (115,-1)], (37707/20000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8362173/200000) : ℚ) : ℝ)*P.Y 3+((((10042263/500000) : ℚ) : ℝ)*P.arc 3+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))≤(((37707/20000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 4 true 37
  change (((-37707/20000) : ℚ) : ℝ)+(((10042263/500000) : ℚ) : ℝ)*P.arc 3+(((8362173/200000) : ℚ) : ℝ)*P.Y 3≤(Contraction.Ray.rad (P:=P) (.inner 8)) at h
  push_cast at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(59,(99999999/100000000)), (115,(49716043/50000000))], (1/3125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).1+(((49716043/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)))≤(((1/3125000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase8 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 8))∈Set.Icc (48303/100000) (51697/100000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbox := prior ⟨24,by decide⟩
  change (Contraction.Ray.rad (P:=P) (.inner 8))∈Set.Icc (((5107/3125) : ℚ) : ℝ) (((22329/10000) : ℚ) : ℝ) at rbox
  push_cast at rbox
  have zlow : (5107/3125)≤(Contraction.Ray.rad (P:=P) (.inner 8)) := by linarith only [rbox.1]
  have h := Contraction.AngularSector.affine H (.inner 8) (Scalars.Block007.entry 7) (Scalars.Block007.checked 7) zlow (by rw [show (Scalars.Block007.entry 7).lo = ((48303/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).hi = ((51697/100000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 8) : Ray).knot = (.site 4) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 7).x = ((-99999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 7).y = (0 : ℚ) by rfl, show (Scalars.Block007.entry 7).lo = ((48303/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).hi = ((51697/100000) : ℚ) by rfl, show (Scalars.Block007.entry 7).first = ((49716043/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 7).last = ((49716043/50000000) : ℚ) by rfl, show min ((49716043/50000000) : ℚ) ((49716043/50000000) : ℚ) = ((49716043/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t8 H]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(19,(8512043/1000000)), (116,-1)], (-486859/250000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((8512043/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)))≤(((-486859/250000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 4 32
  change (((236859/250000) : ℚ) : ℝ)+(((8512043/1000000) : ℚ) : ℝ)*P.arc 4+1≤(Contraction.Ray.rad (P:=P) (.inner 9)) at h
  push_cast at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(10,(32358307/500000)), (20,(22635581/1000000)), (117,-1)], (3571309/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((32358307/500000) : ℚ) : ℝ)*P.X 5+((((22635581/1000000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((3571309/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 30
  change (((-3571309/1000000) : ℚ) : ℝ)+(((22635581/1000000) : ℚ) : ℝ)*P.arc 5+(((32358307/500000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(10,(28731061/200000)), (20,(4123527/100000)), (117,-1)], (9929177/1000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((28731061/200000) : ℚ) : ℝ)*P.X 5+((((4123527/100000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((9929177/1000000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 false 31
  change (((-9929177/1000000) : ℚ) : ℝ)+(((4123527/100000) : ℚ) : ℝ)*P.arc 5+(((28731061/200000) : ℚ) : ℝ)*P.X 5≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(9,(65864333/1000000)), (19,(26753721/1000000)), (117,-1)], (479789/125000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((65864333/1000000) : ℚ) : ℝ)*P.Y 4+((((26753721/1000000) : ℚ) : ℝ)*P.arc 4+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))≤(((479789/125000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 5 true 38
  change (((-479789/125000) : ℚ) : ℝ)+(((26753721/1000000) : ℚ) : ℝ)*P.arc 4+(((65864333/1000000) : ℚ) : ℝ)*P.Y 4≤(Contraction.Ray.rad (P:=P) (.inner 10)) at h
  push_cast at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(20,(3550983/500000)), (118,-1)], (-31433/15625)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((3550983/500000) : ℚ) : ℝ)*P.arc 5+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)))≤(((-31433/15625) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.witness_support P 5 24
  change (((15808/15625) : ℚ) : ℝ)+(((3550983/500000) : ℚ) : ℝ)*P.arc 5+1≤(Contraction.Ray.rad (P:=P) (.inner 11)) at h
  push_cast at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-13757049628645569891/12531266735076964000)), (1,(-13757049628645569891/12531266735076964000)), (2,(-13757049628645569891/12531266735076964000)), (3,(-13757049628645569891/12531266735076964000)), (4,(-13757049628645569891/6265633367538482000)), (5,(-13757049628645569891/6265633367538482000)), (6,(-41271148885936709673/12531266735076964000)), (7,(-41271148885936709673/12531266735076964000)), (8,(-13757049628645569891/3132816683769241000)), (9,(-13757049628645569891/3132816683769241000)), (10,(-13757049628645569891/2506253347015392800)), (11,(13757049628645569891/12531266735076964000)), (65,(35355339/50000000)), (66,(35355339/50000000)), (118,(41707387/50000000))], (-124355454363151988349563/62656333675384820000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 0+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 0+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.X 1+((((-13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 1+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.X 2+((((-13757049628645569891/6265633367538482000) : ℚ) : ℝ)*P.Y 2+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.X 3+((((-41271148885936709673/12531266735076964000) : ℚ) : ℝ)*P.Y 3+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.X 4+((((-13757049628645569891/3132816683769241000) : ℚ) : ℝ)*P.Y 4+((((-13757049628645569891/2506253347015392800) : ℚ) : ℝ)*P.X 5+((((13757049628645569891/12531266735076964000) : ℚ) : ℝ)*P.Y 5+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+(((41707387/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11))))))))))))))))≤(((-124355454363151988349563/62656333675384820000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase11 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 11))∈Set.Icc (34589/50000) (35899/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := DiskCovering.N25.Lower.B16.Plane.Short.radius_min P 11
  norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Contraction.Ray.rad (P:=P) (.inner 11)) := by norm_num [Contraction.Ray.rad]; linarith only [rbase]
  have h := Contraction.AngularSector.affine H (.inner 11) (Scalars.Block007.entry 8) (Scalars.Block007.checked 8) zlow (by rw [show (Scalars.Block007.entry 8).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).hi = ((35899/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 11) : Ray).knot = (.witness (.outer 5)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 8).x = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).y = ((-35355339/50000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).hi = ((35899/50000) : ℚ) by rfl, show (Scalars.Block007.entry 8).first = ((91325559/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 8).last = ((41707387/50000000) : ℚ) by rfl, show min ((91325559/100000000) : ℚ) ((41707387/50000000) : ℚ) = ((41707387/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t11 H]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-34000113179324787813/62656333675384820000)), (1,(-34000113179324787813/62656333675384820000)), (2,(-34000113179324787813/62656333675384820000)), (3,(-34000113179324787813/62656333675384820000)), (4,(-34000113179324787813/31328166837692410000)), (5,(-34000113179324787813/31328166837692410000)), (6,(-102000339537974363439/62656333675384820000)), (7,(-102000339537974363439/62656333675384820000)), (8,(-34000113179324787813/15664083418846205000)), (9,(-34000113179324787813/15664083418846205000)), (10,(-34000113179324787813/12531266735076964000)), (11,(34000113179324787813/62656333675384820000)), (65,(49999999/100000000)), (66,(4330127/5000000)), (118,(47423709/50000000))], (-1536702614115273031705601/1566408341884620500000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.X 0+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 0+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.X 1+((((-34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 1+((((-34000113179324787813/31328166837692410000) : ℚ) : ℝ)*P.X 2+((((-34000113179324787813/31328166837692410000) : ℚ) : ℝ)*P.Y 2+((((-102000339537974363439/62656333675384820000) : ℚ) : ℝ)*P.X 3+((((-102000339537974363439/62656333675384820000) : ℚ) : ℝ)*P.Y 3+((((-34000113179324787813/15664083418846205000) : ℚ) : ℝ)*P.X 4+((((-34000113179324787813/15664083418846205000) : ℚ) : ℝ)*P.Y 4+((((-34000113179324787813/12531266735076964000) : ℚ) : ℝ)*P.X 5+((((34000113179324787813/62656333675384820000) : ℚ) : ℝ)*P.Y 5+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.outer 5))).2+(((47423709/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11))))))))))))))))≤(((-1536702614115273031705601/1566408341884620500000000) : ℚ) : ℝ)
  push_cast
  have actualPhase := Frame.Block001.phase11 H prior
  push_cast at actualPhase
  have range : (Contraction.Ray.phase H (.inner 11))∈Set.Icc (34589/50000) (35899/50000) := ⟨by linarith only [actualPhase.1],by linarith only [actualPhase.2]⟩
  have rbase := DiskCovering.N25.Lower.B16.Plane.Short.radius_min P 11
  norm_num [U,Residual.Capacity.upper,Classification.AngularCaps.upper] at rbase
  have zlow : (52170737652378/23914631173811)≤(Contraction.Ray.rad (P:=P) (.inner 11)) := by norm_num [Contraction.Ray.rad]; linarith only [rbase]
  have h := Contraction.AngularSector.affine H (.inner 11) (Scalars.Block007.entry 9) (Scalars.Block007.checked 9) zlow (by rw [show (Scalars.Block007.entry 9).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).hi = ((35899/50000) : ℚ) by rfl]; push_cast; exact range)
  rw [show ((.inner 11) : Ray).knot = (.witness (.outer 5)) by decide] at h
  dsimp only [Contraction.AngularSector.intercept, Contraction.AngularSector.slope] at h
  rw [show (Scalars.Block007.entry 9).x = ((-49999999/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).y = ((-4330127/5000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).lo = ((34589/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).hi = ((35899/50000) : ℚ) by rfl, show (Scalars.Block007.entry 9).first = ((98757669/100000000) : ℚ) by rfl, show (Scalars.Block007.entry 9).last = ((47423709/50000000) : ℚ) by rfl, show min ((98757669/100000000) : ℚ) ((47423709/50000000) : ℚ) = ((47423709/50000000) : ℚ) by norm_num] at h
  norm_num [Contraction.Ray.phase] at h
  linarith only [h,Frame.Block001.t11 H]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(12,(17607753/1000000)), (21,(13096319/1000000)), (119,-1)], (-3693/500000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((17607753/1000000) : ℚ) : ℝ)*P.X 6+((((13096319/1000000) : ℚ) : ℝ)*P.arc 6+((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))≤(((-3693/500000) : ℚ) : ℝ)
  push_cast
  have h := DiskCovering.N25.Lower.B16.Plane.Entrance.shell_support P 6 false 35
  change (((3693/500000) : ℚ) : ℝ)+(((13096319/1000000) : ℚ) : ℝ)*P.arc 6+(((17607753/1000000) : ℚ) : ℝ)*P.X 6≤(Contraction.Ray.rad (P:=P) (.inner 12)) at h
  push_cast at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.pays (coordinates H Frame.Block001.cols) data := by
  classical
  have key : P.row=17 := H.core
  have mark : P.repeats={0} := H.marked
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  have domain : P.Profile [0, 6] (some 0) := by
    refine ⟨?_,mark⟩
    intro i hi
    change DiskCovering.N25.Lower.B16.Roles.ear P.row i
    rw [key]
    fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)
  have ear0 : P.Ear 0 := domain.1 0 (by decide)
  have ear6 : P.Ear 6 := domain.1 6 (by decide)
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
  · exact row_21 H prior
  · exact row_22 H
  · exact row_23 H
  · exact row_24 H
  · exact row_25 H
  · exact row_26 H
  · exact row_27 H
  · exact row_28 H
  · exact row_29 H prior
  · exact row_30 H prior
  · exact row_31 H
  · exact row_32 H
  · exact row_33 H
  · exact row_34 H
  · exact row_35 H
  · exact row_36 H
  · exact row_37 H
  · exact row_38 H
  · exact row_39 H prior
  · exact row_40 H
  · exact row_41 H
  · exact row_42 H
  · exact row_43 H
  · exact row_44 H
  · exact row_45 H prior
  · exact row_46 H prior
  · exact row_47 H

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block015
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block016
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block007.entry ++
  (List.finRange 12).map Scalars.Block008.entry ++
  (List.finRange 12).map Scalars.Block009.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block007.checked j
  · rw [← hj]; exact Scalars.Block008.checked j
  · rw [← hj]; exact Scalars.Block009.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(22,(21207/4000)), (266,-1)], (-3082217/1000000)⟩,
  ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (265,-1)], (-913259/3000000)⟩,
  ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (265,1)], (-1413259/3000000)⟩,
  ⟨#[(107,-1), (266,1), (278,-2)], 0⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨380, r"0RdA(0]]a22nGcNGc+6u1OQYcNq_H;f=-C$nJ(h1TN9$Cia,wZXovyd0-*~TDjgUf=FNJJvRXY-bWLze6RqS[*Mt1]uLuG66?~%/DS_v7AWb8S#arO?720RO*MtuPc(I,r=PIvVGao^w(*&?4hy_iCTplb_VG6R_V3r~XSQw6mL,2kYd][XEj$Z-9)gZr^y-m$Pa.K:l9qhSjaUE4a,-1=(03E~wgaO@~[FVQ10PY_sF(iB==A!QX2R1;gkjp_=3&o6GC:OLa,v%zxjU12xFK_cS4qdWQV-_:+-h.(b;HNeD0C$4M8-GuCR4.5d.hi;M).pmv&?[_Ddq_I706WoSABwFCSTCr6ve5RSToeFzaS%fn;Siyl0PlstjxxL[aK9ozOT*iR70dzOFKCQ^sA(HmP@=FBek:QU1%WUJKq1d,B8r5p5FUS.y5h=[idC]WHuaT!:%su?+tyj=j4T(:G/:3q8d0*-Tw!u4oA#^4fB;9FAV(3U2+po"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block001.before Frame.Block001.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 284))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block001.cols Frame.Block001.before Frame.Block001.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(22,(21207/4000)), (266,-1)], (-3082217/1000000)⟩ := by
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

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(1/6)), (1,(1/6)), (2,(-5/6)), (3,(-5/6)), (4,(-2/3)), (5,(-2/3)), (6,(-1/2)), (7,(-1/2)), (8,(-1/3)), (9,(-1/3)), (10,(-1/6)), (11,(-1/6)), (22,(21/100)), (265,-1)], (-913259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+((((-1/6) : ℚ) : ℝ)*P.Y 5+((((21/100) : ℚ) : ℝ)*P.arc 7+((-1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))≤(((-913259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 2 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).1
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block001.t2 H]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(0,(-1/6)), (1,(-1/6)), (2,(-1/6)), (3,(-1/6)), (4,(-1/3)), (5,(-1/3)), (6,(-1/2)), (7,(-1/2)), (8,(-2/3)), (9,(-2/3)), (10,(-5/6)), (11,(-5/6)), (12,-1), (13,-1), (22,(21/100)), (265,1)], (-1413259/3000000)⟩ := by
  have sameSupport : P.arc 0=P.arc 7 := (Contraction.Owner.arc_eq H (by decide)).symm
  rw [Contraction.Advance.paid_iff]
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((((21/100) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*(Contraction.Ray.phase H (.outer)))))))))))))))))≤(((-1413259/3000000) : ℚ) : ℝ)
  push_cast
  have raw := Contraction.Owner.calibrated H (by decide) 14 (by decide)
  norm_num [Contraction.Owner.wrap, Contraction.Owner.cap] at raw
  have h := (abs_le.mp raw).2
  have cap := P.cap_price 34 0 .G rfl
  change DiskCovering.Energy.SupportCapacity.G U (P.arc 0)≤(((112247/500000) : ℚ) : ℝ)-(((21/50) : ℚ) : ℝ)*P.arc 0 at cap
  rw [sameSupport] at h cap
  push_cast at cap
  norm_num [Contraction.Ray.phase]
  linarith only [h,cap,Frame.Block001.t14 H]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) :
    Contraction.Replay.paid (coordinates H Frame.Block001.cols) ⟨#[(107,-1), (266,1), (278,-2)], 0⟩ := by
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
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.pays (coordinates H Frame.Block001.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block001.cols Frame.Block001.before Frame.Block001.other
    sectors itemsPayload manualRows prior (Frame.Block001.other_actual H prior)
    sectors_checked items_checked ⟨row_37 H, row_38 H, row_39 H, row_44 H, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block016
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block017
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨23, r"00C1&0s#OQ2;YcLLL=]900002Hx2gy+Ztx),!~4Z:Wi@r8FBM$0QP"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .seventeen Frame.Block001.before Frame.Block001.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 284))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block001.cols Frame.Block001.before Frame.Block001.other
      .seventeen sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen) (prior : Ready H Frame.Block001.before) :
    Contraction.Replay.pays (coordinates H Frame.Block001.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block001.cols Frame.Block001.before Frame.Block001.other
    sectors itemsPayload manualRows prior (Frame.Block001.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block017
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block018
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(1/10))], (76823/1000000)⟩,
  ⟨#[(1,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(1,1), (16,(3/4))], (7123/62500)⟩,
  ⟨#[(2,1), (17,(1/10))], (76823/1000000)⟩,
  ⟨#[(2,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(3/4))], (7123/62500)⟩,
  ⟨#[(5,1)], (75789/1000000)⟩,
  ⟨#[(5,1), (18,(1/10))], (76823/1000000)⟩,
  ⟨#[(5,1), (18,(21/100))], (80157/1000000)⟩,
  ⟨#[(9,1), (20,(1/10))], (76823/1000000)⟩,
  ⟨#[(10,1), (21,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1)], (75789/1000000)⟩,
  ⟨#[(14,1), (23,(1/10))], (76823/1000000)⟩,
  ⟨#[(14,1), (23,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (15,1), (18,(3/4)), (23,(3/4))], (49609/125000)⟩,
  ⟨#[(26,(145959/200000)), (27,-1)], (30039/100000)⟩,
  ⟨#[(26,(125257/125000)), (27,-1)], (553271/1000000)⟩,
  ⟨#[(28,(132629/250000)), (29,-1)], (64623/500000)⟩,
  ⟨#[(32,(132629/250000)), (33,-1)], (64623/500000)⟩,
  ⟨#[(34,(222861/500000)), (35,-1)], (6519/100000)⟩,
  ⟨#[(34,(132629/250000)), (35,-1)], (64623/500000)⟩,
  ⟨#[(36,(222861/500000)), (37,-1)], (6519/100000)⟩,
  ⟨#[(36,(132629/250000)), (37,-1)], (64623/500000)⟩,
  ⟨#[(38,(222861/500000)), (39,-1)], (6519/100000)⟩,
  ⟨#[(38,(132629/250000)), (39,-1)], (64623/500000)⟩,
  ⟨#[(40,(222861/500000)), (41,-1)], (6519/100000)⟩,
  ⟨#[(40,(132629/250000)), (41,-1)], (64623/500000)⟩,
  ⟨#[(27,1), (29,1), (33,1), (35,1), (37,1), (39,1), (41,1)], 2⟩,
  ⟨#[(0,1), (1,1), (16,(1/2)), (24,(-9/50))], (10029/250000)⟩,
  ⟨#[(2,1), (3,1), (17,(1/2)), (30,(-9/50))], (10029/250000)⟩,
  ⟨#[(4,1), (5,1), (18,(1/2)), (32,(-7/50))], (1483/25000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/4)), (34,(-3/50))], (105431/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/2)), (34,(-3/50))], (56863/500000)⟩,
  ⟨#[(6,1), (7,1), (19,(1/2)), (34,(-1/10))], (84169/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-3/50))], (63141/500000)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-1/10))], (3017/31250)⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-7/50))], (72139/1000000)⟩,
  ⟨#[(6,1), (7,1), (19,1), (34,(-1/10))], (111709/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/4)), (36,(-3/50))], (105431/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/2)), (36,(-3/50))], (56863/500000)⟩,
  ⟨#[(8,1), (9,1), (20,(1/2)), (36,(-1/10))], (84169/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-3/50))], (63141/500000)⟩,
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-1/10))], (3017/31250)⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  decide +kernel

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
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
    change (((1 : ℚ) : ℝ)*P.Y 0+(((1/10) : ℚ) : ℝ)*P.arc 0)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 0 false
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.Y 0+(((21/100) : ℚ) : ℝ)*P.arc 0)≤(((80157/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 2 rfl 0 false
    push_cast at h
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
    change (((1 : ℚ) : ℝ)*P.Y 0+(((3/4) : ℚ) : ℝ)*P.arc 0)≤(((7123/62500) : ℚ) : ℝ)
    push_cast
    have h : P.Y 0+(((3/2) : ℚ) : ℝ)/2*P.arc 0 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
      exact P.half_price 5 rfl 0 false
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
    change (((1 : ℚ) : ℝ)*P.X 1+(((3/4) : ℚ) : ℝ)*P.arc 1)≤(((7123/62500) : ℚ) : ℝ)
    push_cast
    have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
      exact P.half_price 5 rfl 1 true
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((1 : ℚ) : ℝ)*P.Y 2≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 2+((0 : ℚ) : ℝ)/2*P.arc 2 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 2 false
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
    change (((1 : ℚ) : ℝ)*P.Y 4+(((1/10) : ℚ) : ℝ)*P.arc 4)≤(((76823/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 1 rfl 4 false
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
    change ((1 : ℚ) : ℝ)*P.X 7≤(((75789/1000000) : ℚ) : ℝ)
    push_cast
    have h : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
      exact P.half_price 0 rfl 7 true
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 7+((((3/4) : ℚ) : ℝ)*P.arc 2+(((3/4) : ℚ) : ℝ)*P.arc 7)))))))≤(((49609/125000) : ℚ) : ℝ)
    push_cast
    have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
      exact P.short_price 21 0 ear0 true false true rfl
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
    change ((((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7)≤(((64623/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr07.2
    change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((64623/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+((((1/2) : ℚ) : ℝ)*P.arc 0+(((-9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 0
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 0+P.Y 0+(((1/2) : ℚ) : ℝ)*P.arc 0-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((1/2) : ℚ) : ℝ)*P.arc 1+(((-9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2)))≤(((10029/250000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 1
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 1+P.Y 1+(((1/2) : ℚ) : ℝ)*P.arc 1-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2≤(((10029/250000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3)))≤(((1483/25000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 2
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((1483/25000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((1/2) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+((((3/4) : ℚ) : ℝ)*P.arc 3+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 3
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((72139/1000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((1/2) : ℚ) : ℝ)*P.arc 4+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((84169/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((84169/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block018
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block019
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(8,1), (9,1), (20,(3/4)), (36,(-7/50))], (72139/1000000)⟩,
  ⟨#[(8,1), (9,1), (20,1), (36,(-1/10))], (111709/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/4)), (38,(-3/50))], (105431/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/2)), (38,(-3/50))], (56863/500000)⟩,
  ⟨#[(10,1), (11,1), (21,(1/2)), (38,(-1/10))], (84169/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-3/50))], (63141/500000)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-1/10))], (3017/31250)⟩,
  ⟨#[(10,1), (11,1), (21,(3/4)), (38,(-7/50))], (72139/1000000)⟩,
  ⟨#[(10,1), (11,1), (21,1), (38,(-1/10))], (111709/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/4)), (40,(-3/50))], (105431/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/2)), (40,(-3/50))], (56863/500000)⟩,
  ⟨#[(12,1), (13,1), (22,(1/2)), (40,(-1/10))], (84169/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-3/50))], (63141/500000)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-7/50))], (72139/1000000)⟩,
  ⟨#[(12,1), (13,1), (22,1), (40,(-1/10))], (111709/1000000)⟩,
  ⟨#[(14,1), (15,1), (23,(1/2)), (28,(-7/50))], (1483/25000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (17,(1/2)), (23,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (17,(1/2)), (23,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(9/5)), (15,(4/5)), (17,(17/20)), (23,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(21/10)), (15,(11/10)), (17,(17/20)), (23,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,(5/2)), (15,(3/2)), (17,(17/20)), (23,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (18,(1/2)), (23,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (18,(1/2)), (23,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(11/10)), (15,(11/10)), (18,(17/20)), (23,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,(3/2)), (15,(3/2)), (18,(17/20)), (23,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(17/20)), (17,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(5/4)), (17,(5/4)), (26,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,(9/5)), (16,(5/4)), (17,(5/4)), (26,(-9313911/62500000))], (35093053/125000000)⟩,
  ⟨#[(0,(5/4)), (1,1), (2,1), (3,(5/4)), (16,(33/20)), (17,(33/20)), (26,(-643907/4000000))], (1124321/4000000)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(33/20)), (17,(33/20)), (26,(-7401579/50000000))], (15424871/50000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (16,(1/2)), (18,(1/2)), (26,(-92004917/500000000))], (105168083/500000000)⟩,
  ⟨#[(0,(5/2)), (1,1), (2,1), (3,1), (4,(3/2)), (16,(1/2)), (18,(1/2)), (26,(-18439881/100000000))], (25887019/100000000)⟩,
  ⟨#[(0,(9/5)), (1,1), (2,1), (3,1), (4,(4/5)), (16,(17/20)), (18,(17/20)), (26,(-832517/5000000))], (1103913/5000000)⟩,
  ⟨#[(0,(21/10)), (1,1), (2,1), (3,1), (4,(11/10)), (16,(17/20)), (18,(17/20)), (26,(-8207651/50000000))], (12728649/50000000)⟩,
  ⟨#[(0,(5/2)), (1,1), (2,1), (3,1), (4,(3/2)), (16,(17/20)), (18,(17/20)), (26,(-4081637/25000000))], (7615913/25000000)⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩,
  ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩,
  ⟨#[(42,(35355339/50000000)), (43,(-35355339/50000000)), (78,(-35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩,
  ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩,
  ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (78,(35355339/50000000)), (79,(-35355339/50000000))], 1⟩,
  ⟨#[(74,(-4330127/5000000)), (75,(-49999999/100000000)), (78,(4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(74,(-49999999/100000000)), (75,(-4330127/5000000)), (78,(49999999/100000000)), (79,(4330127/5000000))], 1⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  decide +kernel

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(35355339/50000000)), (43,(-35355339/50000000)), (78,(-35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(50,(-35355339/50000000)), (51,(35355339/50000000)), (78,(35355339/50000000)), (79,(-35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((35355339/50000000),(-35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(-35355339/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-4330127/5000000)), (75,(-49999999/100000000)), (78,(4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(74,(-49999999/100000000)), (75,(-4330127/5000000)), (78,(49999999/100000000)), (79,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+((((3/4) : ℚ) : ℝ)*P.arc 4+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 4
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((72139/1000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((1/2) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((3017/31250) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+((((3/4) : ℚ) : ℝ)*P.arc 5+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 5
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((72139/1000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((105431/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((105431/1000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((1/2) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((56863/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((63141/500000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((72139/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((72139/1000000) : ℚ) : ℝ) at h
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
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 7+(((1 : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7)))≤(((1483/25000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 7
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((1483/25000) : ℚ) : ℝ) at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/2) : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 1+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-18439881/100000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((21/10) : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/2) : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 1+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((1/2) : ℚ) : ℝ)*P.arc 2+((((1/2) : ℚ) : ℝ)*P.arc 7+(((-18439881/100000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((11/10) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((3/2) : ℚ) : ℝ)*P.Y 7+((((17/20) : ℚ) : ℝ)*P.arc 2+((((17/20) : ℚ) : ℝ)*P.arc 7+(((-4081637/25000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 1+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 0+((((5/4) : ℚ) : ℝ)*P.arc 1+(((-7857933/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((12350167/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((9/5) : ℚ) : ℝ)*P.Y 1+((((5/4) : ℚ) : ℝ)*P.arc 0+((((5/4) : ℚ) : ℝ)*P.arc 1+(((-9313911/62500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((35093053/125000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((5/4) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((5/4) : ℚ) : ℝ)*P.Y 1+((((33/20) : ℚ) : ℝ)*P.arc 0+((((33/20) : ℚ) : ℝ)*P.arc 1+(((-643907/4000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((1124321/4000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 3) 7 (1124321/4000000) (442057/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((33/10) : ℚ) : ℝ)*P.arc 0+(((1/2) : ℚ) : ℝ)*P.X 0)+((((33/10) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((1124321/4000000) : ℚ) : ℝ)-(((442057/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1124321/4000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((3/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((((3/2) : ℚ) : ℝ)*P.Y 1+((((33/20) : ℚ) : ℝ)*P.arc 0+((((33/20) : ℚ) : ℝ)*P.arc 1+(((-7401579/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2))))))≤(((15424871/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 0) 7 (15424871/50000000) (456529/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((33/10) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((33/10) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((15424871/50000000) : ℚ) : ℝ)-(((456529/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((15424871/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 0+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-92004917/500000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((105168083/500000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((5/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((1/2) : ℚ) : ℝ)*P.arc 0+((((1/2) : ℚ) : ℝ)*P.arc 2+(((-18439881/100000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((25887019/100000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((9/5) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((4/5) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-832517/5000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((1103913/5000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((21/10) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((11/10) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-8207651/50000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((12728649/50000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change ((((5/2) : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+((((3/2) : ℚ) : ℝ)*P.X 2+((((17/20) : ℚ) : ℝ)*P.arc 0+((((17/20) : ℚ) : ℝ)*P.arc 2+(((-4081637/25000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2)))))))≤(((7615913/25000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
    change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
    push_cast at h
    linarith only [h]
  · rw [Contraction.Advance.paid_iff]
    change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7)))))))))))))))≤((-1 : ℚ) : ℝ)
    push_cast
    have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
      linarith only [hw]
    linarith only [h]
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block019
end
