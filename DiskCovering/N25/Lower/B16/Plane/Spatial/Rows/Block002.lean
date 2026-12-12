module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block020
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨575, r"1p!k,2j~R91q1?C92f[(Rx=N(P.H@a&8[mtZR-v?4M2.NH3$F-)K,Gl:G-F~Pp@]B@4sN69Q+^Db&Ru!0-B,6+tyg%Kr9W/fCW%J):42BG0+0iTdoflF.qs,TMa]:wBFhP%yJR~1*xqi3t#Psj/~MZ7mxzm4?Rsb1^R~^w6&C/#0%sA@TbP0:%sjxsG.Z*=&Kh(T*Y:p2a6Q(3kV$,ydTFvcJ*$)(OwXg93a#Jp#T]G2mx,#01SW*qz@OFTFO!h0=46l0:A:[K@KYRFJsV.fGu5X0I:uRKm-l?=%TUk1rh*T0:BEO0o4Q40I:#8IDiP[-gAK0-UITW%Gh7W2XO#em_&uHYY9j%Ajkn^)+hytN&tEgKnqJ*0aO5=9~uBy!cqrzwzifUf!shAHyVIgI:u590=46l0:A;xMSzHyK!NH3Sb.0YVhv&dEo)]0#,SjN7PM:]fQ+?v1+N/~79b,aScZha[V0C1H-uwVfGvpN0I:y,0:ltTkW(hq0JdY097(ydgP7zbhyvP.U.(izKrBFB01%H!LELr@0d~"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block020
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block021
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨559, r"1p!k,2j~Q?1@T2D92f[(Rzp,pPzC[7ik3G4UJv8tY64eZAt:^s8N;2_M;u@nmnvA=aCos#=YD$1a~0ZG:?N#2+:ZmeQP-/.)2jGFFJE2]xYYo&[tW~@*z@en0RaFh!Q#d?U.*j~0O$Zfv_yoYAO,-dkAv9s5r@ib763:9Wlvh5.h:2O(A(Bn,-crz01%J=z!m?(rhEW^w68H-D%#WlKm$Ml-1BWm5dc~UzyzQI1E1IenXCfgju6Nunji(Cnt&D]SONu[QN$Sl6Cwb#1&9d1ivY18O*:QqM-u^0K]P,Mx3vH)2EYN+IOB]k0cj(U0Du~Vi%.&yv8YHO2qFMl8jJyA)]q5/vIJsP4P#K=5DQ*6uLtz&Kq#y4Y/GqzLs,-0gaX,)U.(i&KrBFVU.YHhQ1P$^amF2ED&YXMsZauf?I]d~1S[hj0rXU&0:A[d0;e?cW01fi3T[@NEI/#_(HoTjb]K;)ZpWeAh!g;/R:q(OhCv~n=%Vcl2Oxl30:A[dF%X!LABJH7p?gy$A$bS^+nRtDIs_DP5GZ4WRb9EF(wGH?Yh4:!0PTZ/pbpDo1OV.f"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block021
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block022
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block009.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨387, r"0RdA(0RRJo1@cBHc60~@0RS?Ke+2*l7kE^PAP(4YRRDBqN~i-*:Xkqp2Ue-8fIAgXQ~_v4DxeO]x:W#oIti!)1Ed-&fI3O2r~]/Mnt(ci!KeeMteSv2I;.:D1F#x?06R&jJ=fqf$N^;M9,t1hwDkaX9ml8x0CYt@Q~_ZzK~M)wbwxlO0oD_&PzPvK1wb9K,W33M4vAC&0CZ_gr~],[RX[mwRH?]#I.,&,0oba5pbp7Y=&I:Av,SPpeTQ1q0NS"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block022
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block023
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block009.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨377, r"0RdA(0RRH^1@c8GL]kU]0suoZ8wCJnwJdDPtJcHT-3=*8AXP7EQiU)D6o7L8c8(Z8p4G8q7xCV.5tgb]hy$CCI)FKH#()lQAR+;q1:YbC,!KOR.G=4(sv2B2TaS9&203!;Uh~9M08#~xFa-/6gaJqgEOOf6*7M=HGM65?1ISU6mcjt%4r3;,fH^z7Dgfs)Ay5Y*$%/qE4p3A90CJ+Br~]T2#Xua-I4S@.IpI(T1Cc6#fH=kdr~]HJs(;8%Qm6xzm8yU@If^$Q1DPs,06EgA9cqIb$dCh(/LJ9.4nnE[0OV;*04"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block023
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block024
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block010.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block010.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨391, r"0RdA(0ssSt1@cBIL@[P&0su2JuK=r6Imk7~2RJNS0CJHKPzNd%6##OvAy5Y~GZg=HbCFO72Rao10OS//Kpc:&r~]H!RRD5QDxeNfVN;OiEUJJx.)u&u9Kfmo1DaJp(MQ1$3z+0J-G?3.a0x7.9Y7;)vSWgeL8HgwQw(4V1t1du08)W45Ct$3YtpZRd].G:SHV_d.lqu.NHc&*5/EQ:0Fq4Ld[F(OoR)2#4tWRz0CH=gC.B&d89*GnI;4d&Ip$CY1Ck1WfH?3rr~]J.3V/B]1yL~"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block024
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block025
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block010.entry ++
  (List.finRange 12).map Scalars.Block011.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block010.checked j
  · rw [← hj]; exact Scalars.Block011.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨379, r"0RdA(0ssR01@cBIMN^j_0st~JpMU=WmUe?R1KgHlKpwaV3IO%ts89#A;Sg.k4^o&,0DJJDpbtY-Q~~IUDu6vLHBbkpdFTN3dP7!z1Jn[#Kpv:5DggC[(NG7j;+SoD4_4Ss0D3?6C.D=kfj_OZtqK73J#bJ50qp]SKo5EpP7l96et(+GCIGYt05AoxYyp5R3vdhp0cZ+ffGr@R5Cy0ypV!w1eAkh]*9YrfcL16XqqqdpHJ!jF39#+~ImORV7J~-q?N0i8?u.6P2dXLn0W"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block025
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block026
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0RRJm1@cBIR%HhV0RROf,=yO;T/r+52XuWLpbonbjX)i;cUpiu0Pi&bQ~_YdN~i-*4w+B~KpkSB%78l6;G*rZ0otknr~^fC;NA499pa!41EIY=0CY#FfDV=R^IgRH@aFyNI&DB50CgIGY5;lBuG9h62XUwapbqO$;LZyobc%pG0O;f#Q~_c_TBrl84!KYVKplFZihw&c;NtDF0o$qor~^uH]ZI#Z(B7a90O9"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block026
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block027
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block011.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block011.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨375, r"0RdA(0ssQ]1@cBIRaFQF0RTfZUj+aF=fTh]/(&%4($*jjI+D_=IQ)44?.4z-6#.XO09FLRm-#@v6u/ciaHasPs0%O!6(ME,c?nKt]a+Tn$lIT)B@AV!fJ-5V:H#SGKaBPIyDp.c4w#4ofI5PpDgf$/xTpiHJ7S-;0PYHar~^qx-,C)j(kg&E4wX~?0CdWrr~][_l^UV8XsQ6~J5?8z0oy8opbp(sRRDKt:Zk*_=6^vZ9T92(1EQ=!0ChE_Mt:c25&(4uP*efa9Z?sR01h"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block027
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block028
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block011.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block011.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨373, r"0RdA(0ssQ@1@cBIMpg(10RTfZKLr2)zhR$8,H$.)2V6t_KpnAA6##bycvJ!19q~]H0O/J#PzOq;s(;CWwNwGqb-@U)1GH5DKpm:6ssQbk#ZU)!,l~8*4*gUC0nrYifI2DEAO_,AeiuhS/l#!7Fa.zp6u/dMP?JK/D+MqG0bD77fGPpZ5Cup%K91K5&jj!fU9Efl0$6sqs06s&]I~Gu-PxC@cdS4i0n,%#PzO*]g+Luq*A)PD2XIsYKpoLg6##dIkyHWSbgG~Z062"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block028
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block029
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨373, r"00C1&0RRH?1q1?ER%HhU0RTcp,=yO;9(j_N1H4@2PzP9ua,a?iI[u#u0CsACssQa3w?RYz2X;3fpbqg+;LZy+64U^E((OPU9ZJ*zpPzjIfE[n_H2[.KRMY]_9b,=j0Cmkk)B)Qy(=+O+ca1.D0O,]KQ~_Z^OsE5-4zW,NKpkqJihw%h;NtDF0oy77r~^iD=lXeL/ysqE4vA@20O=w1-rjRF,_$:4U.!fj34kjGtP/oK0bC]k04"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block029
end
