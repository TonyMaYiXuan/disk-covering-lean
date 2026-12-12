module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block040
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block016.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨383, r"00C1&0RRI31q1?EWJCuB0st~Kd%yq&CUd7xL-:yAZ2%t69)a1~0DCZictC&kK!5W9;tRt,[^L?Jz!sp~=c:(Zm:b?kyvgsl38&s4$DI36aI!J-dtM+90qGS0PzR.^r9d8[;G*re2ewoJKpx:xg#de]qZ9$;9-8qQ0D7T7&-jbj(L0[w4]VSFfISGHiU9ONQYZt@Jy4(z0QF*kC.EAv$e.5o@d.X=4;wB@0Q4H5pbtW,ssQwg3ZM?3QK^s,?(vqb4@T=J0QMT704"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block040
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block041
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block016.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨365, r"0RdA(0ssQ,1@cBIL@[P&0sulZhkyV8=)d)@fWwEywgkWy1)v51fGt2UZaTO)=qVL0t[An~)c~3.EqLpW4^06R0D6KTr~_p&ML,@lyea@qJs;mA0qH[3pbtzGg#dcMxF[eG@JKei2ek;SfIYBK)B*1T?#FP!JwP6c;LY?n/;z,(4^&J^0D6L-r~_m%#Xuggx+(zmJ:gIX0q/=]pbtnC1ps.bv;v49#^(fTo8~JAEdj;50c-6;U.*JD0]~ip-1~kfpgh19*9Q-.$lzO7uHwAk03"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block041
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block042
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block016.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨383, r"00C1&0RRI31q1?EMr8*E0RTfZ7li,,=o(ejxqmn2T/~WG1ftvmPzg/Ae%s-ScSoU%0Pe8:Q~_c_Sf~T44%tu#Kpn!MDu6qsrK$kw4w^R~fI7-cssQV1(x;NoJ6fO)0PU)Pr~^vIj,U;myXXMu4w:fuKpj#*%78k:;iB!b0o?J9r~^xITA&V+:8gM@1FWh5pboaE:VP[xw5kB;4%(-#fIGUN:HzO5en1X_?e:BtK*PW43c)Z1fGP=L0syKh"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block042
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block043
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry ++
  (List.finRange 12).map Scalars.Block017.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block016.checked j
  · rw [← hj]; exact Scalars.Block017.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨395, r"00C1&0RRJw1q1?ER%HhU0RU4oe_e!3(w@$_9KHWnm;8kKug89joYVDx60-==-1a?%-=_d_67t]=KqU&[]7,Lv,Je=T0p3Ibr~^1~wNM9E9eSV+fIF2yRRDKtq,p=~4wa^@fI4QNY5;mRxu?rJI[*Ir0PPxpr~^cX9,t2KH@!pm4yBTQpbqjtwLl$8b*g^m0PEENQ~_(odZ+[t9V1W&0CcTD)B)2qYfuMRb.IE:0oSzvPzPw#jX)i%0IDa"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block043
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block044
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block017.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block017.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨383, r"0RdA(0ssR42L/TMG*k%)0svGapMU=WoI_s69:/1]=H)B_2m2rKT3rhJ/c/3y&^0*.7Q&bU0JH$WFa=Xv0e~%lU@/3K0Q2(fr[+&Q:^ktmfp7[Bnnl1S0%]ik!g+Jl!R)vv)lmR=9.rzd0QS]DPzSiGDu6xJNE89=dQhMb1JeZnKpwCt3IO$;m]13.;E,*34]Q@x0DG]Yr~_:w/m7LHRk1x8@Xz+!2d1h3fIU=EQ~~QMil7f^,Bkd49*[&l0Q8^iPzR.8LV!JBW)uPIdqAKM062"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block044
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block045
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block017.entry ++
  (List.finRange 12).map Scalars.Block018.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block017.checked j
  · rw [← hj]; exact Scalars.Block018.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨371, r"00C1&0RRH;1q1?ERaFND0st~I@rL%EvVBeW0DHr&6anpl=K6W4/#4,gJM+i?f0t=@09qG*3-_FYpfClXTL8co0d4~TKo);?d)d.jKbIB6I$,JT]nP;%,Y4RJ5C?;GN_vyU?/g1U1J.elpbuWCs(;M(,:Lxj4=f8jfITRniU9P&JD:yB9.^bb0D6:wQ~~Q%;NA4~d(_W50qF$*PzR+H!9X6E:qP*12d)$WKpxOgg#dd^yc7ZLdLvK/2coqA0D5Cko)7%-0HgZ"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block045
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block046
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block018.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block018.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨420, r"0RdA(0]]c02L/TMGc@Cu0suoq77Ji?alQlX542Bf0;YwSC^Q6h=qrKpl_J:QiBEe_?T58h1K(Z[SKnR[Yh6ox3KG:R9xP[NUJwUd720QC:%s:E$iOTMU^y5*Ri9PyfC3~8Tk;Pkfccv8D.1.8-J@#VmIfjL.yrk,uLtYEk2)[_KsZ7Yz$i:h4-!y#D)2c7L+EYmhTgKz7zKd7fcyB@3cxG~035B9SAmULXj~pF(%@UqgbB]qgZl6:063S^fiPecO9L7(R-:oG00.y,ujRrh92g0o3b2YG$H3-TmKi@?0_%~Sf)IvbU/]!$n/pXz4zSAu,=x]*6c=xA5!D%DK/u$H1ULZ(4~79;SRT-[9!Qmlp)dyoyBrKp?e;LZuSWyf6$^RbRu#bI%7y)4),_M!8ioa6tgC?o.qR6ab)8_hW_$?xD=x#d=Z_D%futArIpdZ[1CbhlvFLFKfH=)Mr~]K48h^,LVW.O=ml_XMC,A5Pqu~2Ki6R7Z1J94c3(72n[W&HLE,,_yEOL!-2M,"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block046
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block047
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0ssSn1@cBIBSi/Y0suur&kFzmaOVr~+Gicb1KcPBVWsvcewO6AgaCLzzQq80+_Djb4+sm:pbv0:[Nx-g0s5Pw:.^Ir0qqn4+z0Ly^IfhmJRm/PfIXrB-($HE?eTWoh!=HL^Ni@D1H/XQJRn~f!UgewAYT]*1=VA9d8h,z0[Lz8pbtjp:VQ2e)T#jV4@2rHh8Ostpxz1K03HxGRRDT5np@3xg;LAT0C+%NQ~~K!]7;s]4De%%2ouonJsN,y0[#hYL&3~$ATLC[?r[;n1JkMi0W"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block047
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block048
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block018.entry ++
  (List.finRange 12).map Scalars.Block019.entry ++
  (List.finRange 12).map Scalars.Block020.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block018.checked j
  · rw [← hj]; exact Scalars.Block019.checked j
  · rw [← hj]; exact Scalars.Block020.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(0,(143544058227/20678125000)), (1,(143544058227/20678125000)), (2,(143544058227/20678125000)), (3,(143544058227/20678125000)), (26,-2), (108,(3141027/6250000)), (112,(3141027/6250000))], (2405941959942747/2067812500000000)⟩,
  ⟨#[(0,(1636499476683/165425000000)), (1,(1636499476683/165425000000)), (2,(1636499476683/165425000000)), (3,(1636499476683/165425000000)), (26,-2), (108,(16754319/25000000)), (112,(16754319/25000000))], (19129042382947587/8271250000000000)⟩,
  ⟨#[(0,(84501310069/93512500000)), (1,(84501310069/93512500000)), (2,(84501310069/93512500000)), (3,(84501310069/93512500000)), (4,(84501310069/93512500000)), (5,(84501310069/93512500000)), (6,(84501310069/93512500000)), (7,(84501310069/93512500000)), (108,(4884703/5000000)), (116,(4884703/5000000)), (124,-2), (130,-2)], (3646316030787419/9351250000000000)⟩,
  ⟨#[(0,(472318907797/374050000000)), (1,(472318907797/374050000000)), (2,(472318907797/374050000000)), (3,(472318907797/374050000000)), (4,(472318907797/374050000000)), (5,(472318907797/374050000000)), (6,(472318907797/374050000000)), (7,(472318907797/374050000000)), (108,(99980289/100000000)), (116,(99980289/100000000)), (124,-2), (130,-2)], (2989306367447213/4675625000000000)⟩,
  ⟨#[(4,(-84501310069/93512500000)), (5,(-84501310069/93512500000)), (6,(-84501310069/93512500000)), (7,(-84501310069/93512500000)), (8,(-84501310069/93512500000)), (9,(-84501310069/93512500000)), (10,(-84501310069/93512500000)), (11,(-84501310069/93512500000)), (112,(4884703/5000000)), (120,(4884703/5000000)), (126,-2), (134,-2)], (-4803814976112581/9351250000000000)⟩,
  ⟨#[(4,(-188927105873/149620000000)), (5,(-188927105873/149620000000)), (6,(-188927105873/149620000000)), (7,(-188927105873/149620000000)), (8,(-188927105873/149620000000)), (9,(-188927105873/149620000000)), (10,(-188927105873/149620000000)), (11,(-188927105873/149620000000)), (112,(99980289/100000000)), (120,(99980289/100000000)), (126,-2), (134,-2)], (-1165869170342283/1870250000000000)⟩,
  ⟨#[(6,(2113674459463/229350000000)), (7,(2113674459463/229350000000)), (34,-2), (114,(16017423/50000000)), (116,(16017423/50000000))], (365665681487099/382250000000000)⟩,
  ⟨#[(6,(970547265071/76450000000)), (7,(970547265071/76450000000)), (34,-2), (114,(11326663/25000000)), (116,(11326663/25000000))], (14526180916317657/7645000000000000)⟩,
  ⟨#[(6,(-168178727691/159775000000)), (7,(-168178727691/159775000000)), (8,(-168178727691/159775000000)), (9,(-168178727691/159775000000)), (10,(-168178727691/159775000000)), (11,(-168178727691/159775000000)), (12,(-168178727691/159775000000)), (13,(-168178727691/159775000000)), (114,(97894797/100000000)), (122,(97894797/100000000)), (128,-2), (136,-2)], (-9509329799832213/15977500000000000)⟩,
  ⟨#[(6,(-116176835361/79887500000)), (7,(-116176835361/79887500000)), (8,(-116176835361/79887500000)), (9,(-116176835361/79887500000)), (10,(-116176835361/79887500000)), (11,(-116176835361/79887500000)), (12,(-116176835361/79887500000)), (13,(-116176835361/79887500000)), (114,(99998859/100000000)), (122,(99998859/100000000)), (128,-2), (136,-2)], (-728312580878109/998593750000000)⟩,
  ⟨#[(8,(4040417159149/434200000000)), (9,(4040417159149/434200000000)), (36,-2), (116,(32896553/100000000)), (118,(32896553/100000000))], (4311125108811983/4342000000000000)⟩,
  ⟨#[(8,(1373942160717/108550000000)), (9,(1373942160717/108550000000)), (36,-2), (116,(11358159/25000000)), (118,(11358159/25000000))], (5156404929170901/2713750000000000)⟩,
  ⟨#[(10,(4040417159149/434200000000)), (11,(4040417159149/434200000000)), (38,-2), (118,(32896553/100000000)), (120,(32896553/100000000))], (4311125108811983/4342000000000000)⟩,
  ⟨#[(10,(1373942160717/108550000000)), (11,(1373942160717/108550000000)), (38,-2), (118,(11358159/25000000)), (120,(11358159/25000000))], (5156404929170901/2713750000000000)⟩,
  ⟨#[(12,(2113674459463/229350000000)), (13,(2113674459463/229350000000)), (40,-2), (120,(16017423/50000000)), (122,(16017423/50000000))], (365665681487099/382250000000000)⟩,
  ⟨#[(12,(970547265071/76450000000)), (13,(970547265071/76450000000)), (40,-2), (120,(11326663/25000000)), (122,(11326663/25000000))], (14526180916317657/7645000000000000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨277, r"00C1&0ssP)1@cBIGcyPW0]_Hc?9KNCSlv)i)bb^87vTUML?voI!/aF.=T;~Y:?BU-r/aWb;b!O:,vkC61Gtm]PzQA/ykHLU$.x)0v)60*XH1EozSpt(0CzujlmXmf)/&p;;=.69cRu&I%_%L9a[AvW=yXOwXzdl/[;/R9yWfl8uz)+Gzsdmb=G&3*ydRt7CN83,aw,7sJDE=isH*XRFJ)7yrk:MYdK$W@,Y;bkWB]+zJF!p)0o_=gpbqd.0^0lD"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_2 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(143544058227/20678125000)), (1,(143544058227/20678125000)), (2,(143544058227/20678125000)), (3,(143544058227/20678125000)), (26,-2), (108,(3141027/6250000)), (112,(3141027/6250000))], (2405941959942747/2067812500000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((143544058227/20678125000) : ℚ) : ℝ)*P.X 0+((((143544058227/20678125000) : ℚ) : ℝ)*P.Y 0+((((143544058227/20678125000) : ℚ) : ℝ)*P.X 1+((((143544058227/20678125000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((3141027/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((3141027/6250000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((2405941959942747/2067812500000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(10219/50000),(25203/100000)⟩ (some ⟨(16761/100000),(11689/50000)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (34257/12500) (390553/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false false (Scalars.Block500.entry 3) (Scalars.Block500.checked 3) angles (34257/12500) (390553/100000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 3).lower = ((16761/100000) : ℚ) by rfl, show (Scalars.Block500.entry 3).upper = ((11689/50000) : ℚ) by rfl, show (Scalars.Block500.entry 3).left = ((3141027/6250000) : ℚ) by rfl, show (Scalars.Block500.entry 3).right = ((16754319/25000000) : ℚ) by rfl, show min ((3141027/6250000) : ℚ) ((16754319/25000000) : ℚ) = ((3141027/6250000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_3 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(1636499476683/165425000000)), (1,(1636499476683/165425000000)), (2,(1636499476683/165425000000)), (3,(1636499476683/165425000000)), (26,-2), (108,(16754319/25000000)), (112,(16754319/25000000))], (19129042382947587/8271250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1636499476683/165425000000) : ℚ) : ℝ)*P.X 0+((((1636499476683/165425000000) : ℚ) : ℝ)*P.Y 0+((((1636499476683/165425000000) : ℚ) : ℝ)*P.X 1+((((1636499476683/165425000000) : ℚ) : ℝ)*P.Y 1+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((((16754319/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((16754319/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))))))))≤(((19129042382947587/8271250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 2 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(10219/50000),(25203/100000)⟩ (some ⟨(16761/100000),(11689/50000)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase4 H prior) (prior ⟨42,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 3)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad4 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 2∈Set.Icc (34257/12500) (390553/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 2 (by decide) false true (Scalars.Block500.entry 3) (Scalars.Block500.checked 3) angles (34257/12500) (390553/100000) rad
  rw [show Contraction.Diameter.finish 0 2 = (2 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (2 : Fin 8).val = 4 by decide] at h
  rw [show (Scalars.Block500.entry 3).lower = ((16761/100000) : ℚ) by rfl, show (Scalars.Block500.entry 3).upper = ((11689/50000) : ℚ) by rfl, show (Scalars.Block500.entry 3).left = ((3141027/6250000) : ℚ) by rfl, show (Scalars.Block500.entry 3).right = ((16754319/25000000) : ℚ) by rfl, show max ((3141027/6250000) : ℚ) ((16754319/25000000) : ℚ) = ((16754319/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_4 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(84501310069/93512500000)), (1,(84501310069/93512500000)), (2,(84501310069/93512500000)), (3,(84501310069/93512500000)), (4,(84501310069/93512500000)), (5,(84501310069/93512500000)), (6,(84501310069/93512500000)), (7,(84501310069/93512500000)), (108,(4884703/5000000)), (116,(4884703/5000000)), (124,-2), (130,-2)], (3646316030787419/9351250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((84501310069/93512500000) : ℚ) : ℝ)*P.X 0+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 0+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 1+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 1+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 2+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 2+((((84501310069/93512500000) : ℚ) : ℝ)*P.X 3+((((84501310069/93512500000) : ℚ) : ℝ)*P.Y 3+((((4884703/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((4884703/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((3646316030787419/9351250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(43151/100000),(6329/12500)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (36961/12500) (206593/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true false (Scalars.Block500.entry 4) (Scalars.Block500.checked 4) angles (36961/12500) (206593/50000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 4).lower = ((43151/100000) : ℚ) by rfl, show (Scalars.Block500.entry 4).upper = ((6329/12500) : ℚ) by rfl, show (Scalars.Block500.entry 4).left = ((4884703/5000000) : ℚ) by rfl, show (Scalars.Block500.entry 4).right = ((99980289/100000000) : ℚ) by rfl, show min ((4884703/5000000) : ℚ) ((99980289/100000000) : ℚ) = ((4884703/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_5 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(0,(472318907797/374050000000)), (1,(472318907797/374050000000)), (2,(472318907797/374050000000)), (3,(472318907797/374050000000)), (4,(472318907797/374050000000)), (5,(472318907797/374050000000)), (6,(472318907797/374050000000)), (7,(472318907797/374050000000)), (108,(99980289/100000000)), (116,(99980289/100000000)), (124,-2), (130,-2)], (2989306367447213/4675625000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((472318907797/374050000000) : ℚ) : ℝ)*P.X 0+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 0+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 1+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 1+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 2+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 2+((((472318907797/374050000000) : ℚ) : ℝ)*P.X 3+((((472318907797/374050000000) : ℚ) : ℝ)*P.Y 3+((((99980289/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+((((99980289/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 8)))))))))))≤(((2989306367447213/4675625000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 0 4 (by decide) ⟨(-203/100000),(2281/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(43151/100000),(6329/12500)⟩)
    (Frame.Block003.phase0 H prior) (Frame.Block003.phase8 H prior) (prior ⟨44,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 4)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad0 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 0 4∈Set.Icc (36961/12500) (206593/50000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 0 4 (by decide) true true (Scalars.Block500.entry 4) (Scalars.Block500.checked 4) angles (36961/12500) (206593/50000) rad
  rw [show Contraction.Diameter.finish 0 4 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (0 : Fin 8).val = 0 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 4).lower = ((43151/100000) : ℚ) by rfl, show (Scalars.Block500.entry 4).upper = ((6329/12500) : ℚ) by rfl, show (Scalars.Block500.entry 4).left = ((4884703/5000000) : ℚ) by rfl, show (Scalars.Block500.entry 4).right = ((99980289/100000000) : ℚ) by rfl, show max ((4884703/5000000) : ℚ) ((99980289/100000000) : ℚ) = ((99980289/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_6 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(4,(-84501310069/93512500000)), (5,(-84501310069/93512500000)), (6,(-84501310069/93512500000)), (7,(-84501310069/93512500000)), (8,(-84501310069/93512500000)), (9,(-84501310069/93512500000)), (10,(-84501310069/93512500000)), (11,(-84501310069/93512500000)), (112,(4884703/5000000)), (120,(4884703/5000000)), (126,-2), (134,-2)], (-4803814976112581/9351250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 2+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 2+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 3+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 3+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 4+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 4+((((-84501310069/93512500000) : ℚ) : ℝ)*P.X 5+((((-84501310069/93512500000) : ℚ) : ℝ)*P.Y 5+((((4884703/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((4884703/5000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-4803814976112581/9351250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(10219/50000),(25203/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(6171/12500),(56849/100000)⟩)
    (Frame.Block003.phase4 H prior) (Frame.Block003.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad4 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (36961/12500) (82637/20000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true false (Scalars.Block500.entry 5) (Scalars.Block500.checked 5) angles (36961/12500) (82637/20000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 5).lower = ((6171/12500) : ℚ) by rfl, show (Scalars.Block500.entry 5).upper = ((56849/100000) : ℚ) by rfl, show (Scalars.Block500.entry 5).left = ((99980289/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 5).right = ((4884703/5000000) : ℚ) by rfl, show min ((99980289/100000000) : ℚ) ((4884703/5000000) : ℚ) = ((4884703/5000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_7 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(4,(-188927105873/149620000000)), (5,(-188927105873/149620000000)), (6,(-188927105873/149620000000)), (7,(-188927105873/149620000000)), (8,(-188927105873/149620000000)), (9,(-188927105873/149620000000)), (10,(-188927105873/149620000000)), (11,(-188927105873/149620000000)), (112,(99980289/100000000)), (120,(99980289/100000000)), (126,-2), (134,-2)], (-1165869170342283/1870250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 2+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 2+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 3+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 3+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 4+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 4+((((-188927105873/149620000000) : ℚ) : ℝ)*P.X 5+((((-188927105873/149620000000) : ℚ) : ℝ)*P.Y 5+((((99980289/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+((((99980289/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 8)))))))))))≤(((-1165869170342283/1870250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 4 (by decide) ⟨(10219/50000),(25203/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(6171/12500),(56849/100000)⟩)
    (Frame.Block003.phase4 H prior) (Frame.Block003.phase12 H prior) (prior ⟨57,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 5)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad4 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 6∈Set.Icc (36961/12500) (82637/20000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 4 (by decide) true true (Scalars.Block500.entry 5) (Scalars.Block500.checked 5) angles (36961/12500) (82637/20000) rad
  rw [show Contraction.Diameter.finish 2 4 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 5).lower = ((6171/12500) : ℚ) by rfl, show (Scalars.Block500.entry 5).upper = ((56849/100000) : ℚ) by rfl, show (Scalars.Block500.entry 5).left = ((99980289/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 5).right = ((4884703/5000000) : ℚ) by rfl, show max ((99980289/100000000) : ℚ) ((4884703/5000000) : ℚ) = ((99980289/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_8 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(2113674459463/229350000000)), (7,(2113674459463/229350000000)), (34,-2), (114,(16017423/50000000)), (116,(16017423/50000000))], (365665681487099/382250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((2113674459463/229350000000) : ℚ) : ℝ)*P.X 3+((((2113674459463/229350000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((16017423/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((16017423/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((365665681487099/382250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (318521/100000) (438771/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false false (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show min ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((16017423/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_9 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(970547265071/76450000000)), (7,(970547265071/76450000000)), (34,-2), (114,(11326663/25000000)), (116,(11326663/25000000))], (14526180916317657/7645000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((970547265071/76450000000) : ℚ) : ℝ)*P.X 3+((((970547265071/76450000000) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((11326663/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((11326663/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((14526180916317657/7645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(9437/20000),(1277/2500)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase8 H prior) (prior ⟨59,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (318521/100000) (438771/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show max ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((11326663/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_10 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(-168178727691/159775000000)), (7,(-168178727691/159775000000)), (8,(-168178727691/159775000000)), (9,(-168178727691/159775000000)), (10,(-168178727691/159775000000)), (11,(-168178727691/159775000000)), (12,(-168178727691/159775000000)), (13,(-168178727691/159775000000)), (114,(97894797/100000000)), (122,(97894797/100000000)), (128,-2), (136,-2)], (-9509329799832213/15977500000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 3+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 3+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 4+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 4+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 5+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 5+((((-168178727691/159775000000) : ℚ) : ℝ)*P.X 6+((((-168178727691/159775000000) : ℚ) : ℝ)*P.Y 6+((((97894797/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((97894797/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-9509329799832213/15977500000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(6269/12500),(56543/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (159861/50000) (110431/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true false (Scalars.Block500.entry 7) (Scalars.Block500.checked 7) angles (159861/50000) (110431/25000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 7).lower = ((6269/12500) : ℚ) by rfl, show (Scalars.Block500.entry 7).upper = ((56543/100000) : ℚ) by rfl, show (Scalars.Block500.entry 7).left = ((99998859/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 7).right = ((97894797/100000000) : ℚ) by rfl, show min ((99998859/100000000) : ℚ) ((97894797/100000000) : ℚ) = ((97894797/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_11 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(6,(-116176835361/79887500000)), (7,(-116176835361/79887500000)), (8,(-116176835361/79887500000)), (9,(-116176835361/79887500000)), (10,(-116176835361/79887500000)), (11,(-116176835361/79887500000)), (12,(-116176835361/79887500000)), (13,(-116176835361/79887500000)), (114,(99998859/100000000)), (122,(99998859/100000000)), (128,-2), (136,-2)], (-728312580878109/998593750000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 3+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 3+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 4+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 4+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 5+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 5+((((-116176835361/79887500000) : ℚ) : ℝ)*P.X 6+((((-116176835361/79887500000) : ℚ) : ℝ)*P.Y 6+((((99998859/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+((((99998859/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 8+((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 8)))))))))))≤(((-728312580878109/998593750000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 4 (by decide) ⟨(33929/100000),(18949/50000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(6269/12500),(56543/100000)⟩)
    (Frame.Block003.phase6 H prior) (Frame.Block003.phase14 H prior) (prior ⟨62,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 7)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad6 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 7∈Set.Icc (159861/50000) (110431/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 4 (by decide) true true (Scalars.Block500.entry 7) (Scalars.Block500.checked 7) angles (159861/50000) (110431/25000) rad
  rw [show Contraction.Diameter.finish 3 4 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 7).lower = ((6269/12500) : ℚ) by rfl, show (Scalars.Block500.entry 7).upper = ((56543/100000) : ℚ) by rfl, show (Scalars.Block500.entry 7).left = ((99998859/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 7).right = ((97894797/100000000) : ℚ) by rfl, show max ((99998859/100000000) : ℚ) ((97894797/100000000) : ℚ) = ((99998859/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_12 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(8,(4040417159149/434200000000)), (9,(4040417159149/434200000000)), (36,-2), (116,(32896553/100000000)), (118,(32896553/100000000))], (4311125108811983/4342000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4040417159149/434200000000) : ℚ) : ℝ)*P.X 4+((((4040417159149/434200000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((32896553/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((32896553/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((4311125108811983/4342000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(9437/20000),(1277/2500)⟩ ⟨(60619/100000),(64381/100000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase8 H prior) (Frame.Block003.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad8 H prior
  have radRight := Frame.Block003.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (322303/100000) (109599/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false false (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show min ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((32896553/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_13 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(8,(1373942160717/108550000000)), (9,(1373942160717/108550000000)), (36,-2), (116,(11358159/25000000)), (118,(11358159/25000000))], (5156404929170901/2713750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1373942160717/108550000000) : ℚ) : ℝ)*P.X 4+((((1373942160717/108550000000) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((11358159/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((11358159/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((5156404929170901/2713750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(9437/20000),(1277/2500)⟩ ⟨(60619/100000),(64381/100000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase8 H prior) (Frame.Block003.phase10 H prior) (prior ⟨63,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad8 H prior
  have radRight := Frame.Block003.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (322303/100000) (109599/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show max ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((11358159/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_14 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(10,(4040417159149/434200000000)), (11,(4040417159149/434200000000)), (38,-2), (118,(32896553/100000000)), (120,(32896553/100000000))], (4311125108811983/4342000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4040417159149/434200000000) : ℚ) : ℝ)*P.X 5+((((4040417159149/434200000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((32896553/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((32896553/100000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((4311125108811983/4342000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60619/100000),(64381/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase10 H prior) (Frame.Block003.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad10 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (322303/100000) (109599/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false false (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show min ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((32896553/100000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_15 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(10,(1373942160717/108550000000)), (11,(1373942160717/108550000000)), (38,-2), (118,(11358159/25000000)), (120,(11358159/25000000))], (5156404929170901/2713750000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1373942160717/108550000000) : ℚ) : ℝ)*P.X 5+((((1373942160717/108550000000) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((11358159/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((11358159/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((5156404929170901/2713750000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(60619/100000),(64381/100000)⟩ ⟨(73919/100000),(15563/20000)⟩ (some ⟨(1067/10000),(3753/25000)⟩)
    (Frame.Block003.phase10 H prior) (Frame.Block003.phase12 H prior) (prior ⟨66,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 8)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad10 H prior
  have radRight := Frame.Block003.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (322303/100000) (109599/25000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block500.entry 8) (Scalars.Block500.checked 8) angles (322303/100000) (109599/25000) rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 8).lower = ((1067/10000) : ℚ) by rfl, show (Scalars.Block500.entry 8).upper = ((3753/25000) : ℚ) by rfl, show (Scalars.Block500.entry 8).left = ((32896553/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 8).right = ((11358159/25000000) : ℚ) by rfl, show max ((32896553/100000000) : ℚ) ((11358159/25000000) : ℚ) = ((11358159/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_16 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(12,(2113674459463/229350000000)), (13,(2113674459463/229350000000)), (40,-2), (120,(16017423/50000000)), (122,(16017423/50000000))], (365665681487099/382250000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((2113674459463/229350000000) : ℚ) : ℝ)*P.X 6+((((2113674459463/229350000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((16017423/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((16017423/50000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((365665681487099/382250000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(73919/100000),(15563/20000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase12 H prior) (Frame.Block003.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad12 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (318521/100000) (438771/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false false (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show min ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((16017423/50000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_17 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(12,(970547265071/76450000000)), (13,(970547265071/76450000000)), (40,-2), (120,(11326663/25000000)), (122,(11326663/25000000))], (14526180916317657/7645000000000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((970547265071/76450000000) : ℚ) : ℝ)*P.X 6+((((970547265071/76450000000) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((11326663/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((11326663/25000000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((14526180916317657/7645000000000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(73919/100000),(15563/20000)⟩ ⟨(43551/50000),(91071/100000)⟩ (some ⟨(519/5000),(14967/100000)⟩)
    (Frame.Block003.phase12 H prior) (Frame.Block003.phase14 H prior) (prior ⟨68,by decide⟩)
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 6)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block003.rad12 H prior
  have radRight := Frame.Block003.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (318521/100000) (438771/100000) := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block500.entry 6) (Scalars.Block500.checked 6) angles (318521/100000) (438771/100000) rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 6).lower = ((519/5000) : ℚ) by rfl, show (Scalars.Block500.entry 6).upper = ((14967/100000) : ℚ) by rfl, show (Scalars.Block500.entry 6).left = ((16017423/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 6).right = ((11326663/25000000) : ℚ) by rfl, show max ((16017423/50000000) : ℚ) ((11326663/25000000) : ℚ) = ((11326663/25000000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked ⟨row_2 H prior, row_3 H prior, row_4 H prior, row_5 H prior, row_6 H prior, row_7 H prior, row_8 H prior, row_9 H prior, row_10 H prior, row_11 H prior, row_12 H prior, row_13 H prior, row_14 H prior, row_15 H prior, row_16 H prior, row_17 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block048
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block049
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block016.entry ++
  (List.finRange 12).map Scalars.Block017.entry ++
  (List.finRange 12).map Scalars.Block020.entry ++
  (List.finRange 12).map Scalars.Block021.entry ++
  (List.finRange 12).map Scalars.Block022.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block016.checked j
  · rw [← hj]; exact Scalars.Block017.checked j
  · rw [← hj]; exact Scalars.Block020.checked j
  · rw [← hj]; exact Scalars.Block021.checked j
  · rw [← hj]; exact Scalars.Block022.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨349, r"00C1&0RRHs1@cBIBSi/Y0]_EMb%p:;*J,tNs-SQxpbuKBh5+^/Nl-&vs63u^:nmMJzT0y09=L&s0q.,-sK2WWdA$0PSGu!Q.9fpX)t+z8J%B(S1K,+!VSE,C?m)N0F;FV_tp.arT6#Zwu-BoEdlpa!2eIV.0DC4,PzSQ*.p6s&EHDSNlFH)w[6RA0yw=JCFux]l?(6p%aVJIqp0Don7(gD?)06=2;O8w[9=mrs0qvPUz#iL@EDPwclEBW3V0%31B?tXEFbAnozSn9xwkNaydm9i32e-(@0DFc^PzSi:%L03rEV3[MvP&a7&5[c&2XfS"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block003.before Frame.Block003.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block003.cols Frame.Block003.before Frame.Block003.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block003.cols Frame.Block003.before Frame.Block003.other
    sectors itemsPayload manualRows prior (Frame.Block003.other_actual H prior)
    sectors_checked items_checked trivial

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block049
end
