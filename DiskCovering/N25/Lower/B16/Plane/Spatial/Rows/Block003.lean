module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
public import DiskCovering.N25.Lower.B16.Plane.Contraction.OwnerLens
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Scalars.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003

@[expose] public section

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block030
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block011.entry ++
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block011.checked j
  · rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨389, r"0RdA(0ssSr1@cBIRaFQF0st~IAAkS/l.*Hf/i~gHGXPpa0w4/eL$3p)&*b8qIxspdP[CurO/92?0X7SO#Qpl_qq?])sG.P(JylQ#0qZJ&pbuSCRRDXc[ltim?npMg2c,%CfITo!6ani3-Ghp$+64f59[q-!Ps3dRKo41Ts(;M:SyTb(dg[DL1Kd:rKpyI,3IO+&C]PEa:4Jbg4?9*T0D8cnC.E4o-Xod?v.d+AJ*ZFz0quf,pbvNyH2]0;hM*5aEYtz$096!"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block030
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block031
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩
  rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨419, r"0RdA(0]]b~2nPiOGc@Cu0surqO9fzeUodHQ&qG-sa+t&c1KJ[0FJoO@0HO/pU.xp%rU0Z03SbIQFd@h?at4xKDgMVKBJqLo2]LdAco)[Cd+Wje[^H90TGYP/Q7m$Y=nblE=PIntuG2dDUJy7KMgd=70[#92W%PdsBPauzF-+kaN&pa$.iCah5P?A[06QN80?q.X]^*Ks!UE&;5H1V:.ye3muLtYEk3280KsZ7YfLKgR3ys%hm3SP4-q*53LvLAU3.AJk9I@A_pjQC6$N/SRV!RA$4;?JaUX_=B#t.hvUJvWQPyr%e!UVy9f;Nz_MQYG%fB/FA]eD.Q0N_t(p-rj8IQSgZLxxxZK*WYP-Dn)/7zKa@/FA]G4!C8&,=x]*EEmKYM-u^qf$ShY2yg,n9_EJ(EJV,]9!QnMp)dyoR#ZZuPoZsJ]B5iZ+4Mh0iCe1!$^=hDz?)a6jg/4a!LBudv_za;3b^GWW+,6S!:)A=wrUtv61r9g&^IO]VNwhG9O228)uo6)0CUGC04"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block031
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block032
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨385, r"00C1&0RRJm1q1?EM0E!S0RUt(&j$c,j4$tnqjTNW2TG?^pbni,wLl$8b*g^m0PNKOx5oM?v!8D,4#J/gpbpZYoS+W!??W]O.])1ELhwFufDRBZ(x48)4)UN5Id7t%(Y#MDpaX-nw5S8Ha@zVaE^uhar2rft9mPN$fI1aGcJ-o:PMzj[r2rft9mPN$fI1aGdi_nNUZv/Ng#a8NU8O)B-J*F9F8cq+r2rft9mPN$Kpo]k=@-%OKL#,Z0]8d,3&sHAFBk)aykHIx0RT8a"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block032
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block033
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block012.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block012.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(14,(393391/13284)), (15,(393391/13284)), (28,-2), (108,(229201/500000)), (122,(229201/500000))], (1104248537/246000000)⟩,
  ⟨#[(4,(393391/13284)), (5,(393391/13284)), (32,-2), (112,(229201/500000)), (114,(229201/500000))], (1104248537/246000000)⟩,
  ⟨#[(6,(11649931/396040)), (7,(11649931/396040)), (34,-2), (114,(229201/500000)), (116,(229201/500000))], (882936620559/198020000000)⟩,
  ⟨#[(8,(23455989/797180)), (9,(23455989/797180)), (36,-2), (116,(229201/500000)), (118,(229201/500000))], (1777705950321/398590000000)⟩,
  ⟨#[(10,(23455989/797180)), (11,(23455989/797180)), (38,-2), (118,(229201/500000)), (120,(229201/500000))], (1777705950321/398590000000)⟩,
  ⟨#[(12,(11649931/396040)), (13,(11649931/396040)), (40,-2), (120,(229201/500000)), (122,(229201/500000))], (882936620559/198020000000)⟩]

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨345, r"0RdA(0ssQp1@cBIL@[S(0su86JP!a+cy@D;Z]qwg.Ho*xffxaU0C+$;6anajm]13#dVxS50qTVSTw3weF=hL82ZRskKpucV1ps-:rW66[tE+G)3NV8Q0Pul5C.D.5FrW[eUOIq1!w1XDfqf1z&.FtV4=4*ffIT3fZUpqg5HNnY2oupGJrIBo0Q7/=C.D@9P=oS[FRB1NajZ48dg^6Kv+6#r)+_2F0D1v:6anakXD^n(PZ&1a3uxoE+U#h;Ve/OCqS[i_PzVFjJy4(zd:$GAw+,jq06S"⟩

@[no_expose] def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row :=
  DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.itemsData .distinct Frame.Block002.before Frame.Block002.other sectors itemsPayload manualRows

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 274))) (data) = true := by
  native_decide

private theorem items_checked :
    DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.checkItems Frame.Block002.cols Frame.Block002.before Frame.Block002.other
      .distinct sectors itemsPayload manualRows.length = true := by
  native_decide

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(14,(393391/13284)), (15,(393391/13284)), (28,-2), (108,(229201/500000)), (122,(229201/500000))], (1104248537/246000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((393391/13284) : ℚ) : ℝ)*P.X 7+((((393391/13284) : ℚ) : ℝ)*P.Y 7+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((1104248537/246000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 7 1 (by decide) ⟨(2153/2500),(92253/100000)⟩ ⟨(-59/3125),(173/3125)⟩ none
    (Frame.Block002.phase14 H prior) (Frame.Block002.phase0 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad14 H prior
  have radRight := Frame.Block002.rad0 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 7 0∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 0 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 7 1 (by decide) false true (Scalars.Block500.entry 0) (Scalars.Block500.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 7 1 = (0 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (0 : Fin 8) = (0 : Fin 10) by decide, show 2 * (7 : Fin 8).val = 14 by decide, show 2 * (0 : Fin 8).val = 0 by decide] at h
  rw [show (Scalars.Block500.entry 0).lower = ((5859/100000) : ℚ) by rfl, show (Scalars.Block500.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 0).left = ((1830283/10000000) : ℚ) by rfl, show (Scalars.Block500.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((1830283/10000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(4,(393391/13284)), (5,(393391/13284)), (32,-2), (112,(229201/500000)), (114,(229201/500000))], (1104248537/246000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((393391/13284) : ℚ) : ℝ)*P.X 2+((((393391/13284) : ℚ) : ℝ)*P.Y 2+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))))))≤(((1104248537/246000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 2 1 (by decide) ⟨(2433/12500),(3361/12500)⟩ ⟨(32747/100000),(243/625)⟩ none
    (Frame.Block002.phase4 H prior) (Frame.Block002.phase6 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 0)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad4 H prior
  have radRight := Frame.Block002.rad6 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 2 3∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 4 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 2 1 (by decide) false true (Scalars.Block500.entry 0) (Scalars.Block500.checked 0) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 2 1 = (3 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (2 : Fin 8) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show 2 * (2 : Fin 8).val = 4 by decide, show 2 * (3 : Fin 8).val = 6 by decide] at h
  rw [show (Scalars.Block500.entry 0).lower = ((5859/100000) : ℚ) by rfl, show (Scalars.Block500.entry 0).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 0).left = ((1830283/10000000) : ℚ) by rfl, show (Scalars.Block500.entry 0).right = ((229201/500000) : ℚ) by rfl, show max ((1830283/10000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(6,(11649931/396040)), (7,(11649931/396040)), (34,-2), (114,(229201/500000)), (116,(229201/500000))], (882936620559/198020000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((11649931/396040) : ℚ) : ℝ)*P.X 3+((((11649931/396040) : ℚ) : ℝ)*P.Y 3+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))))))≤(((882936620559/198020000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 3 1 (by decide) ⟨(32747/100000),(243/625)⟩ ⟨(46117/100000),(2089/4000)⟩ none
    (Frame.Block002.phase6 H prior) (Frame.Block002.phase8 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad6 H prior
  have radRight := Frame.Block002.rad8 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 3 4∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 6 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 3 1 (by decide) false true (Scalars.Block500.entry 1) (Scalars.Block500.checked 1) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 3 1 = (4 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (3 : Fin 8) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show 2 * (3 : Fin 8).val = 6 by decide, show 2 * (4 : Fin 8).val = 8 by decide] at h
  rw [show (Scalars.Block500.entry 1).lower = ((7237/100000) : ℚ) by rfl, show (Scalars.Block500.entry 1).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 1).left = ((11270169/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 1).right = ((229201/500000) : ℚ) by rfl, show max ((11270169/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(8,(23455989/797180)), (9,(23455989/797180)), (36,-2), (116,(229201/500000)), (118,(229201/500000))], (1777705950321/398590000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((23455989/797180) : ℚ) : ℝ)*P.X 4+((((23455989/797180) : ℚ) : ℝ)*P.Y 4+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))))))≤(((1777705950321/398590000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 4 1 (by decide) ⟨(46117/100000),(2089/4000)⟩ ⟨(59411/100000),(65589/100000)⟩ none
    (Frame.Block002.phase8 H prior) (Frame.Block002.phase10 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad8 H prior
  have radRight := Frame.Block002.rad10 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 4 5∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 8 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 4 1 (by decide) false true (Scalars.Block500.entry 2) (Scalars.Block500.checked 2) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 4 1 = (5 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (4 : Fin 8) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show 2 * (4 : Fin 8).val = 8 by decide, show 2 * (5 : Fin 8).val = 10 by decide] at h
  rw [show (Scalars.Block500.entry 2).lower = ((3593/50000) : ℚ) by rfl, show (Scalars.Block500.entry 2).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 2).left = ((22384211/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 2).right = ((229201/500000) : ℚ) by rfl, show max ((22384211/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(10,(23455989/797180)), (11,(23455989/797180)), (38,-2), (118,(229201/500000)), (120,(229201/500000))], (1777705950321/398590000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((23455989/797180) : ℚ) : ℝ)*P.X 5+((((23455989/797180) : ℚ) : ℝ)*P.Y 5+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))))))≤(((1777705950321/398590000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 5 1 (by decide) ⟨(59411/100000),(65589/100000)⟩ ⟨(2911/4000),(78883/100000)⟩ none
    (Frame.Block002.phase10 H prior) (Frame.Block002.phase12 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 2)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad10 H prior
  have radRight := Frame.Block002.rad12 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 5 6∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 10 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 5 1 (by decide) false true (Scalars.Block500.entry 2) (Scalars.Block500.checked 2) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 5 1 = (6 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (5 : Fin 8) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show 2 * (5 : Fin 8).val = 10 by decide, show 2 * (6 : Fin 8).val = 12 by decide] at h
  rw [show (Scalars.Block500.entry 2).lower = ((3593/50000) : ℚ) by rfl, show (Scalars.Block500.entry 2).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 2).left = ((22384211/100000000) : ℚ) by rfl, show (Scalars.Block500.entry 2).right = ((229201/500000) : ℚ) by rfl, show max ((22384211/100000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.paid (coordinates H Frame.Block002.cols) ⟨#[(12,(11649931/396040)), (13,(11649931/396040)), (40,-2), (120,(229201/500000)), (122,(229201/500000))], (882936620559/198020000000)⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((11649931/396040) : ℚ) : ℝ)*P.X 6+((((11649931/396040) : ℚ) : ℝ)*P.Y 6+(((-2 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7+((((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12))+(((229201/500000) : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14))))))≤(((882936620559/198020000000) : ℚ) : ℝ)
  push_cast
  have physicalWindow := Contraction.RegionBounds.valid H 6 1 (by decide) ⟨(2911/4000),(78883/100000)⟩ ⟨(2153/2500),(92253/100000)⟩ none
    (Frame.Block002.phase12 H prior) (Frame.Block002.phase14 H prior) True.intro
  have angles := Contraction.RegionBounds.intoSine (c:=(Scalars.Block500.entry 1)) physicalWindow (by decide +kernel)
  have radLeft := Frame.Block002.rad12 H prior
  have radRight := Frame.Block002.rad14 H prior
  norm_num [Contraction.Ray.rad, Set.mem_Icc] at radLeft radRight
  have rad : Contraction.Diameter.radii (P:=P) 6 7∈Set.Icc (56512212957134/23914631173811) 10 := by
    change DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 12 + DiskCovering.N25.Lower.B16.Plane.Short.radiusAt P 14 ∈ _
    constructor <;> linarith only [radLeft.1,radLeft.2,radRight.1,radRight.2]
  have h := Contraction.Diameter.sector H 6 1 (by decide) false true (Scalars.Block500.entry 1) (Scalars.Block500.checked 1) angles (56512212957134/23914631173811) 10 rad
  rw [show Contraction.Diameter.finish 6 1 = (7 : Fin 8) by decide] at h
  simp only [Contraction.Diameter.radii, Contraction.Diameter.cost, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.intercept, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.slope, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.minimum, DiskCovering.N25.Lower.Exact.PolarLinearCertificate.SineChord.maximum, ite_true, ite_false, Bool.false_eq_true] at h
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (6 : Fin 8) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.shellIndex (7 : Fin 8) = (7 : Fin 10) by decide, show 2 * (6 : Fin 8).val = 12 by decide, show 2 * (7 : Fin 8).val = 14 by decide] at h
  rw [show (Scalars.Block500.entry 1).lower = ((7237/100000) : ℚ) by rfl, show (Scalars.Block500.entry 1).upper = ((75789/500000) : ℚ) by rfl, show (Scalars.Block500.entry 1).left = ((11270169/50000000) : ℚ) by rfl, show (Scalars.Block500.entry 1).right = ((229201/500000) : ℚ) by rfl, show max ((11270169/50000000) : ℚ) ((229201/500000) : ℚ) = ((229201/500000) : ℚ) by norm_num] at h
  push_cast at h
  norm_num [Contraction.Diameter.path,Finset.sum_range_succ,half,shellSlot] at h
  norm_num [Contraction.Ray.rad]
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count = 16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) data := by
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Cert.soundWithManual H Frame.Block002.cols Frame.Block002.before Frame.Block002.other
    sectors itemsPayload manualRows prior (Frame.Block002.other_actual H prior)
    sectors_checked items_checked ⟨row_32 H prior, row_33 H prior, row_34 H prior, row_35 H prior, row_36 H prior, row_37 H prior, trivial⟩

attribute [irreducible] itemsPayload data

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block033
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block034
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block009.entry ++
  (List.finRange 12).map Scalars.Block010.entry ++
  (List.finRange 12).map Scalars.Block011.entry ++
  (List.finRange 12).map Scalars.Block012.entry ++
  (List.finRange 12).map Scalars.Block013.entry ++
  (List.finRange 12).map Scalars.Block014.entry ++
  (List.finRange 12).map Scalars.Block015.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map, or_assoc] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block009.checked j
  · rw [← hj]; exact Scalars.Block010.checked j
  · rw [← hj]; exact Scalars.Block011.checked j
  · rw [← hj]; exact Scalars.Block012.checked j
  · rw [← hj]; exact Scalars.Block013.checked j
  · rw [← hj]; exact Scalars.Block014.checked j
  · rw [← hj]; exact Scalars.Block015.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨365, r"0RdA(0RRH+2L%KJG,U_00]_B4ZGZq?Eg,MY1:P?uv)@;fFc%E[.X3p&;(iTE7zjuJ*MR0Sv=TGjt&9QPrKJ[0D7-1Vl[HbAqd~1p;p1h:4)Fp20PO&vpbpUr3IOjQK%fruj7R^QknT1bE;A_4C.DEQk?np0JdOtg^0$K[fIH*[AOpUFvC!-84K_;8ci=KQ2Y!VB0C(@Eiur3_RPxr,FP4??oms[^IA6.OZbks@[aBH=4(C?:0PV0Kpbq~Er~^kHDgf:XG5^Y,]CpveQ%^p9cMxg09mN#=2XTc!r;$2*J+!p~D;q)+w.~M(2*4LbcS60!9mf#:0o%bq0Cyl%5Xl?5HSjRT4mT[nVxSJ;2l+g"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block034
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block035
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectorsList : List DiskCovering.N25.Lower.B16.Plane.Short.Sector :=
  (List.finRange 12).map Scalars.Block012.entry ++
  (List.finRange 12).map Scalars.Block015.entry

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := sectorsList.toArray

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true := by
  intro i
  have hmem : sectors[i] ∈ sectorsList := Array.getElem_mem_toList i.isLt
  simp only [sectorsList, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rw [← hj]; exact Scalars.Block012.checked j
  · rw [← hj]; exact Scalars.Block015.checked j

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨813, r"0RdA(1ONuD2nPlQG&LLv0sura%K:n9VJsU5M!yRU]T+[7(a7l*bc?z=%SI_dVk_!nO1~//$uNL9n]dzp:0@*A[EcpiKpdlR$?hkA.3I-2lCl/..EdY=9A)F:Pv3~Z=PAy8=PHorWw_23hYgm)=wjUmNSd/2vd)NrAP$D!00@Rkym4q4#,Y.iOw4i[k3:koKuiD/FB?x.Cz3!C8+yvR00fizDMF-ktmQB!/x[G!$pJCI-1dWAqU~2UKuon/ALo1yAP2s=fjGXrSkylhBuiOKK:_$2w%YUpoge8RV!+)vNE$5y0z.$F$07WrIVc2,et.^Iz~m4&dM5!eFd@PKY928GW2^MYekv.Lbc~TQ0zf1Pu-w[oO/&LU6DUu[)nWsZA;s1P/yx54s.juf1ku1uJ2(Ww4nRyGfx2+K0crweDR&))6a:j=08C*KTL.Y1j:n-bAUP,m0pY+%xxg4fi4s3-9):^Mm+^-_z)Y?S1i_NMOdvZr8w3tOBp4;OLLj7I2(%uM37;O]m@ayL#Y+/@b@5e2ABJHtSZfJ;0W!+i69?rLFo8VaYw$S%kPKjg-KoP?4,tTv8EP:?NQSVMa:dC21F%EZHH5SYOC4h=-3ivJ0$~HNCJ,H*01:"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block035
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block036
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨511, r"0RdA(0]]d62nPlPLq!_30svPshf82_(7ZfP,(C-(zPum]MhzTiSW66lver@/0#&uN*A.~[zzI/XvbRF[KrV*f02zIF-dx&W%MgE+-3r2^Blg:Frw!(P=GsaKunEKjbt5??SphU4xK/6]4Whw#=WTF&1fT&p=o=6U7!1Zj95i=wSb&v^S4H)8GZ@d6QJ~yxA*KN.de9PxssSj0rxm~)-7wQ;1n~f!iVi$:w%u;E7%.5nLvgT(xf~A1fSzy=3:N[7gfJgQp&&3PACHG)-3s,K0&xQzClDRnu+gI6fbJmvzmJ5#U=SF+bAX)%a0$c*fSf:gFXM*[7#+e9VXP&f#8~SY/K(q=a1)3Lr$Q@*7C/o1p&er]C1fpP3?M;gacBudeE?g^!Xgn83GM+n0a"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block036
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block037
open DiskCovering.Geometry.Basic (dot length sqNorm vsub)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

def data : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := [
  ⟨#[(16,-1), (17,-1), (18,-1), (19,-1), (20,-1), (21,-1), (22,-1), (23,-1)], (-120331/312500)⟩,
  ⟨#[(1,1), (16,(21/100))], (80157/1000000)⟩,
  ⟨#[(1,1), (16,(13/40))], (171299/2000000)⟩,
  ⟨#[(1,1), (16,(1/2))], (96421/1000000)⟩,
  ⟨#[(2,1), (17,(21/100))], (80157/1000000)⟩,
  ⟨#[(2,1), (17,(13/40))], (171299/2000000)⟩,
  ⟨#[(2,1), (17,(1/2))], (96421/1000000)⟩,
  ⟨#[(5,1), (18,(21/100))], (80157/1000000)⟩,
  ⟨#[(14,1), (23,(21/100))], (80157/1000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (15,1), (18,(3/4)), (23,(3/4))], (49609/125000)⟩,
  ⟨#[(26,(125257/125000)), (27,-1)], (553271/1000000)⟩,
  ⟨#[(34,(222861/500000)), (35,-1)], (6519/100000)⟩,
  ⟨#[(36,(222861/500000)), (37,-1)], (6519/100000)⟩,
  ⟨#[(36,(132629/250000)), (37,-1)], (64623/500000)⟩,
  ⟨#[(38,(222861/500000)), (39,-1)], (6519/100000)⟩,
  ⟨#[(38,(132629/250000)), (39,-1)], (64623/500000)⟩,
  ⟨#[(40,(222861/500000)), (41,-1)], (6519/100000)⟩,
  ⟨#[(25,1), (27,1), (31,1)], 1⟩,
  ⟨#[(6,1), (7,1), (19,(3/4)), (34,(-1/10))], (3017/31250)⟩,
  ⟨#[(12,1), (13,1), (22,(3/4)), (40,(-1/10))], (3017/31250)⟩,
  ⟨#[(0,(3/2)), (1,1), (2,1), (3,(3/2)), (16,(5/4)), (17,(5/4)), (26,(-7857933/50000000))], (12350167/50000000)⟩,
  ⟨#[(0,1), (1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,1), (8,1), (9,1), (10,1), (11,1), (12,1), (13,1), (14,1), (15,1)], 1⟩,
  ⟨#[(0,-1), (1,-1), (2,-1), (3,-1), (4,-1), (5,-1), (6,-1), (7,-1), (8,-1), (9,-1), (10,-1), (11,-1), (12,-1), (13,-1), (14,-1), (15,-1)], -1⟩,
  ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩,
  ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩,
  ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩,
  ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩,
  ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩,
  ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩,
  ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩,
  ⟨#[(55,(99999999/100000000)), (85,(-99999999/100000000))], 1⟩,
  ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩,
  ⟨#[(54,(-49999999/100000000)), (55,(4330127/5000000)), (84,(49999999/100000000)), (85,(-4330127/5000000))], 1⟩,
  ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩,
  ⟨#[(58,(-4330127/5000000)), (59,(-49999999/100000000)), (84,(4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(74,(35355339/50000000)), (75,(-35355339/50000000)), (84,(-35355339/50000000)), (85,(35355339/50000000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩,
  ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩,
  ⟨#[(62,(-49999999/100000000)), (63,(-4330127/5000000)), (86,(49999999/100000000)), (87,(4330127/5000000))], 1⟩,
  ⟨#[(62,(-1617619/6250000)), (63,(-48296291/50000000)), (86,(1617619/6250000)), (87,(48296291/50000000))], 1⟩,
  ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩,
  ⟨#[(74,(4330127/5000000)), (75,(49999999/100000000)), (86,(-4330127/5000000)), (87,(-49999999/100000000))], 1⟩,
  ⟨#[(62,(-48296291/50000000)), (63,(-1617619/6250000)), (88,(48296291/50000000)), (89,(1617619/6250000))], 1⟩,
  ⟨#[(62,(-4330127/5000000)), (63,(-49999999/100000000)), (88,(4330127/5000000)), (89,(49999999/100000000))], 1⟩,
  ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩,
  ⟨#[(74,(49999999/100000000)), (75,(4330127/5000000)), (88,(-49999999/100000000)), (89,(-4330127/5000000))], 1⟩,
  ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩,
  ⟨#[(66,(-49999999/100000000)), (67,(-4330127/5000000)), (90,(49999999/100000000)), (91,(4330127/5000000))], 1⟩]

theorem actual_check : ((fun rs : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row => decide (0<rs.length ∧ rs.length≤48) && rs.all (Contraction.Replay.legal 292))) (data) = true := by
  decide +kernel

private theorem row_23 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(42,(1617619/6250000)), (43,(-48296291/50000000)), (76,(-1617619/6250000)), (77,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 0)) ((-1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(48296291/50000000))≤1) (rod H (.central 0) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_24 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(50,(-48296291/50000000)), (51,(1617619/6250000)), (76,(48296291/50000000)), (77,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 0))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 0))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 0))) (point H (.site 2)) ((48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 0) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_25 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(42,(4330127/5000000)), (43,(-49999999/100000000)), (78,(-4330127/5000000)), (79,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_26 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(42,(48296291/50000000)), (43,(-1617619/6250000)), (78,(-48296291/50000000)), (79,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 0)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 0)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 0)) ((-48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(1617619/6250000))≤1) (rod H (.central 1) 0 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_27 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(50,(-1617619/6250000)), (51,(48296291/50000000)), (78,(1617619/6250000)), (79,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 2)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_28 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(50,(-49999999/100000000)), (51,(4330127/5000000)), (78,(49999999/100000000)), (79,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 2)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 2)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 2)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 1) 2 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_29 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(-35355339/50000000)), (75,(-35355339/50000000)), (78,(35355339/50000000)), (79,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 1))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 1))) (point H (.site 8)) ((35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((35355339/50000000),(35355339/50000000))≤1) (rod H (.central 1) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_30 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(55,(99999999/100000000)), (85,(-99999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((99999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).2+(((-99999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) (0,(-99999999/100000000)) (by norm_num [sqNorm] : sqNorm (0,(-99999999/100000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_31 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(54,(-1617619/6250000)), (55,(48296291/50000000)), (84,(1617619/6250000)), (85,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 3)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_32 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(54,(-49999999/100000000)), (55,(4330127/5000000)), (84,(49999999/100000000)), (85,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 3)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 3)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 3)) ((49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 4) 3 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_33 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(58,(-48296291/50000000)), (59,(-1617619/6250000)), (84,(48296291/50000000)), (85,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 4)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_34 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(58,(-4330127/5000000)), (59,(-49999999/100000000)), (84,(4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 4)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_35 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(35355339/50000000)), (75,(-35355339/50000000)), (84,(-35355339/50000000)), (85,(35355339/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((35355339/50000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-35355339/50000000),(35355339/50000000)) (by norm_num [sqNorm] : sqNorm ((-35355339/50000000),(35355339/50000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_36 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(4330127/5000000)), (75,(-49999999/100000000)), (84,(-4330127/5000000)), (85,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 4))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 4))) (point H (.site 8)) ((-4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(49999999/100000000))≤1) (rod H (.central 4) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_37 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(58,(-4330127/5000000)), (59,(49999999/100000000)), (86,(4330127/5000000)), (87,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 4)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 4)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 4)) ((4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 4 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_38 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(62,(-49999999/100000000)), (63,(-4330127/5000000)), (86,(49999999/100000000)), (87,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 5)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 5) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_39 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(62,(-1617619/6250000)), (63,(-48296291/50000000)), (86,(1617619/6250000)), (87,(48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 5)) ((1617619/6250000),(48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((1617619/6250000),(48296291/50000000))≤1) (rod H (.central 5) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_40 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(48296291/50000000)), (75,(1617619/6250000)), (86,(-48296291/50000000)), (87,(-1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-48296291/50000000),(-1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((-48296291/50000000),(-1617619/6250000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_41 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(4330127/5000000)), (75,(49999999/100000000)), (86,(-4330127/5000000)), (87,(-49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).1+(((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 5))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 5))) (point H (.site 8)) ((-4330127/5000000),(-49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((-4330127/5000000),(-49999999/100000000))≤1) (rod H (.central 5) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_42 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(62,(-48296291/50000000)), (63,(-1617619/6250000)), (88,(48296291/50000000)), (89,(1617619/6250000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-48296291/50000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.site 5)).2+((((48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((48296291/50000000),(1617619/6250000)) (by norm_num [sqNorm] : sqNorm ((48296291/50000000),(1617619/6250000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_43 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(62,(-4330127/5000000)), (63,(-49999999/100000000)), (88,(4330127/5000000)), (89,(49999999/100000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 5)).1+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 5)).2+((((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 5)) ((4330127/5000000),(49999999/100000000)) (by norm_num [sqNorm] : sqNorm ((4330127/5000000),(49999999/100000000))≤1) (rod H (.central 6) 5 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_44 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(66,(49999999/100000000)), (67,(-4330127/5000000)), (88,(-49999999/100000000)), (89,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 6)) ((-49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(4330127/5000000))≤1) (rod H (.central 6) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_45 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(49999999/100000000)), (75,(4330127/5000000)), (88,(-49999999/100000000)), (89,(-4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((49999999/100000000) : ℚ) : ℝ)*(point H (.site 8)).1+((((4330127/5000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-49999999/100000000),(-4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((-49999999/100000000),(-4330127/5000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_46 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(74,(1617619/6250000)), (75,(48296291/50000000)), (88,(-1617619/6250000)), (89,(-48296291/50000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((1617619/6250000) : ℚ) : ℝ)*(point H (.site 8)).1+((((48296291/50000000) : ℚ) : ℝ)*(point H (.site 8)).2+((((-1617619/6250000) : ℚ) : ℝ)*(point H (.witness (.central 6))).1+(((-48296291/50000000) : ℚ) : ℝ)*(point H (.witness (.central 6))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 6))) (point H (.site 8)) ((-1617619/6250000),(-48296291/50000000)) (by norm_num [sqNorm] : sqNorm ((-1617619/6250000),(-48296291/50000000))≤1) (rod H (.central 6) 8 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

private theorem row_47 {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) :
    Contraction.Replay.paid (coordinates H Frame.Block003.cols) ⟨#[(66,(-49999999/100000000)), (67,(-4330127/5000000)), (90,(49999999/100000000)), (91,(4330127/5000000))], 1⟩ := by
  rw [Contraction.Advance.paid_iff]
  change ((((-49999999/100000000) : ℚ) : ℝ)*(point H (.site 6)).1+((((-4330127/5000000) : ℚ) : ℝ)*(point H (.site 6)).2+((((49999999/100000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).1+(((4330127/5000000) : ℚ) : ℝ)*(point H (.witness (.central 7))).2)))≤((1 : ℚ) : ℝ)
  push_cast
  have h := unit_projection (point H (.witness (.central 7))) (point H (.site 6)) ((49999999/100000000),(4330127/5000000)) (by norm_num [sqNorm] : sqNorm ((49999999/100000000),(4330127/5000000))≤1) (rod H (.central 7) 6 (by decide +kernel))
  dsimp only [dot,vsub] at h
  linarith only [h]

theorem sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct) (_prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) data := by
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
    change ((((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2+((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2)≤(((553271/1000000) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
    change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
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
    change (((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+(((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2))≤((1 : ℚ) : ℝ)
    push_cast
    have h := tr01.1.1
    change DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 1+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 1 2+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 0≤1 at h
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 2 0] at h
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
    change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((((3/4) : ℚ) : ℝ)*P.arc 6+(((-1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7)))≤(((3017/31250) : ℚ) : ℝ)
    push_cast
    have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 6
    rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
    change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block037
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block038
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering
open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators

private def sectors : Array DiskCovering.N25.Lower.B16.Plane.Short.Sector := #[]

private theorem sectors_checked : ∀ i : Fin sectors.size, (sectors[i]).check = true :=
  fun i => Fin.elim0 i

private def manualRows : List DiskCovering.N25.Lower.Exact.LinearCertificate.Row := []

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨572, r"1p!k,2j~R62LuBE92*!2bz:t$P.8;a4,.ocF.quV9_PpVzToj/65*&3wY0F,]vrW&z7Ujj]CUI.O8e[.v6l=%od7P5,r(@K7XS:(!To,~QLB6FAczV9lmL.d04^oY8+ywf):QFcE(Y,19%ih,bwU!41!ABehy~V*a3CX..N&(yU.,%]r91(mL$5Ji?Z:gJumDUKUM:Iu09_Z]Tp&XE#1K._38kn7Kmk;&$O7!f2ngwNQJ~CZ2-u-]YfuY@01N-t1:22)TtHtS?],k001Pk%$lz[?1=Qn~*Ms!nKrUwYfdjn,AO+oy0ek/_/qLej040P1M_x7=BZva-xB&J54RsX&7k)kjuTi2vFXP_rfL#S(QU&[60J.8&3y2rwQLy1a6o4)OfG&!$0?$z%kT2X+1._;rTtL4dy~m0G9b+j87fD$QaRyvK16*nW1/Wgy-vX,dM1U:?bqJeB#X*1o3$GUnfMuf)2C85Rw6@6hR2l:YM/@AB^35w@BE9wC%UGy5YUsyUz[z1&3fGH+OVZVdTmWAHzzS3VTIHYxkbnpg9mc~k3RMSPHya3nKrZZb0?%YV3o0-BAOH)1kB4KS0V"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block038
end

section
namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block039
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

private def itemsPayload : Exact.Certificate.CompactStream.Payload := ⟨401, r"0RdA(0ssS%2nPlPG,MnY0svJqSAbApKW^qT09_1_9zFHp&.BJibR,iJukrBgj,M]BT$jQUdiwBx[1ni:7eiP_c(HCE=PJ)#U8Xwv*MtW#.)8)EP5:8mTg+E!hOm_?3!^)M7yynC%mUy8ndnUC0QSXzPzSamf[B~-Mic;)dXS(G1JwlpKpw0p3IO&Y$WRBe;t*^lJpoh!2cW8e0Q4nLKpv2)r~_efRRDT^N_vx:WmEy[u&RJP!Jj^_4@sa*0C_Q7r~_d!1wbB]swx2WJ)uws0qu%@pbv0V1ps=Zj3=)q?&vnW2dWAH06kbx6Tq5T154Vl-1~kbQUpL2+AIPC&%]q?v$Pmr9?A1M0QO)&04"⟩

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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block039
end
