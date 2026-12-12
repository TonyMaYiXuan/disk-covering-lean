module

public import DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroMarkedCut

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Mothers B18.K9.Shell.Ears.NinePath.Ring B18.Caps.Quad.B18Actual.QuadLedger
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Ears.Caps.EarCapTariff Cuts.CutOwners Cuts.CutPrices
open scoped Classical BigOperators
noncomputable section
variable {n:ℕ} (D:RadialStrictVoronoiCover n Root.radius)

def charge (t:ℚ) (i:Fin D.B):ℝ:=(t:ℝ)*edgeTurn D i-wedge D i
def finish (v:Rate) (back:Bool) (i j:Fin D.B):ℝ:=
  (atStart v back:ℝ)*radial (outerRadius D i)+(atEnd v back:ℝ)*radial (outerRadius D j)

theorem ordinary (v:Rate) (back:Bool) (plain:v.triple=false) (span:v.span=0) (ts:0≤v.turn)
    (pay:check v 47 (region v)=true) (i:Fin D.B) (plainFace:face D i∈layer D (Q D) 1):
    charge D v.turn i+area (assigned D i) upperRadius+finish D v back i (N D i)≤(v.ceiling:ℝ):=by
  obtain ⟨a,b,diff⟩:=boundary_labels D i
  have non:¬starts D i:=by
    intro yes
    have bad:face D i∈layer D (Q D) 0:=(pure_iff D _).mp (tag D i yes).link.pure
    have z:((face D i).val∩Q D).card=0:=(Finset.mem_filter.mp bad).2
    have l:((face D i).val∩Q D).card=1:=(Finset.mem_filter.mp plainFace).2
    omega
  have E:=ordinary_edge D (D.rho_lt.trans radius_lt_upperRadius) i
  have paid:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry.originalEdge D v back false plain span ts pay i (N D i) (face D i)
    diff a b _ _ _ E
  rw [assigned,dite_eq_right non]
  dsimp only [charge,finish,B18.K9.Shell.Ears.NinePath.Retained.wedge,wedge,B18.Caps.Quad.B18Actual.QuadLedger.norm] at *
  linarith only [paid]

theorem ear (v:Rate) (back:Bool) (plain:v.triple=false) (span:v.span=1) (ts:0≤v.turn)
    (pay:check v 47 (region v)=true) (i:Fin D.B) (there:starts D i):
    charge D v.turn i+charge D v.turn (N D i)+area (assigned D i) upperRadius+
      area (assigned D (N D i)) upperRadius+finish D v back i (N D (N D i))≤(v.ceiling:ℝ):=by
  let A:=tag D i there
  let to_:=N D (N D i)
  have hAi : A.i = i := rfl
  have h:=A.link
  have E:=cut_edge D (D.rho_lt.trans radius_lt_upperRadius) h
  have localPrice:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry.originalEdge D v back true plain span ts pay i to_ A.x.val h.distinct
    h.endpoints.1 h.endpoints.2 _ _ _ E
  have exactArea:=ear_identity D h
  rw [hAi] at exactArea localPrice
  have scale:0<2*upperRadius^2:=by norm_num [upperRadius,upperRadiusQ]
  have eq:area (face D i) upperRadius=wedge D i+wedge D (N D i)-B18.Caps.Quad.B18Actual.QuadLedger.norm D (O D i) (O D to_):=by
    have hU : upperRadius ≠ 0 := by norm_num [upperRadius,upperRadiusQ]
    apply (mul_right_cancel₀ scale.ne')
    dsimp [wedge,B18.Caps.Quad.B18Actual.QuadLedger.norm,to_]
    rw [mul_comm (area _ _) _]
    field_simp [hU]
    linarith only [exactArea]
  have hsame : face D (N D i) = face D i := by simpa only [hAi] using h.same
  simp only [assigned,dite_eq_left there,dite_eq_right (successor_off D there),hsame]
  dsimp only [charge,finish,B18.K9.Shell.Ears.NinePath.Retained.wedge,B18.Caps.Quad.B18Actual.QuadLedger.norm] at *
  change _≤_ at localPrice
  linarith only [localPrice,eq]

theorem cut (v:Rate) (back:Bool) (kind:v.triple=true) (ts:0≤v.turn)
   (ok:check v 47 (region v)=true) {i:Fin D.B} {m:Nat} (hb:D.B=17) (lo:1≤m) (hi:m≤8) (span:m-1≤v.span)
   (W:Classification.ThreeEdge.Cut D i (path D i m)) (f g j:D.Face) (aF:O D i∈f.val) (pF:W.p∈f.val)
   (pG:W.p∈g.val) (sG:W.s∈g.val) (sJ:W.s∈j.val) (bJ:O D (path D i m)∈j.val):
    (∑s∈steps D i m,charge D v.turn s)+(∑t∈Classification.ThreeEdge.capFaces D W,area t upperRadius)+
      (area f upperRadius+area g upperRadius+area j upperRadius)+finish D v back i (path D i m)≤(v.ceiling:ℝ):=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have flow:=Classification.ThreeEdge.cap_integral D (by omega : 0<m) (by omega : m<D.B) W (fun e=>B18.Caps.Quad.B18Actual.QuadLedger.norm D e.1 e.2)
    (by intro a b;dsimp [B18.Caps.Quad.B18Actual.QuadLedger.norm,cross];ring)
  change (∑t∈Classification.ThreeEdge.capFaces D W,∑e∈directedEdges (positiveTriangle t),B18.Caps.Quad.B18Actual.QuadLedger.norm D e.1 e.2)=
    (∑s∈steps D i m,wedge D s)-B18.Caps.Quad.B18Actual.QuadLedger.norm D (O D i) W.p-B18.Caps.Quad.B18Actual.QuadLedger.norm D W.p W.s-B18.Caps.Quad.B18Actual.QuadLedger.norm D W.s (O D (path D i m)) at flow
  simp_rw [face_norm D] at flow
  have angle : (∑s∈steps D i m,edgeTurn D s)=DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i m):=by
    rw [steps,Finset.sum_image (path_injOn D i (by omega))]
    simpa only [edgeTurn,point,path_step] using Classification.ThreeEdge.turn_sum D W.toChain hU (by omega)
  let a:=D.center (O D i);let b:=D.center (O D (path D i m))
  let cut:=Classification.ThreeEdge.cutArea a (D.center W.p) (D.center W.s) b
  have tel : (cross a b+2*cut)/(2*upperRadius^2)=
      B18.Caps.Quad.B18Actual.QuadLedger.norm D (O D i) W.p+B18.Caps.Quad.B18Actual.QuadLedger.norm D W.p W.s+B18.Caps.Quad.B18Actual.QuadLedger.norm D W.s (O D (path D i m)):=by
    dsimp [cut,B18.Caps.Quad.B18Actual.QuadLedger.norm,Classification.ThreeEdge.cutArea,a,b];ring
  have sign : -(cut/upperRadius^2)≤|cut|/upperRadius^2:=by
    rw [←neg_div]; exact div_le_div_of_nonneg_right (neg_le_abs cut) (sq_nonneg _)
  have pay:=DiskCovering.N30.Lower.B17.Ears.Caps.EarCapGeometry.originalCut D v back kind ts ok i m span lo hi W.toChain f g j aF pF pG sG sJ bJ
  change |cut|/upperRadius^2+(area f upperRadius+area g upperRadius+area j upperRadius)+
    (v.turn:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b-cross a b/(2*upperRadius^2)+
    (atStart v back:ℝ)*radial (outerRadius D i)+(atEnd v back:ℝ)*radial (outerRadius D (path D i m))≤(v.ceiling:ℝ) at pay
  have eq : (cross a b+2*cut)/(2*upperRadius^2)=cross a b/(2*upperRadius^2)+cut/upperRadius^2:=by ring
  rw [eq] at tel
  simp only [charge,finish,Finset.sum_sub_distrib,←Finset.mul_sum,angle]
  have ha : point D i 0 = a := by simp [point, path, a]
  have hb' : point D i m = b := rfl
  rw [ha, hb']
  linarith only [flow,pay,sign,tel]

end
end DiskCovering.N30.Lower.B17.Ears.Caps.EarCapLedger
