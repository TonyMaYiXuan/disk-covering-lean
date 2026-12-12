module

public import DiskCovering.N30.Lower.B18.K9.Path.OneEndpoint
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.K9.Path.OneEndpoint
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Path.NinePath.Neighbor
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.OriginalEars
open scoped BigOperators
noncomputable section

def tax (s : ℝ):=max 0 (0.1573*(3.770^2-s))
def taxQ (s : ℚ):=max 0 (0.1573*(3.770^2-s))
def sheet : Tariff:=⟨8.5,1.9374,1/2⟩
theorem ordinary_checked : TwoEars.Endpoints.RadiusCredit.tree (t:=sheet) false taxQ 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

def params : Fin 10→ℚ×ℚ:=![(0,1.8736),(0.5,2.3409),(0.8,2.6302),(1,2.825),(1.2,3.0208),
  (1.45,3.2666),(1.7,3.5133),(2,3.8102),(2.4,4.2069),(3,4.8034)]
def cutTariff : DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint.Tariff 10:=⟨8.5,2.977,0.1573,3.770,params⟩
abbrev line:=DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint.line cutTariff
theorem lines_checked : ∀i,0≤(line i).quad ∧ cutTree (line i) 15 0 32768=true:=by native_decide
theorem cut_checked : DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint.tree cutTariff 18 0 0.5654=true:=by native_decide

theorem cut {a b : Point} {t d u : ℝ} (G : EarGeometry a b t d) (low : (q:ℝ)-1≤u)
    (other : ((q:ℝ)-1)*u≤((q:ℝ)*length a)*((q:ℝ)*length b)) :
    8.5*t-2.977-tax (u^2)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
  simpa only [cutTariff,DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint.tax,tax,Rat.cast_ofScientific] using
    DiskCovering.N30.Lower.B18.K9.Path.NinePath.OneEndpoint.cut cutTariff (by norm_num [cutTariff]) (by norm_num [cutTariff])
      (by norm_num [cutTariff,q,upperRadiusQ]) lines_checked cut_checked G low other

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def radius (i : Fin D.B):=(q:ℝ)*length (D.center (O D i))

theorem ordinary (hU : D.rho<upperRadius) (i j : Fin D.B) (side : j=i ∨ j=N D i) :
    8.5*Classification.ShortCaps.edgeTurn D i-1.9374+tax ((radius D j)^2)≤Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,A,B,_⟩:=located_pair D i hU
  have anti : Antitone tax:=fun _ _ h=>max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num))
  have emb (x : ℚ) : tax (x:ℝ)=(taxQ x:ℝ):=by norm_num [tax,taxQ]
  have h:=TwoEars.Endpoints.RadiusCredit.certificate false taxQ tax anti emb (t:=sheet) (by norm_num [sheet]) (by norm_num [sheet]) ordinary_checked S
  norm_num only [sheet,Bool.false_eq_true,ite_false,add_zero,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
  have low : S.floorRadius≤(radius D j)^2:=by rw [radius,mul_pow,length_sq];rcases side with rfl|rfl;exact A;exact B
  dsimp only [Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord]
  linarith only [h,anti low]

theorem boundary (hU : D.rho<upperRadius) (root : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center) (hb : D.B=18) (two : ears D=2)
    (span : Classification.ShortCaps.MixedSpan D) :
    20.328+(∑f∈layer D (Q D) 1,H D f)+(∑f∈layer D (Q D) 0,B16.StarFaceGeometry.area f upperRadius)≤
      ∑ f : D.Face,B16.StarFaceGeometry.area f upperRadius:=by
  have floor (i : Fin D.B) : (q:ℝ)-1≤radius D i:=by
    have far:=(sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary i))
    have h:=mul_le_mul_of_nonneg_left far (by norm_num [q,upperRadiusQ] : 0≤(q:ℝ))
    have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
    dsimp only [radius];linarith only [h,qi]
  have pos (j : Fin D.B) : 0≤radius D j:=(by norm_num [q,upperRadiusQ] : 0≤(q:ℝ)-1).trans (floor j)
  have total:=component_account D root hb two span 8.5 1.9374 (1.9374+2.977)
    (fun j=>by have h:=ordinary D hU j j (Or.inl rfl); dsimp only [tax] at h; linarith only [h,le_max_left (0:ℝ) (0.1573*(3.770^2-(radius D j)^2))])
    (fun f j v link side=>by
      have G:=ear_geometry D hU f.property link
      rcases side with side|side
      · have geo:=cut G (floor v) (by rw [side];exact mul_le_mul_of_nonneg_right (floor j) (pos _))
        have ord:=ordinary D hU v v (Or.inl rfl)
        dsimp only [H,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,Classification.ShortCaps.edgeTurn] at geo ord ⊢
        linarith only [geo,ord]
      · have geo:=cut G (floor j) (by
          have ha := floor (N D (N D j))
          have hb' := pos j
          dsimp only [radius] at ha hb' ⊢
          nlinarith only [ha,hb'])
        have ord:=ordinary D hU v j (Or.inr side.symm)
        dsimp only [H,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,Classification.ShortCaps.edgeTurn] at geo ord ⊢
        linarith only [geo,ord])
  linarith only [total,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.K9.Path.NinePath.Neighbor
