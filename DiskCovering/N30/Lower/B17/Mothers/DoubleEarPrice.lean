module

public import DiskCovering.N30.Lower.B18.K9.Path.OneEndpoint
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.K9.Path.OneEndpoint
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B18.TwoEars B18.OriginalEars

open scoped BigOperators
noncomputable section

def tax (s : ℝ):=max 0 (0.192*(3.9^2-s))
def taxQ (s : ℚ):=max 0 (0.192*(3.9^2-s))
def sheet : Tariff:=⟨12.26,3.424,1/2⟩
theorem ordinary_checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=sheet) false taxQ 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

def params : Fin 2→ℚ×ℚ:=![(1.4,3.2175),(1.8,3.6123)]
def cutTariff : B18.K9.Path.NinePath.OneEndpoint.Tariff 2:=⟨12.26,4.849,0.192,3.9,params⟩
abbrev line:=B18.K9.Path.NinePath.OneEndpoint.line cutTariff
theorem lines_checked : ∀i,0≤(line i).quad ∧ cutTree (line i) 15 0 32768=true:=by native_decide
theorem cut_checked : B18.K9.Path.NinePath.OneEndpoint.tree cutTariff 18 0 0.5654=true:=by native_decide

theorem cut {a b : Point} {t d u : ℝ} (G : EarGeometry a b t d) (low : (q:ℝ)-1≤u)
    (other : ((q:ℝ)-1)*u≤((q:ℝ)*length a)*((q:ℝ)*length b)) :
    12.26*t-4.849-tax (u^2)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
  simpa only [cutTariff,B18.K9.Path.NinePath.OneEndpoint.tax,tax,Rat.cast_ofScientific] using
    B18.K9.Path.NinePath.OneEndpoint.cut cutTariff (by norm_num [cutTariff]) (by norm_num [cutTariff]) (by norm_num [cutTariff,q,upperRadiusQ]) lines_checked cut_checked G low other

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def radius (i : Fin D.B):=(q:ℝ)*length (D.center (O D i))

theorem ordinary (hU : D.rho<upperRadius) (i j : Fin D.B) (side : j=i ∨ j=N D i) :
    12.26*Classification.ShortCaps.edgeTurn D i-3.424+tax ((radius D j)^2)≤Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,A,B,_⟩:=located_pair D i hU
  have anti : Antitone tax:=fun _ _ h=>max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num))
  have emb (x : ℚ) : tax (x:ℝ)=(taxQ x:ℝ):=by norm_num [tax,taxQ]
  have h:=B18.TwoEars.Endpoints.RadiusCredit.certificate false taxQ tax anti emb (t:=sheet) (by norm_num [sheet]) (by norm_num [sheet]) ordinary_checked S
  norm_num only [sheet,Bool.false_eq_true,ite_false,add_zero,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at h
  have low : S.floorRadius≤(radius D j)^2:=by rw [radius,mul_pow,length_sq];rcases side with rfl|rfl;exact A;exact B
  dsimp only [Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N]
  linarith only [h,anti low]

theorem boundary (hU : D.rho<upperRadius) (root : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center) (hb : D.B=17) (two : ears D=2)
    (span : Classification.ShortCaps.MixedSpan D) :
    22.821+(∑f∈layer D (Q D) 1,H D f)+(∑f∈layer D (Q D) 0,B16.StarFaceGeometry.area f upperRadius)≤
      ∑ f : D.Face,B16.StarFaceGeometry.area f upperRadius:=by
  have floor (i : Fin D.B) : (q:ℝ)-1≤radius D i:=by
    have far:=(sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary i))
    have h:=mul_le_mul_of_nonneg_left far (by norm_num [q,upperRadiusQ] : 0≤(q:ℝ))
    have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
    dsimp only [radius];linarith only [h,qi]
  have pos (j : Fin D.B) : 0≤radius D j:=(by norm_num [q,upperRadiusQ] : 0≤(q:ℝ)-1).trans (floor j)
  have total:=component_count D root 11 (by omega) (Or.inl hb) two span 12.26 3.424 (3.424+4.849)
    (fun j=>by
      have ord:=ordinary D hU j j (Or.inl rfl)
      dsimp only [tax] at ord
      linarith only [ord,le_max_left (0:ℝ) (0.192*(3.9^2-(radius D j)^2))])
    (fun f j v link side=>by
      have G:=ear_geometry D hU f.property link
      rcases side with side|side
      · have geo:=cut G (floor v) (by dsimp only [radius];rw [side];exact mul_le_mul_of_nonneg_right (floor j) (pos _))
        have ord:=ordinary D hU v v (Or.inl rfl)
        dsimp only [Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] at geo
        dsimp only [Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,H] at geo ord ⊢
        linarith only [geo,ord]
      · have geo:=cut G (floor j) (by have h:=mul_le_mul_of_nonneg_right (floor (N D (N D j))) (pos j);dsimp only [radius] at h ⊢;linarith only [h])
        have ord:=ordinary D hU v j (Or.inr side.symm)
        dsimp only [Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] at geo
        dsimp only [Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,H] at geo ord ⊢
        linarith only [geo,ord])
  linarith only [total,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice
