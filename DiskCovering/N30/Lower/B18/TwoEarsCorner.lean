module

public import DiskCovering.N30.Lower.B18.TwoEarsCut
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.TwoEarsCut
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

def fees : Fin 9→SplitFee := ![
  ⟨3.64,3.65,0.830,2.6597,3.0704,1.7756⟩,
  ⟨3.65,3.66,0.824,2.6539,3.0588,1.7872⟩,
  ⟨3.66,3.67,0.817,2.6471,3.0473,1.7987⟩,
  ⟨3.67,3.68,0.811,2.6413,3.0357,1.8103⟩,
  ⟨3.68,3.69,0.805,2.6354,3.0242,1.8218⟩,
  ⟨3.69,3.70,0.798,2.6286,3.0127,1.8333⟩,
  ⟨3.70,3.72,0.792,2.6228,3.0013,1.8447⟩,
  ⟨3.72,3.75,0.779,2.6102,2.9786,1.8674⟩,
  ⟨3.75,5,0.761,2.5928,2.9447,1.9013⟩]

private theorem passes (i : Fin 9) : (fees i).Pass:=by
  have all : ∀ j : Fin 9,
      let f := fees j
      0 ≤ f.low ∧ 0 ≤ f.high ∧ 0 ≤ f.square ∧ f.ordinary + f.cut ≤ 4.846 ∧
        clipped f.high 30 true (⟨0, 32768, 0, 32768⟩ : Strip f.tariff true) = true ∧
        cutTree f.line 15 0 32768 = true ∧ f.tree 18 0 0.5654 = true := by
    native_decide
  obtain ⟨lo, hi, sq, total, upper, chord, lower⟩ := all i
  exact ⟨lo, hi, sq, total, upper, chord, lower⟩

private theorem band {r : ℝ} (lo : 3.64≤r) (hi : r≤5) :
    ∃ i : Fin 9,((fees i).low:ℝ)≤r ∧ r≤((fees i).high:ℝ) :=by
  by_cases h0 : r≤3.65
  · exact ⟨0,by norm_num [fees];exact ⟨by linarith only [lo],by linarith only [h0]⟩⟩
  by_cases h1 : r≤3.66
  · exact ⟨1,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h0],by linarith only [h1]⟩⟩
  by_cases h2 : r≤3.67
  · exact ⟨2,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h1],by linarith only [h2]⟩⟩
  by_cases h3 : r≤3.68
  · exact ⟨3,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h2],by linarith only [h3]⟩⟩
  by_cases h4 : r≤3.69
  · exact ⟨4,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h3],by linarith only [h4]⟩⟩
  by_cases h5 : r≤3.70
  · exact ⟨5,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h4],by linarith only [h5]⟩⟩
  by_cases h6 : r≤3.72
  · exact ⟨6,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h5],by linarith only [h6]⟩⟩
  by_cases h7 : r≤3.75
  · exact ⟨7,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h6],by linarith only [h7]⟩⟩
  exact ⟨8,by norm_num [fees];exact ⟨by linarith only [le_of_not_ge h7],hi⟩⟩

def first : Tariff:=⟨8.4,1.7725,1/2⟩
private theorem lowest : clipped 3.64 30 true (⟨0,32768,0,32768⟩ : Strip first true)=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- An original switch edge and an ear cut are charged at their shared
actual owner, including either possible orientation of each edge. -/
theorem component (hU : D.rho<upperRadius) {f : D.Face} {i : Fin D.B}
    (hf : f∈layer D (Q D) 1) (ear : Ear D f i) (j v : Fin D.B)
    (reg : v=j ∨ v=N D j) (tip : v=i ∨ v=N D (N D i)) :
    8.4*(edgeTurn D j+edgeTurn D i+edgeTurn D (N D i))-4.846≤
      edgeCross D j/(2*upperRadius^2)+cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
        chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)-chordCapacity (1/2) (normalizedChord D upperRadius (Q D) f) :=by
  let a:=D.center (O D i)
  let b:=D.center (O D (N D (N D i)))
  let r:=(q:ℝ)*length (D.center (O D v))
  have qpos : 0<(q:ℝ):=by norm_num [q,upperRadiusQ]
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadius,upperRadiusQ]
  have r0 : 0≤r:=mul_nonneg qpos.le (length_nonneg _)
  have r5 : r≤5:=by
    have norm : length (D.center (O D v))≤1:=(sq_le_sq₀ (length_nonneg _) (by norm_num)).mp (by
      rw [length_sq];nlinarith only [D.radial_wall (O D v),sq_nonneg D.rho])
    dsimp only [r];have h:=mul_le_mul_of_nonneg_left norm qpos.le
    norm_num [q,upperRadiusQ] at h ⊢
    linarith only [h]
  obtain ⟨S,xa,xb⟩:=Classification.B17Profile.Switch.SeventeenProfile.located D j hU
  have selected : S.floorRadius≤r^2:=by
    dsimp only [r]
    rw [mul_pow,length_sq]
    rcases reg with rfl|rfl <;> assumption
  have geom:=ear_geometry D hU hf ear
  let g:=edgeTurn D i+edgeTurn D (N D i)
  let d:=normalizedChord D upperRadius (Q D) f
  let area:=cross a b/(2*upperRadius^2)
  have combine {s c : ℝ} (norm : 8.4*edgeTurn D j-s≤edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j))
      (cut : 8.4*g-c≤area-chordCapacity (1/2) d) (sub : s+c≤4.846) :
      8.4*(edgeTurn D j+edgeTurn D i+edgeTurn D (N D i))-4.846≤
        edgeCross D j/(2*upperRadius^2)+area-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)-chordCapacity (1/2) d:=by
    dsimp only [g] at cut
    linarith only [norm,cut,sub]
  by_cases tiny : r≤3.64
  · have upper : S.floorRadius≤((3.64:ℚ):ℝ)^2:=by
      have h:=selected.trans (pow_le_pow_left₀ r0 tiny 2)
      norm_num at h ⊢
      exact h
    have edge:=ordinary_at (t:=first) S upper (by norm_num [first]) (by norm_num [first]) lowest
    have cut:=ear_bill D checked hU hf ear
    apply combine (s:=1.7725) (c:=3.0735)
    · simpa [first,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using edge
    · simpa [tariff,g,d,area,a,b,edgeTurn,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] using cut
    · norm_num
  obtain ⟨k,lo,hi⟩:=band (le_of_not_ge tiny) r5
  let fee:=fees k
  have valid:=passes k
  have floor (u : Fin D.B) : 1-upperRadius≤length (D.center (O D u)):=
    (sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary u))
  have l : (fee.low:ℝ)*upperRadius≤length (D.center (O D v)):=by
    have bnd:=mul_le_mul_of_nonneg_right lo U0.le
    change (fee.low:ℝ)*upperRadius≤(q:ℝ)*length (D.center (O D v))*upperRadius at bnd
    calc
      _ ≤ (q:ℝ)*length (D.center (O D v))*upperRadius := bnd
      _ = ((q:ℝ)*upperRadius)*length (D.center (O D v)) := by ring
      _ = _ := by rw [qi,one_mul]
  have p0 : 0≤(fee.low:ℝ)*upperRadius:=mul_nonneg (Rat.cast_nonneg.mpr valid.l0) U0.le
  have floor0 : 0≤1-upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have product : (fee.low:ℝ)*upperRadius*(1-upperRadius)≤length a*length b:=by
    rcases tip with rfl|rfl
    · exact mul_le_mul l (floor _) floor0 (length_nonneg _)
    · exact (mul_le_mul l (floor i) floor0 (length_nonneg _)).trans_eq (mul_comm _ _)
  have low : (fee.low:ℝ)*((q:ℝ)-1)*upperRadius^2≤length a*length b:=by
    calc
      _ = (fee.low:ℝ)*upperRadius*((q:ℝ)*upperRadius-upperRadius) := by ring
      _ ≤ _ := by rwa [qi]
  have hAng : ∀ j : Fin 9,0≤(fees j).tariff.angle:=by
    intro j;fin_cases j <;> norm_num [fees,SplitFee.tariff]
  have hmPos : ∀ j : Fin 9,0<(fees j).tariff.m:=by
    intro j;fin_cases j <;> norm_num [fees,SplitFee.tariff]
  have edge:=ordinary_at (t:=fee.tariff) S (selected.trans (pow_le_pow_left₀ r0 hi 2)) (hAng k) (hmPos k) valid.upper
  have cut:=shared_cut valid geom low
  apply combine (s:=(fee.ordinary:ℝ)) (c:=(fee.cut:ℝ))
  · simpa [SplitFee.tariff,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using edge
  · exact cut
  · have htot : ((fees k).ordinary:ℝ)+((fees k).cut:ℝ)≤((4.846:ℚ):ℝ):=by exact_mod_cast valid.total
    dsimp only [fee];norm_num at htot ⊢;exact htot

def SharedCorner : Prop :=
  ∀ (f : D.Face) (i : Fin D.B), f∈layer D (Q D) 1 → Ear D f i →
    ∀ j v : Fin D.B,(v=j ∨ v=N D j) → (v=i ∨ v=N D (N D i)) →
    8.4*(edgeTurn D j+edgeTurn D i+edgeTurn D (N D i))-4.846≤
      edgeCross D j/(2*upperRadius^2)+cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
        chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)-chordCapacity (1/2) (normalizedChord D upperRadius (Q D) f)

theorem original_corner (hU : D.rho<upperRadius) : SharedCorner D :=
  fun _ _=>component D hU

end
end DiskCovering.N30.Lower.B18.TwoEars
