module

public import DiskCovering.N26.Lower.Minimality.AnnulusFloor
meta import DiskCovering.N26.Lower.Minimality.AnnulusFloor

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.AnnulusTwelve
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows DiskCovering.N26.Lower.Minimality.AnnulusFaces
open scoped Classical BigOperators
noncomputable section

abbrev slope : ℚ := 72/1000
abbrev offset : ℚ := 10962/10000
abbrev intercept : ℚ := -3517/1000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checks :
    tree (phiCell 12 0 (202/10000) (-8592/10000)) 17 0 (3/2)=true ∧
    tree (sumCell 0 (202/10000) (2*slope) (7023/10000)) 17 0 3=true ∧
    tree (DiskCovering.N26.Lower.Minimality.AnnulusPrice.slopeCell slope offset) 17 0 (22/7)=true := by native_decide

theorem price_row {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper) (i : Fin D.B) :
    (intercept:ℝ)+12*θ D.boundary i≤W D.boundary i-scale D (row D i) := by
  have rho := (D.rho_lt.trans_le hR).le
  have cost := DiskCovering.N26.Lower.Minimality.RawRows.edge_price D.boundary D.normalizedCover rho i
    (price:=12) (L:=intercept+offset) (b:=(slope:ℝ))
    (by norm_num [slope]) (by norm_num [intercept,offset,slope]) (by
      intro y z hy hz
      have cast (x : ℝ) (hx : x∈Set.Icc (0:ℝ) (3/2)) :
          x∈Set.Icc (0:ℝ) (((3/2:ℚ)):ℝ) := by
        push_cast
        exact hx
      have geom := combined_on_domain (by norm_num : 2*(3/2:ℚ)≤3) checks.1 checks.2.1
        (cast y hy) (cast z hz)
      norm_num [slope,offset,intercept] at geom ⊢
      linarith)
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover (row D i)
    (edge_in_outerFace D.boundary D.normalizedCover D.rho_half i)
  let inc : IncidentFace D.center z := ⟨row D i,zf⟩
  have areaB := DiskCovering.N26.Lower.Minimality.AnnulusPrice.slope_apex (by norm_num [slope]) (by norm_num [offset]) checks.2.2 D.normalizedCover rho inc
  rw [opposite_sq_of_labels inc az bz ab (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover _ az.symm bz.symm ab zf af bf)] at areaB
  change scale D (row D i)≤_ at areaB
  norm_num [intercept,offset,slope] at cost areaB ⊢
  linarith only [cost,areaB]

/-- An exact one-dimensional test. For long cap chords, the opposite
angle in its distinct back face must be close to a right angle. -/
def backCell (l h : ℚ) : Bool :=
  let t := 453/100-(705/100)*h
  decide (|mid l h|≤7 ∧ ((705/100)*h+129904/100000≤553/100 ∨
    (0≤t ∧ 1≤(q-1)^2*(1-cosHi l h)/2+t^2)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem backCheck : tree backCell 17 0 (624/1000)=true := by native_decide

theorem back {δ φ amt : ℝ} (dom : δ∈Set.Icc (0:ℝ) (624/1000))
    (equilateral : amt≤129904/100000) (bounded : amt≤1+Real.cos φ)
    (chord : ((q:ℝ)-1)^2*(1-Real.cos δ)/2≤(Real.sin φ)^2) :
    (705/100)*δ+amt≤553/100 := by
  apply tree_sound (P:=fun x => ((q:ℝ)-1)^2*(1-Real.cos x)/2≤(Real.sin φ)^2 →
    (705/100)*x+amt≤553/100) _ backCheck (by simpa using dom) chord
  intro l h checked x ⟨low,high⟩ hch
  obtain ⟨midBound,safe⟩ := of_decide_eq_true checked
  rcases safe with easy|⟨pos,near⟩
  · have bound : (705/100)*(h:ℝ)+129904/100000≤553/100 := by
      have c := (Rat.cast_le (K:=ℝ)).mpr easy
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_one,Rat.cast_ofNat] using c
    linarith only [equilateral,high,bound]
  · have cs := (cell_contains midBound ⟨low,high⟩).2.2
    have T : 0≤(453/100:ℝ)-(705/100)*(h:ℝ) := by
      have c := (Rat.cast_nonneg (K:=ℝ)).mpr pos
      simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using c
    have l₁ : (1:ℝ)≤((q:ℝ)-1)^2*(1-(cosHi l h:ℝ))/2+(453/100-(705/100)*(h:ℝ))^2 := by
      have c := (Rat.cast_le (K:=ℝ)).mpr near
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_one,Rat.cast_ofNat] using c
    have lower : ((q:ℝ)-1)^2*(1-(cosHi l h:ℝ))/2≤(Real.sin φ)^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left cs 1)
        (sq_nonneg ((q:ℝ)-1))) (by norm_num)).trans hch
    have co : Real.cos φ≤453/100-(705/100)*(h:ℝ) := by
      by_contra! hn
      have sq := mul_self_lt_mul_self T hn
      nlinarith only [sq,l₁,lower,Real.sin_sq_add_cos_sq φ]
    linarith only [co,bounded,high]

/-- Directly pair the outer ear wedge with the true back triangle. The
    interval price retains the physical sine of the full two-step span. -/
def earThreshold (l h : ℚ) : ℚ :=
  548/100+(q-1)^2*sinLo l h/2-12*h

def earCell (l h : ℚ) : Bool :=
  let t := earThreshold l h
  decide (|mid l h|≤7 ∧ (129904/100000≤t ∨
    (1≤t ∧ 1≤(q-1)^2*(1-cosHi l h)/2+(t-1)^2)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem earCheck : tree earCell 17 0 (624/1000)=true := by native_decide

theorem ear_back {δ φ amt : ℝ} (dom : δ∈Set.Icc (0:ℝ) (624/1000))
    (equilateral : amt≤129904/100000) (bounded : amt≤1+Real.cos φ)
    (chord : ((q:ℝ)-1)^2*(1-Real.cos δ)/2≤(Real.sin φ)^2) :
    12*δ+amt≤548/100+((q:ℝ)-1)^2*Real.sin δ/2 := by
  apply tree_sound (P:=fun x => ((q:ℝ)-1)^2*(1-Real.cos x)/2≤(Real.sin φ)^2 →
    12*x+amt≤548/100+((q:ℝ)-1)^2*Real.sin x/2) _ earCheck (by simpa using dom) chord
  intro l h checked x ⟨low,high⟩ hch
  obtain ⟨midBound,safe⟩ := of_decide_eq_true checked
  have tr := cell_contains midBound ⟨low,high⟩
  have ss := mul_le_mul_of_nonneg_left tr.1.1 (sq_nonneg ((q:ℝ)-1))
  have upper : (earThreshold l h:ℝ)≤548/100+((q:ℝ)-1)^2*Real.sin x/2-12*x := by
    simp only [earThreshold,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
      Rat.cast_one,Rat.cast_ofNat]
    have qcast : (q:ℝ)=(1000000000:ℝ)/234700091 := by norm_num [q]
    rw [qcast] at ss
    linarith only [ss,high]
  rcases safe with easy|⟨pos,near⟩
  · have hh : (129904:ℝ)/100000≤earThreshold l h := by
      have c := (Rat.cast_le (K:=ℝ)).mpr easy
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_one,Rat.cast_ofNat] using c
    linarith only [equilateral,hh,upper]
  · have nonneg : 0≤(earThreshold l h:ℝ)-1 := by
      have r : (1:ℝ)≤earThreshold l h := by exact_mod_cast pos
      linarith
    have test : (1:ℝ)≤((q:ℝ)-1)^2*(1-(cosHi l h:ℝ))/2+((earThreshold l h:ℝ)-1)^2 := by
      have c := (Rat.cast_le (K:=ℝ)).mpr near
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
        Rat.cast_one,Rat.cast_ofNat] using c
    have lower : ((q:ℝ)-1)^2*(1-(cosHi l h:ℝ))/2≤(Real.sin φ)^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left tr.2.2 1)
        (sq_nonneg ((q:ℝ)-1))) (by norm_num)).trans hch
    have cc : Real.cos φ≤(earThreshold l h:ℝ)-1 := by
      by_contra! larger
      nlinarith only [mul_self_lt_mul_self nonneg larger,test,lower,Real.sin_sq_add_cos_sq φ]
    linarith only [upper,cc,bounded]

end
end DiskCovering.N26.Lower.Minimality.AnnulusTwelve
