module

public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
public import DiskCovering.N29.Lower.B15.Four.AnglePhysical
public import DiskCovering.N29.Lower.B17.Valence.Nodes
meta import DiskCovering.N29.Lower.B16.Sole.RimMeasure
meta import DiskCovering.N29.Lower.B15.Four.AnglePhysical
meta import DiskCovering.N29.Lower.B17.Valence.Nodes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open B17.B17Unit22 B17.Fan.B17Unit22.FanScalar B17.Valence.B17Unit22.ValenceBudget.Grid Exact.Interval.ScalarTrigInterval
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Wheel.WheelTriangleGeometry
open scoped Classical BigOperators
def fee (j : Fin 4) (i : Fin 8) := (fees.get j).get i
def money (a : ℤ) : ℚ := a/100000
def coeff (w d : ℤ) : Coeff := ⟨money w,money d,0⟩
def zeroTop (w : Fee) : ℚ := max 0 (-money w.angle*piBounds.hi)
def ceiling (w : Fee) := money w.roof

def checked (w : Fee) : Bool :=
  let a:=coeff w.w1 w.angle
  let b:=coeff w.w2 0
  let c:=coeff w.w3 0
  accepted a b c w.node && decide (limitValue a b c w.node≤ceiling w ∧ zeroTop w≤ceiling w)
set_option maxRecDepth 12000 in
theorem row_checked : ∀ j : Fin 4,∀ i : Fin 8,checked (fee j i)=true := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem triangle (j : Fin 4) (i : Fin 8) {s : ℝ} (sp : 0<s) (unit : s*r≤1)
    (M : CappedMinimum 29 n r d) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {g : Finset (Fin n)} (gm : g∈D.labels.1) {a b c : Fin n} (am : a∈g) (bm : b∈g) (cm : c∈g)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    let w:=fee j i;let y:=DiskCovering.N29.Lower.Classification.OriginalScaled.site s d
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+(money w.w1:ℝ)*sqDist (y b) (y c)+
      (money w.w2:ℝ)*sqDist (y c) (y a)+(money w.w3:ℝ)*sqDist (y a) (y b)-
      (money w.angle:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g a≤(ceiling w:ℝ) := by
  let w:=fee j i
  let y:=DiskCovering.N29.Lower.Classification.OriginalScaled.site s d
  let A:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g a
  let B:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g b
  let C:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g c
  have ea:=scaled_corner sp M gm am bm cm ab ac bc
  have eb:=scaled_corner sp M gm bm cm am bc ab.symm ac.symm
  have ec:=scaled_corner sp M gm cm am bm ac.symm bc.symm ab
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y a) (y b) (y c)=A at ea
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y b) (y c) (y a)=B at eb
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y c) (y a) (y b)=C at ec
  obtain ⟨sum,R,r0,r1,la,lb,lc,area⟩:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual_scaled M D.incidences.recurs sp unit gm am bm cm ab ac bc
  dsimp only [y,DiskCovering.N29.Lower.Classification.OriginalScaled.site] at ea eb ec
  have area_eq := scaled_area (s:=s) T pos gm am bm cm ab ac bc
  unfold DiskCovering.N29.Lower.Classification.OriginalScaled.site at area_eq
  rw [←area_eq,ea,eb,ec] at area
  rw [ea,eb,ec] at sum
  rw [ea] at la
  rw [eb] at lb
  rw [ec] at lc
  change sqDist (y b) (y c)=_ at la
  change sqDist (y c) (y a)=_ at lb
  change sqDist (y a) (y b)=_ at lc
  have a0 : A∈Set.Icc 0 Real.pi:=ea ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have b0 : B∈Set.Icc 0 Real.pi:=eb ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have c0 : C∈Set.Icc 0 Real.pi:=ec ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  obtain ⟨mesh,bounds⟩:=Bool.and_eq_true_iff.mp (row_checked j i)
  obtain ⟨gridCap,endCap⟩:=of_decide_eq_true bounds
  let bot:= -(money w.angle:ℝ)*A
  let top:=val (coeff w.w1 w.angle) A+val (coeff w.w2 0) B+val (coeff w.w3 0) C
  have u : top≤(ceiling w:ℝ):=(continuous mesh a0.1 b0.1 c0.1 sum).trans (by exact_mod_cast gridCap)
  have v : bot≤(ceiling w:ℝ):=by
    have zero : (0:ℝ)≤ceiling w:=by exact_mod_cast (le_max_left _ _).trans endCap
    by_cases h : 0≤(money w.angle:ℝ)
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) a0.1).trans zero
    · have lim : -(money w.angle:ℝ)*(piBounds.hi:ℝ)≤(ceiling w:ℝ):=by exact_mod_cast (le_max_right _ _).trans endCap
      exact (mul_le_mul_of_nonneg_left (a0.2.trans pi_contains.2) (neg_nonneg.mpr (le_of_not_ge h))).trans lim
  have trig (x : ℝ) : 2*(1-Real.cos (2*x))=4*(Real.sin x)^2:=by
    rw [Real.cos_two_mul];linarith only [Real.sin_sq_add_cos_sq x]
  have eq : DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+(money w.w1:ℝ)*sqDist (y b) (y c)+
      (money w.w2:ℝ)*sqDist (y c) (y a)+(money w.w3:ℝ)*sqDist (y a) (y b)-
      (money w.angle:ℝ)*A=R^2*top+(1-R^2)*bot:=by
    rw [area,la,lb,lc]
    dsimp only [top,bot,val,coeff]
    norm_num [money]
    linear_combination -R^2*((w.w1:ℝ)/100000)*(trig A) -R^2*((w.w2:ℝ)/100000)*(trig B) -R^2*((w.w3:ℝ)/100000)*(trig C)
  change _≤(ceiling w:ℝ)
  rw [eq]
  have rem : 0≤1-R^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr r1) (show 0≤1+R by linarith)]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg R),mul_le_mul_of_nonneg_left v rem]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
