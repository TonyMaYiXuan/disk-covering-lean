module

public import DiskCovering.N29.Lower.B16.Ear.TenPathExit
public import DiskCovering.N29.Lower.B15.Four.AnglePhysical
public import DiskCovering.N29.Lower.B17.Valence.Nodes
meta import DiskCovering.N29.Lower.B16.Ear.TenPathExit
meta import DiskCovering.N29.Lower.B15.Four.AnglePhysical
meta import DiskCovering.N29.Lower.B17.Valence.Nodes

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (side)
open Geometry.Rod (orient)
open Geometry.Basic (vsmul)
open B17.B17Unit22 B17.Fan.B17Unit22.FanScalar B17.Valence.B17Unit22.ValenceBudget.Grid Exact.Interval.ScalarTrigInterval
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Wheel.WheelTriangleGeometry DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators

structure CornerFee where
  side : ℚ
  angle : ℚ
  deriving DecidableEq, Inhabited

def basis (u : CornerFee) : Coeff := ⟨u.side,-u.angle,0⟩

structure FaceFee where
  a : CornerFee
  b : CornerFee
  c : CornerFee
  node : ℤ
  roof : ℚ
  deriving DecidableEq, Inhabited

def maximumAngle (F : FaceFee) := max 0 (max F.a.angle (max F.b.angle F.c.angle))
def checks (F : FaceFee) := accepted (basis F.a) (basis F.b) (basis F.c) F.node &&
  decide (limitValue (basis F.a) (basis F.b) (basis F.c) F.node≤F.roof ∧ maximumAngle F*piBounds.hi≤F.roof)

def dds : FaceFee:=⟨⟨0,9/25⟩,⟨0,9/25⟩,⟨1/8,0⟩,24291000,243/100⟩
def ddd : FaceFee:=⟨⟨-1/8,0⟩,⟨-1/8,0⟩,⟨-1/8,0⟩,1741000,18/100⟩

set_option maxRecDepth 12000 in
theorem dds_checked : checks dds=true:=by native_decide
set_option maxRecDepth 12000 in
theorem ddd_checked : checks ddd=true:=by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem charge {F : FaceFee} (ok : checks F=true) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {g : Finset (Fin n)} (gm : g∈D.labels.1) {a b c : Fin n} (am : a∈g) (bm : b∈g) (cm : c∈g)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    area T d g+(F.a.side:ℝ)*sqDist (p d b) (p d c)+(F.b.side:ℝ)*sqDist (p d c) (p d a)+
      (F.c.side:ℝ)*sqDist (p d a) (p d b)+(F.a.angle:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g a+
      (F.b.angle:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g b+(F.c.angle:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g c≤F.roof := by
  let s:ℝ:=DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q
  let y:=DiskCovering.N29.Lower.Classification.OriginalScaled.site s d
  have sp : 0<s:=by norm_num [s,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have unit : s*r≤1:=by norm_num [Root.cap] at cap;norm_num [s,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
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
  have sourceArea := scaled_area (s:=s) T pos gm am bm cm ab ac bc
  dsimp only [y,DiskCovering.N29.Lower.Classification.OriginalScaled.site] at ea eb ec
  dsimp only [DiskCovering.N29.Lower.Classification.OriginalScaled.site] at sourceArea
  rw [←sourceArea,ea,eb,ec] at area
  rw [ea,eb,ec] at sum
  rw [ea] at la
  rw [eb] at lb
  rw [ec] at lc
  have a0 : A∈Set.Icc 0 Real.pi:=ea ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have b0 : B∈Set.Icc 0 Real.pi:=eb ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have c0 : C∈Set.Icc 0 Real.pi:=ec ▸ Geometry.Basic.VectorAngle.angle_mem_Icc _ _

  obtain ⟨mesh,other⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨nodes,zero⟩:=of_decide_eq_true other
  let top:=val (basis F.a) A+val (basis F.b) B+val (basis F.c) C
  let bot:=(F.a.angle:ℝ)*A+(F.b.angle:ℝ)*B+(F.c.angle:ℝ)*C
  have paid : top≤(F.roof:ℝ):=(continuous mesh a0.1 b0.1 c0.1 sum).trans (by exact_mod_cast nodes)
  have worst (z : ℚ) (h : z≤maximumAngle F) (t : ℝ) (p0 : 0≤t) : (z:ℝ)*t≤(maximumAngle F:ℝ)*t:=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) p0
  have pu : bot≤(F.roof:ℝ):=by
    have za:=worst _ ((le_max_left _ _).trans (le_max_right _ _)) _ a0.1
    have zb:=worst _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _ b0.1
    have zc:=worst _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) _ c0.1
    have hi : (maximumAngle F:ℝ)*(piBounds.hi:ℝ)≤(F.roof:ℝ):=by exact_mod_cast zero
    have piFee:=mul_le_mul_of_nonneg_left pi_contains.2 (show (0:ℝ)≤maximumAngle F by exact_mod_cast le_max_left 0 _)
    have eq:=congrArg (fun x : ℝ=>(maximumAngle F:ℝ)*x) sum
    dsimp only [bot];linarith only [za,zb,zc,eq,hi,piFee]
  have trig (x : ℝ) : 2*(1-Real.cos (2*x))=4*(Real.sin x)^2:=by
    rw [Real.cos_two_mul];linarith only [Real.sin_sq_add_cos_sq x]
  have realFace : DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g=DiskCovering.N29.Lower.Classification.OriginalArea.area T d g:=by
    rw [DiskCovering.N29.Lower.Classification.OriginalScaled.value,DiskCovering.N29.Lower.Classification.OriginalArea.raw,DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left gm,dite_eq_left gm]
    let t:=T.val ⟨g,gm⟩
    change s^2*(orient (d t.1) (d t.2.1) (d t.2.2)/2)=orient _ _ _/2
    change (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*(orient (d t.1) (d t.2.1) (d t.2.2)/2)=
      orient (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) (d t.1))
        (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) (d t.2.1)) (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) (d t.2.2))/2
    rw [scaled_orient];ring
  rw [realFace] at area
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d g+_*sqDist (y b) (y c)+_*sqDist (y c) (y a)+_*sqDist (y a) (y b)+_*A+_*B+_*C≤_
  dsimp only [y,DiskCovering.N29.Lower.Classification.OriginalScaled.site]
  rw [area,la,lb,lc]
  have res : 0≤1-R^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr r1) (show 0≤1+R by linarith)]
  have total:=add_le_add (mul_le_mul_of_nonneg_left paid (sq_nonneg R)) (mul_le_mul_of_nonneg_left pu res)
  dsimp only [top,bot,val,basis] at total
  push_cast at total
  nlinarith only [total,show R^2*(F.a.side:ℝ)*(2*(1-Real.cos (2*A)))=R^2*(F.a.side:ℝ)*(4*(Real.sin A)^2) by rw [trig],
    show R^2*(F.b.side:ℝ)*(2*(1-Real.cos (2*B)))=R^2*(F.b.side:ℝ)*(4*(Real.sin B)^2) by rw [trig],
    show R^2*(F.c.side:ℝ)*(2*(1-Real.cos (2*C)))=R^2*(F.c.side:ℝ)*(4*(Real.sin C)^2) by rw [trig]]
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond
