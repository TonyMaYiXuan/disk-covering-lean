module

public import DiskCovering.N29.Lower.B17.Fan.OwnerCorners
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
open Geometry.Basic (cross length vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
open Geometry.Wheel.WheelTriangleGeometry

noncomputable section
def skew (a b : ℝ) := (a-b)/2
def effective (l t : ℝ) := (eta:ℝ)-(l+t)/10
def entry (w : List Int) (p : Nat→Point) (j : Nat) (l t : ℝ) :=
  let s := (fs w j).getD 0 0
  net w p j-(l*leftCorner p s j+t*rightCorner p s j)/5

/-- The original source uses 0.45, 0.35 or 0.25, according as zero,
one or both bottom corners of this actual edge are internal to the fan. -/
theorem price_identity {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (outer : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) {j : Nat} (jm : j∈1::ordinary) (l f : ℝ) :
    let p := scaled d label
    let S := p ((fs w j).getD 0 0)
    let U := p (chord j).1
    let V := p (chord j).2
    let Ω := corner S U V
    let δ := DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle p j
    let σ := skew (corner U V S) (corner V S U)
    let τ := skew (corner U V (0,0)) (corner V (0,0) U)
    entry w p j l f=length U*length V*Real.sin δ/2-((price:ℝ)-effective l f)*δ-
      (face w p j+effective l f*Ω+(l-f)*σ/5)+(l-f)*τ/5 := by
  let p := scaled d label
  let S := p ((fs w j).getD 0 0)
  let U := p (chord j).1
  let V := p (chord j).2
  obtain ⟨valid,_⟩ := read_row outer jm
  have T := (rowFor w j).actual_chart L freq cap real valid
  have sum : corner S U V+corner U V S+corner V S U=Real.pi := T.1
  have ring := from_original w freq L.covering cap H (Bool.and_eq_true_iff.mp outer).1 real
  have pos : 0<cross U V := consecutive_cross ring L order H jm
  have orig : cross (vsub U (0,0)) (vsub V (0,0))≠0 := by simpa [vsub] using pos.ne'
  have radial : corner (0,0) U V+corner U V (0,0)+corner V (0,0) U=Real.pi :=
    Geometry.Basic.TriangleChordAngles.triangle_angle_sum orig
  have zeroCorner : corner (0,0) U V=DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle p j := by
    simp only [corner,vsub,sub_zero,Prod.mk.eta,DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle,Geometry.Basic.SignedAngle.value,pos.le,ite_true,U,V]
  rw [zeroCorner] at radial
  have area : sector p j=length U*length V*Real.sin (DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle p j)/2 :=
    congrArg (fun y : ℝ => y/2) (Geometry.Basic.SignedAngle.cross_value U V)
  change entry w p j l f=_
  unfold entry net leftCorner rightCorner effective skew
  have sh : shellAngle w p j=corner S U V := rfl
  rw [area,sh]
  change _-_-_-_- (l*(corner U V S-corner U V (0,0))+f*(corner V S U-corner V (0,0) U))/5=_
  have sl := congrArg (fun x : ℝ => l*x) sum
  have sf := congrArg (fun x : ℝ => f*x) sum
  have rl := congrArg (fun x : ℝ => l*x) radial
  have rf := congrArg (fun x : ℝ => f*x) radial
  dsimp only [S,U,V,p] at sl sf rl rf ⊢
  nlinarith only [sl,sf,rl,rf]

theorem area_with_skew {a b c : Point} (chart : Classification.B17Unit22.FanTriangle.Chart a b c) :
    let A := corner a b c
    let σ := skew (corner b c a) (corner c a b)
    ∃ R : ℝ,0≤R ∧ R≤1 ∧ sqDist b c=4*R^2*(Real.sin A)^2 ∧
      triangleArea a b c=R^2*(Real.sin (2*A)/2+Real.sin A)-2*R^2*Real.sin A*(Real.sin σ)^2 := by
  obtain ⟨ss,R,lo,hi,side,_,_,area⟩ := chart
  let A := corner a b c
  let B := corner b c a
  let C := corner c a b
  have pair : Real.sin (2*B)+Real.sin (2*C)=2*Real.sin A*Real.cos (B-C) := by
    have eq : B+C=Real.pi-A := by dsimp [A,B,C];linarith only [ss]
    rw [show 2*B=(B+C)+(B-C) by ring,show 2*C=(B+C)-(B-C) by ring,
      Real.sin_add (B+C) (B-C),Real.sin_sub (B+C) (B-C),eq,Real.sin_pi_sub]
    ring
  let σ := skew B C
  have cos : Real.cos (B-C)=1-2*(Real.sin σ)^2 := by
    rw [show B-C=2*σ by dsimp [σ,skew];ring,Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq σ]
  rw [cos] at pair
  refine ⟨R,lo,hi,side,?_⟩
  change triangleArea a b c=R^2*(Real.sin (2*A)/2+Real.sin A)-2*R^2*Real.sin A*(Real.sin σ)^2
  change triangleArea a b c=R^2*(Real.sin (2*A)+Real.sin (2*B)+Real.sin (2*C))/2 at area
  rw [area,add_assoc,pair]
  ring

private theorem chord_sine {x : ℝ} (hx : x∈Set.Icc (0:ℝ) (Real.pi/2)) : 2*x≤Real.pi*Real.sin x := by
  let t := 2*x/Real.pi
  have pi := Real.pi_pos
  have ht : 0≤t := div_nonneg (mul_nonneg (by norm_num) hx.1) pi.le
  have ht' : t≤1 := (div_le_iff₀ pi).mpr (by linarith only [hx.2])
  have line := Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2 (show (0:ℝ)∈Set.Icc (0:ℝ) Real.pi from ⟨le_rfl,pi.le⟩)
    (show Real.pi/2∈Set.Icc (0:ℝ) Real.pi by constructor <;> linarith)
    (sub_nonneg.mpr ht') ht (show (1-t)+t=1 by ring)
  have eq : t*(Real.pi/2)=x := by dsimp [t];field_simp
  simp only [smul_eq_mul,Real.sin_zero,Real.sin_pi_div_two,mul_zero,mul_one,zero_add,eq] at line
  have ll := (div_le_iff₀ pi).mp (show 2*x/Real.pi≤Real.sin x from line)
  simpa only [mul_comm Real.pi (Real.sin x)] using ll

/-- The mixed-role correction in the original source's short-chord branch:
the same SOO bottom-angle skew controls both the linear price and area loss. -/
theorem mixed_loss {a b c : Point} (chart : Classification.B17Unit22.FanTriangle.Chart a b c) (positive : 0<sqDist b c)
    {u : ℝ} (rate : |u|≤1/5) :
    let A := corner a b c
    let σ := skew (corner b c a) (corner c a b)
    ∃ R : ℝ,0≤R ∧ R≤1 ∧ sqDist b c=4*R^2*(Real.sin A)^2 ∧
     triangleArea a b c+u*σ≤R^2*(Real.sin (2*A)/2+Real.sin A)+
       min (Real.pi/10) (12338/(10000*25*sqDist b c)) := by
  let A := corner a b c
  let σ := skew (corner b c a) (corner c a b)
  obtain ⟨R,r0,r1,sq,area⟩ := area_with_skew chart
  refine ⟨R,r0,r1,sq,?_⟩
  have ax := Geometry.Basic.VectorAngle.angle_mem_Icc (vsub b a) (vsub c a)
  have ar : Real.sin A∈Set.Icc (0:ℝ) 1 := ⟨Real.sin_nonneg_of_nonneg_of_le_pi ax.1 ax.2,Real.sin_le_one _⟩
  have bx := Geometry.Basic.VectorAngle.angle_mem_Icc (vsub c b) (vsub a b)
  have cx := Geometry.Basic.VectorAngle.angle_mem_Icc (vsub a c) (vsub b c)
  have small : |σ|≤Real.pi/2 := by
    apply abs_le.mpr;dsimp [σ,skew,corner];constructor <;> linarith only [bx.1,bx.2,cx.1,cx.2]
  have price : u*σ≤|σ|/5 :=
    (le_abs_self _).trans (by rw [abs_mul];nlinarith only [mul_le_mul_of_nonneg_right rate (abs_nonneg σ)])
  have sinAbs : (Real.sin |σ|)^2=(Real.sin σ)^2 := by
    by_cases pos : 0≤σ
    · rw [abs_of_nonneg pos]
    · rw [abs_of_nonpos (le_of_not_ge pos),Real.sin_neg,neg_sq]
  have h := chord_sine ⟨abs_nonneg σ,small⟩
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg σ) (by linarith only [small,Real.pi_pos] : |σ|≤Real.pi)
  have s2 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg σ)) h 2
  simp only [mul_pow,sinAbs] at s2
  have sl : 0≤Real.sin A-(Real.sin A)^2 := mul_nonneg ar.1 (sub_nonneg.mpr ar.2) |> fun v => by nlinarith only [v]
  have mult : sqDist b c≤4*R^2*Real.sin A := by rw [sq];nlinarith only [mul_nonneg (sq_nonneg R) sl]
  have loss : 4*sqDist b c*|σ|^2≤(Real.pi^2)*(4*R^2*Real.sin A)*(Real.sin σ)^2 := by
    have m := mul_le_mul_of_nonneg_left s2 positive.le
    have rev := mul_le_mul_of_nonneg_right mult (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (Real.sin σ)))
    nlinarith only [m,rev]
  have π : Real.pi^2≤(12338/10000:ℝ)*8 := by
    have D := Real.pi_lt_d6
    nlinarith only [mul_self_le_mul_self Real.pi_pos.le D.le]
  change triangleArea a b c+u*σ≤R^2*(Real.sin (2*A)/2+Real.sin A)+_ at ⊢
  rw [area]
  suffices K : u*σ-2*R^2*Real.sin A*(Real.sin σ)^2 ≤ min (Real.pi/10) (12338/(10000*25*sqDist b c)) by
    linarith only [K]
  apply le_min
  · nlinarith only [price,small,mul_nonneg (mul_nonneg (sq_nonneg R) ar.1) (sq_nonneg (Real.sin σ))]
  · apply (le_div_iff₀ (by positivity : 0<10000*25*sqDist b c)).mpr
    have completed := sq_nonneg (20*sqDist b c*|σ| - Real.pi^2)
    have sc := mul_le_mul_of_nonneg_left loss (show 0≤sqDist b c by positivity)
    have z := Real.pi_pos
    have πfact : Real.pi^2>0 := sq_pos_of_pos z
    have alt : (|σ|/5-2*R^2*Real.sin A*(Real.sin σ)^2)*(sqDist b c)≤Real.pi^2/200 := by
      apply (mul_le_mul_iff_of_pos_right πfact).mp
      nlinarith only [completed,sc]
    nlinarith only [alt,π,mul_le_mul_of_nonneg_right price positive.le]

end
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCorners
