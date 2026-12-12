module

public import DiskCovering.N29.Lower.B15.TwoStepHandover
public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.N29.Lower.B15.TwoStepData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners triangle_shoelace_sharp)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open Geometry.Basic (cross length length_nonneg length_vsub_swap length_vsub_triangle vsmul vsub)
open Geometry.Radial (sqDist_vsmul)
open Geometry.Rod (orient)
open Geometry.Basic.VectorAngle Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

def fee (a b s : Point) (endpoint : Bool) :=
  cross a b/2-orient a b s/2-(77/100)*baseAngle s a b-(99/8)*angle a b+
    (7/20)*(if endpoint then correction a b s else correction b a s)

/-- An exact, chart-independent bound at either selected endpoint, valid
also when the apex angle is obtuse. The common disk supplies both area bounds. -/
theorem edge_fee {a b s w : Point} (sgn : 0<orient a b s)
    (wa : sqDist w a≤1) (wb : sqDist w b≤1) (ws : sqDist w s≤1) (ep : Bool) :
    cross a b/2-min (13/10) (length (vsub a b))-(77/100)*Real.pi-(99/8)*angle a b≤fee a b s ep := by
  let d:=length (vsub a b)
  have tri:=Geometry.Basic.TriangleChordAngles.triangle_angle_sum (a:=a) (b:=b) (c:=s) sgn.ne'
  have la:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using wa)
  have ls:=length_le_radius_of_sqDist_le (by norm_num : 0≤(1:ℝ)) (by simpa using ws)
  have path:=length_vsub_triangle s w a
  rw [length_vsub_swap s w] at path
  have leg : length (vsub s a)≤2:=by linarith only [la,ls,path]
  have cosArea:=cross_eq_of_nonneg sgn.le
  change orient a b s=length (vsub b a)*length (vsub s a)*Real.sin (baseAngle a b s) at cosArea
  rw [length_vsub_swap b a] at cosArea
  have up:=(mul_le_mul_of_nonneg_left (Real.sin_le_one (baseAngle a b s))
    (mul_nonneg (length_nonneg (vsub a b)) (length_nonneg (vsub s a))))
  have capd : orient a b s/2≤d := by
    nlinarith only [cosArea,up,mul_le_mul_of_nonneg_left leg (length_nonneg (vsub a b))]
  have cost:=triangle_shoelace_sharp (r:=1) w a b s (by simpa using wa) (by simpa using wb) (by simpa using ws)
  have flux : orient a b s=cross a b+cross b s+cross s a := by dsimp [orient,cross,vsub];ring
  have bound : orient a b s/2 ≤ min (13/10) d:=le_min (by nlinarith only [cost,flux]) capd
  have ya : 0≤baseAngle a b s:=(angle_mem_Icc _ _).1
  have yb : 0≤baseAngle b a s:=(angle_mem_Icc _ _).1
  have za : 0≤radialAngle a b:=(angle_mem_Icc _ _).1
  have zb : 0≤radialAngle b a:=(angle_mem_Icc _ _).1
  rw [angle_symm (vsub s b) (vsub a b)] at tri
  change baseAngle a b s+baseAngle b a s+baseAngle s a b=Real.pi at tri
  change cross a b/2-min (13/10) d-(77/100)*Real.pi-(99/8)*angle a b≤_
  cases ep <;> simp only [fee,correction,ite_false,ite_true,Bool.false_eq_true] <;> linarith only [bound,tri,ya,yb,za,zb]

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def LocalPrice {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (T : Frame m) : Prop :=
  ∀ (i : O) (pick : Bool),let a:=outer D hb i;let b:=outer D hb (i+1);let s:=center r d (v (T.side i))
    cross a b/2-min (13/10) (length (vsub a b))-(77/100)*Real.pi-(99/8)*angle a b≤fee a b s pick ∧
    (angle a b≤1/128 ∨ angle a b≤1/16 ∧ length (vsub a b)≤1/2 → -(3843/1000)<fee a b s pick)

theorem physical_price (M : CappedMinimum 29 n r d) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T) (apart : Disjoint Q (positiveOwners d)) :
    LocalPrice (hb:=hb) A T := by
  intro i ep
  let a:=outer D hb i;let b:=outer D hb (i+1);let s:=center r d (v (T.side i))
  obtain ⟨w,_,rods,_⟩:=R.rim i
  let w':=vsmul r⁻¹ w
  have rp:=cover_radius_pos M.covering
  have paid {j : Fin n} (h : j∈({v (T.side i),ownerAt D hb i,ownerAt D hb (i+1)}:Finset (Fin n))) :
      sqDist w' (center r d j)≤1 := by
    change sqDist (vsmul r⁻¹ w) (vsmul r⁻¹ (d j))≤1
    rw [sqDist_vsmul];exact (mul_le_mul_of_nonneg_left (rods j h) (sq_nonneg _)).trans_eq (by field_simp [rp.ne'])
  have branch:=edge_fee (a:=a) (b:=b) (s:=s) (w:=w') (soo_positive M rp R apart i)
    (paid (by simp)) (paid (by simp)) (paid (by simp)) ep
  refine ⟨branch,?_⟩
  intro branchRange
  have pos:=ray_positive (D:=D) (hb:=hb) M rp i
  change 0<cross a b at pos
  change -(3843/1000)<fee a b s ep
  rcases branchRange with h|⟨h,f⟩
  · have t : angle a b≤1/128:=h
    have cert : (13/10:ℝ)+(77/100)*(3141593/1000000)+(99/8)/128<3843/1000 := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_lt (K:=ℝ)).mpr (show (13/10:ℚ)+(77/100)*(3141593/1000000)+(99/8)/128<3843/1000 by
        have x:=Input.receipts.1;have y:=Input.receipts.2.2.1
        norm_num [Input.intercept,Input.turnRate,Input.tipRate,Input.piTop] at y;linarith only [x,y])
    linarith only [branch,cert,Real.pi_lt_d6,pos,t,min_le_left (13/10:ℝ) (length (vsub a b))]
  · have t : angle a b≤1/16:=h
    have l : length (vsub a b)≤1/2:=f
    have cert : (1/2:ℝ)+(77/100)*(3141593/1000000)+(99/8)/16<3843/1000 := by
      simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
        (Rat.cast_lt (K:=ℝ)).mpr (show (1/2:ℚ)+(77/100)*(3141593/1000000)+(99/8)/16<3843/1000 by
        have x:=Input.receipts.2.1;have y:=Input.receipts.2.2.2
        norm_num [Input.intercept,Input.turnRate,Input.tipRate,Input.piTop] at y;linarith only [x,y])
    linarith only [branch,cert,Real.pi_lt_d6,pos,t,l,min_le_right (13/10:ℝ) (length (vsub a b))]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
