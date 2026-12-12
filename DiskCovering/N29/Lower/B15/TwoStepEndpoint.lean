module

public import DiskCovering.N29.Lower.B15.TwoStepPrice
public import DiskCovering.N29.Lower.Classification.TriangleRadialAngles
public import DiskCovering.N29.Lower.B16.Ear.QuietEnvelope

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open Geometry.Rod (orient)
open Geometry.Basic (cross length length_sq length_vsub_swap vsmul vsub)
open Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
noncomputable section

def markedRoof (L : ℝ) :=
  min (apexCap L (77/100)+(7/20)*Real.pi)
      (apexCap L (77/100-7/40)+(7/40)*Real.pi+skewAllowance (L^2) (7/20))

theorem tip_bound {a b ω L A : ℝ} (sum : a+b+ω=Real.pi)
    (a0 : 0≤a) (b0 : 0≤b) (ω0 : 0≤ω) (dp : 0<L)
    (triangle : ∀ t : ℝ,A+L^2/2*(Real.sin ((a-b)/2))^2+t*ω≤apexCap L t) :
    A+(77/100)*ω+(7/20)*a ≤ markedRoof L ∧ A+(77/100)*ω+(7/20)*b ≤ markedRoof L := by
  let v:=(a-b)/2
  have lo:=le_abs_self v;have hi:=neg_le_abs v
  have lim : |v|≤Real.pi/2:=by apply abs_le.mpr;dsimp only [v];constructor <;> linarith only [a0,b0,ω0,sum]
  have sinSq : (Real.sin |v|)^2=(Real.sin v)^2:=by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,Real.sin_neg,neg_sq]
  have skew:=allowance (sq_pos_of_pos dp) (by norm_num : 0≤(7/20:ℝ)) (abs_nonneg v) lim
  rw [sinSq] at skew
  have any:=triangle (77/100);have adj:=triangle (77/100-7/40)
  change A+L^2/2*(Real.sin v)^2+_≤_ at any adj
  have gap:=mul_nonneg (sq_nonneg L) (sq_nonneg (Real.sin v))
  have two (x : ℝ) (bound : x≤Real.pi) (point : x≤(a+b)/2+|v|) :
      A+(77/100)*ω+(7/20)*x ≤ markedRoof L:=by
    unfold markedRoof
    apply le_min
    · linarith only [any,bound,gap]
    · linarith only [adj,skew,point,sum]
  constructor
  · exact two a (by linarith only [b0,ω0,sum]) (by dsimp only [v] at lo;linarith only [lo])
  · exact two b (by linarith only [a0,ω0,sum]) (by dsimp only [v] at hi;linarith only [hi])

def radialFloor (a b : Point) :=
  max 0 ((Real.pi-angle a b)/2-DiskCovering.N29.Lower.Classification.TriangleRadialAngles.imbalance (length a*length b) ((length a-length b)^2) (angle a b))

def lowerFee (a b : Point) :=
  length a*length b*Real.sin (angle a b)/2+(7/20)*radialFloor a b-(99/8)*angle a b-markedRoof (length (vsub a b))

theorem common_circle {a b s : Point} (sgn : 0<orient a b s) (chart : Chart a b s) :
    let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b;let L:=length (vsub a b)
    α+β+ω=Real.pi ∧ 0<ω ∧ 0<L ∧ ∀ z : ℝ,
      orient a b s/2+L^2/2*(Real.sin ((α-β)/2))^2+z*ω≤apexCap L z := by
  let L:=length (vsub a b)
  let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b
  obtain ⟨sum,R,r0,r1,_,_,sq,area⟩:=chart
  have symm : corner b s a=β:=angle_symm _ _
  rw [symm] at sum area
  change α+β+ω=Real.pi at sum
  change sqDist a b=4*R^2*(Real.sin ω)^2 at sq
  have dp : 0<L:=by
    have z:=(lengths_pos_of_cross_pos sgn).1
    change 0<length (vsub b a) at z
    rwa [length_vsub_swap b a] at z
  have oo : 0<cross (vsub a s) (vsub b s):=by dsimp [orient,cross,vsub] at sgn ⊢;nlinarith only [sgn]
  have wr : ω∈Set.Ioo 0 Real.pi:=angle_pos_lt_pi_of_cross_pos oo
  have chord : L=2*R*Real.sin ω:= (sq_eq_sq₀ dp.le (mul_nonneg (by linarith only [r0])
      (Real.sin_pos_of_pos_of_lt_pi wr.1 wr.2).le)).mp (by
        have ds : L^2=sqDist a b:=length_sq _;nlinarith only [sq,ds])
  change Geometry.Wheel.WheelTriangleGeometry.triangleArea a b s=R^2*(Real.sin (2*α)+Real.sin (2*β)+Real.sin (2*ω))/2 at area
  have law : orient a b s/2=2*R^2*Real.sin α*Real.sin β*Real.sin ω:=by
    change |orient a b s|/2=_ at area
    rw [abs_of_pos sgn,sine_identity sum] at area
    linarith only [area]
  exact ⟨sum,wr.1,dp,fun z=>skew_cap sum law chord dp r0 r1 wr z⟩

def bareFee (a b s : Point) :=
  cross a b/2-orient a b s/2-(77/100)*baseAngle s a b-(99/8)*angle a b

theorem bare_bound {a b s : Point} (ray : 0<cross a b) (sgn : 0<orient a b s) (triangle : Chart a b s) :
    length a*length b*Real.sin (angle a b)/2-(99/8)*angle a b-apexCap (length (vsub a b)) (77/100)≤bareFee a b s := by
  obtain ⟨_,_,_,fees⟩:=common_circle sgn triangle
  have paid:=fees (77/100)
  have gap:=mul_nonneg (sq_nonneg (length (vsub a b))) (sq_nonneg (Real.sin ((baseAngle a b s-baseAngle b a s)/2)))
  have flux:=cross_eq_of_nonneg ray.le
  unfold bareFee
  linarith only [paid,gap,flux]

/-- Only the two actual owner radii, their forward angle and their chord enter
this lower bound. It handles both endpoint choices on the same original face. -/
theorem both_fees {a b s : Point} (ray : 0<cross a b) (sgn : 0<orient a b s) (chart : Chart a b s) (ep : Bool) :
    lowerFee a b≤fee a b s ep := by
  let α:=baseAngle a b s;let β:=baseAngle b a s;let ω:=baseAngle s a b
  obtain ⟨sum,wp,dp,support⟩:=common_circle sgn chart
  have bill:=tip_bound sum (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1 wp.le dp support
  have ends:=DiskCovering.N29.Lower.Classification.TriangleRadialAngles.endpoints ray
  change radialFloor a b≤radialAngle a b ∧ radialFloor a b≤radialAngle b a at ends
  have flux:=cross_eq_of_nonneg ray.le
  change _≤fee a b s ep
  cases ep <;> simp only [fee,correction,ite_false,ite_true,Bool.false_eq_true,lowerFee]
  · change _≤cross a b/2-orient a b s/2-(77/100)*ω-(99/8)*angle a b+(7/20)*(radialAngle a b-α)
    linarith only [ends.1,bill.1,flux]
  · change _≤cross a b/2-orient a b s/2-(77/100)*ω-(99/8)*angle a b+(7/20)*(radialAngle b a-β)
    linarith only [ends.2,bill.2,flux]

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def EndpointPrice {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (T : Frame m) : Prop :=
  ∀ (i : O) (ep : Bool),let a:=outer D hb i;let b:=outer D hb (i+1);let s:=center r d (v (T.side i))
    lowerFee a b≤fee a b s ep

theorem physical_triangle_at (M : CappedMinimum 29 n r d) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T) (apart : Disjoint Q (positiveOwners d)) (i : O)
    (k : ℝ) (kp : 0<k) (kr : k*r≤1) :
    Chart (vsmul k (d (ownerAt D hb i))) (vsmul k (d (ownerAt D hb (i+1)))) (vsmul k (d (v (T.side i)))) := by
  let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1);let s:=v (T.side i)
  have owner (j) : ownerAt D hb j∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sq : s∈Q := (Finset.mem_filter.mp (A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (T.side i)))).1
  have no:=Finset.disjoint_left.mp apart sq
  have ab : a≠b := D.listed.1.ne ((slot hb).injective.ne ((by decide : ∀ j : O,j≠j+1) i))
  have fm : ({a,b,s}:Finset (Fin n))∈D.labels.1:=by
    have h:=A.rimFaces (slot hb i)
    have eq : side D A.third (slot hb i)={a,b,s}:=by
      have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
      change ({A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))}:Finset (Fin n))={a,b,s}
      rw [R.address.rim i,next]
      ext k
      simp only [a,b,s,ownerAt,Finset.mem_insert,Finset.mem_singleton]
      tauto
    exact eq ▸ h
  have chart:=actual_scaled M D.incidences.recurs kp kr fm
    (i:=a) (j:=b) (k:=s) (by simp) (by simp) (by simp) ab (fun e=>no (e ▸ owner i)) (fun e=>no (e ▸ owner (i+1)))
  exact chart

theorem physical_triangle (M : CappedMinimum 29 n r d) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T) (apart : Disjoint Q (positiveOwners d)) (i : O) :
    Chart (outer D hb i) (outer D hb (i+1)) (center r d (v (T.side i))) := by
  have rp:=cover_radius_pos M.covering
  exact physical_triangle_at M R apart i r⁻¹ (inv_pos.mpr rp) (by rw [inv_mul_cancel₀ rp.ne'])

theorem physical_endpoint (M : CappedMinimum 29 n r d) {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (R : Reading A hb T) (apart : Disjoint Q (positiveOwners d)) :
    EndpointPrice (hb:=hb) A T := by
  intro i ep
  have rp:=cover_radius_pos M.covering
  exact both_fees (ray_positive M rp i) (soo_positive M rp R apart i) (physical_triangle M R apart i) ep

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep
