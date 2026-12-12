module

public import DiskCovering.N29.Lower.B18.MarkedOriginalArea
public import DiskCovering.N29.Lower.B18.K9.Chord
public import DiskCovering.N29.Lower.Classification.EightShellParameters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell shell_lower)
open Geometry.Basic (cross length length_sq unitDisk_iff)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

/-- Common translation of the normalized radii. The facing angles retain
their signs, including backward steps of the actual shell walk. -/
def shellRadius (r : ℝ) (p : Point) : ℝ := length p/r-(1/r-(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ))

private theorem sine_parts (u : ℝ) (hu : |u|≤82/100) {w : ℝ} (lo : 3≤w) (hi : w≤10) :
    (5/6:ℝ)*max 0 u-max 0 (-u)≤Real.sin u ∧
    (5/2:ℝ)*max 0 u-10*max 0 (-u)≤w*Real.sin u := by
  by_cases pos : 0≤u
  · rw [max_eq_right pos,max_eq_left (neg_nonpos.mpr pos)]
    have one : u≤1 := by linarith only [(abs_le.mp hu).2]
    have cube : u^3≤u := by
      nlinarith only [mul_nonneg (mul_nonneg pos (sub_nonneg.mpr one)) (show 0≤1+u by linarith)]
    have s : (5/6:ℝ)*u≤Real.sin u := by linarith only [Real.sin_ge_sub_cube pos,cube]
    constructor
    · linarith
    · have ss : 0≤Real.sin u := by linarith
      nlinarith only [s,mul_nonneg (sub_nonneg.mpr lo) ss]
  · have neg : u≤0 := le_of_lt (lt_of_not_ge pos)
    rw [max_eq_left neg,max_eq_right (neg_nonneg.mpr neg)]
    have s := Real.sin_le (x:=-u) (neg_nonneg.mpr neg)
    rw [Real.sin_neg] at s
    constructor
    · linarith
    · nlinarith only [mul_nonneg (show 0≤w by linarith) (show 0≤Real.sin u-u by linarith),
        mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr neg)]

/-- The total negative turning is at most one radian. This gives both
coefficient signs needed to remove a nonnegative common radial offset. -/
theorem offset_nonnegative (u w : Fin 10→ℝ) (turn : ∑ i,u i=2*Real.pi)
    (small : ∀ i,|u i|≤82/100) (weights : ∀ i,3≤w i ∧ w i≤10) :
    0≤∑ i,Real.sin (u i) ∧ 0≤∑ i,w i*Real.sin (u i) := by
  let pos (i : Fin 10) := max 0 (u i)
  let neg (i : Fin 10) := max 0 (-u i)
  have diff : (∑ i,pos i)-(∑ i,neg i)=2*Real.pi := by
    rw [←Finset.sum_sub_distrib,←turn]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [pos,neg]; by_cases h : 0≤u i
    · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    · have hn := le_of_lt (lt_of_not_ge h)
      simp [max_eq_left hn,max_eq_right (neg_nonneg.mpr hn)]
  have absSum : (∑ i,pos i)+(∑ i,neg i)≤82/10 := by
    rw [←Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i : Fin 10,(82/100:ℝ) := Finset.sum_le_sum (fun i _ => by
        dsimp [pos,neg]
        by_cases h : 0≤u i
        · simpa only [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero,abs_of_nonneg h] using small i
        · have hn := le_of_lt (lt_of_not_ge h)
          simpa only [max_eq_left hn,max_eq_right (neg_nonneg.mpr hn),zero_add,abs_of_nonpos hn] using small i)
      _ = _ := by norm_num
  have N : (∑ i,neg i)≤1 := by linarith only [diff,absSum,Real.pi_gt_d2]
  have nn : 0≤∑ i,neg i := Finset.sum_nonneg (fun i _ => le_max_left _ _)
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (sine_parts (u i) (small i) (weights i).1 (weights i).2).1)
  have T := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (sine_parts (u i) (small i) (weights i).1 (weights i).2).2)
  change (∑ i : Fin 10, ((5/6:ℝ)*pos i-neg i))≤_ at S
  change (∑ i : Fin 10, ((5/2:ℝ)*pos i-10*neg i))≤_ at T
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at S T
  constructor <;> linarith only [diff,N,nn,S,T,Real.pi_gt_three]

def ReducedArea {n : ℕ} (d : Fin n→Point) (r : ℝ) (v : Fin 10→Fin n) (a : Lifts 10) (k : ℕ) : Prop :=
  (∀ i,151/100≤shellRadius r (d (v i)) ∧ shellRadius r (d (v i))≤451/100) ∧
  (∑ i,shellRadius r (d (v i))*shellRadius r (d (v (finRotate 10 i)))*Real.sin (a i).val)≤2*areaCost k

theorem reduced_area {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 10→Fin n} {a : Lifts 10}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) (bound : Area d r v k) : ReducedArea d r v a k := by
  let s (i : Fin 10) := shellRadius r (d (v i))
  let w (i : Fin 10) := s i+s (finRotate 10 i)
  let u (i : Fin 10) := (a i).val
  let e := 1/r-(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)
  have hr := cover_radius_pos L.covering
  have qr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q,Root.cap] at hu ⊢; linarith
  have ez : 0≤e := sub_nonneg.mpr ((le_div_iff₀ hr).mpr qr)
  have len (i : Fin 10) : 1-3*r≤length (d (v i)) := shell_lower D L.covering W
    (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
  have pos (i : Fin 10) : 0<length (d (v i)) := by
    have sm : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
    linarith [len i]
  have radii (i : Fin 10) : 151/100≤s i ∧ s i≤451/100 := by
    have inD : length (d (v i))≤1 := by nlinarith [length_sq (d (v i)),(unitDisk_iff _).mp (L.inside (v i))]
    have lo := div_le_div_of_nonneg_right (len i) hr.le
    have hi := div_le_div_of_nonneg_right inD hr.le
    have eqn : (1-3*r)/r=1/r-3 := by field_simp [hr.ne']
    rw [eqn] at lo
    simp only [one_div] at lo hi
    dsimp [s,shellRadius]
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
    constructor <;> linarith only [lo,hi]
  refine ⟨radii,?_⟩
  have sn := offset_nonnegative u w H.1 (step_limit (D:=D) L W hu P H pos)
    (fun i => by dsimp [w]; constructor <;> linarith [(radii i).1,(radii i).2,(radii (finRotate 10 i)).1,(radii (finRotate 10 i)).2])
  have dist (i) : length (d (v i))=r*(s i+e) := by dsimp [s,e,shellRadius]; field_simp [hr.ne']; ring
  let A := ∑ i,s i*s (finRotate 10 i)*Real.sin (u i)
  let B := ∑ i,w i*Real.sin (u i)
  let C := ∑ i,Real.sin (u i)
  have eqn : (∑ i,cross (d (v i)) (d (v (finRotate 10 i))))=r^2*(A+e*B+e^2*C) := by
    dsimp only [A,B,C]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [H.2.1 i,dist i,dist (finRotate 10 i)]
    dsimp [w,u]; ring
  unfold Area at bound
  rw [eqn] at bound
  change A≤2*areaCost k
  have le : A+e*B+e^2*C≤2*areaCost k := (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
    (by simpa only [mul_left_comm,mul_assoc,mul_comm] using bound)
  linarith only [le,mul_nonneg ez sn.2,mul_nonneg (sq_nonneg e) sn.1]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
