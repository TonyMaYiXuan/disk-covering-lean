module

public import DiskCovering.N29.Lower.B17.Fan.CoarseProbe
meta import DiskCovering.N29.Lower.B17.Fan.CoarseProbe

@[expose] public section

/-! The endpoint angle is bounded by the first rational test ray whose
oriented determinant is positive across the whole coordinate rectangle.
Closed rectangles crossing the origin retain the full angle π. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
open Exact.Interval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def owners (a : Fin 32) : Bounds := ⟨ownerGrid 32 a.val,ownerGrid 32 (a.val+1)⟩
def shellLine (i : Nat) := grid 15112500 44163100 32 i
def shell (i : Fin 32) : Bounds := ⟨shellLine i.val,shellLine (i.val+1)⟩
def phases (k : Fin 25) : Bounds := ⟨(k.val:ℚ)/128,((k.val:ℚ)+1)/128⟩
def absc (p : Bounds) : Bounds :=
  ⟨(read samples (p.hi/2)).cos.lo,(read samples (p.lo/2)).cos.hi⟩
def ordinate (p : Bounds) : Bounds :=
  ⟨(read samples (p.lo/2)).sin.lo,(read samples (p.hi/2)).sin.hi⟩
def xBox (S U P : Bounds) := subBounds (mulBounds U (absc P)) S
def yBox (U P : Bounds) := mulBounds U (ordinate P)
def radialAngle (P : Bounds) := mulBounds piBounds P

attribute [local irreducible] DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar.read samples

theorem polarized {P : Bounds} {a : ℝ} (ok : 0≤P.lo ∧ P.lo≤P.hi ∧ P.hi≤1/2)
    (inRange : (P.lo:ℝ)*Real.pi≤a ∧ a≤(P.hi:ℝ)*Real.pi) :
    Contains (absc P) (Real.cos a) ∧ Contains (ordinate P) (Real.sin a) ∧ Contains (radialAngle P) a := by
  obtain ⟨l,h,t⟩ := ok
  have endpoint (x : ℚ) (low : 0≤x) (high : x≤1/2) :
      Contains (read samples (x/2)).sin (Real.sin (2*Real.pi*((x/2:ℚ):ℝ))) ∧
      Contains (read samples (x/2)).cos (Real.cos (2*Real.pi*((x/2:ℚ):ℝ))) :=
    FanScalar.Trigs.correct (read_ok (u:=x/2) trig_checked (by constructor <;> linarith))
  obtain ⟨sl,cl⟩ := endpoint P.lo l (h.trans t)
  obtain ⟨sh,ch⟩ := endpoint P.hi (l.trans h) t
  have eq (x : ℚ) : 2*Real.pi*((x/2:ℚ):ℝ)=(x:ℝ)*Real.pi := by push_cast;ring
  rw [eq] at sl cl sh ch
  have low : 0≤(P.lo:ℝ)*Real.pi := mul_nonneg (by exact_mod_cast l) Real.pi_pos.le
  have high : (P.hi:ℝ)*Real.pi≤Real.pi/2 := by
    have t' : (P.hi:ℝ)≤1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 t
    have h' := mul_le_mul_of_nonneg_right t' Real.pi_pos.le
    linarith only [h']
  have near : Contains P (a/Real.pi) := ⟨(le_div_iff₀ Real.pi_pos).mpr inRange.1,(div_le_iff₀ Real.pi_pos).mpr inRange.2⟩
  have rr := mulBounds_contains pi_contains near
  rw [show Real.pi*(a/Real.pi)=a by field_simp] at rr
  have ca := Real.cos_le_cos_of_nonneg_of_le_pi low (by linarith only [inRange.2,high,Real.pi_pos]) inRange.1
  have cb := Real.cos_le_cos_of_nonneg_of_le_pi (low.trans inRange.1) (by linarith only [high,Real.pi_pos]) inRange.2
  have sa := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [low,Real.pi_pos]) (inRange.2.trans high) inRange.1
  have sb := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [low,inRange.1,Real.pi_pos]) high inRange.2
  refine ⟨?_,?_,rr⟩
  · unfold absc Contains
    exact ⟨ch.1.trans cb,ca.trans cl.2⟩
  · unfold ordinate Contains
    exact ⟨sl.1.trans sa,sb.trans sh.2⟩

def rays : List (Fin 8) := (List.finRange 8).drop 1
def cut (k : Fin 8) : ℚ := (k.val:ℚ)/8
def rayEmit (X Y : Bounds) (k : Fin 8) :=
  let t := read samples (cut k/2)
  0<(subBounds (mulBounds X t.sin) (mulBounds Y t.cos)).lo

instance (X Y : Bounds) (k : Fin 8) : Decidable (rayEmit X Y k) :=
  inferInstanceAs (Decidable (0<(_ : ℚ)))

def firstRay (X Y : Bounds) : List (Fin 8) → ℚ
  | [] => 1
  | k::ks => if rayEmit X Y k then cut k else firstRay X Y ks

theorem ray_sound {X Y : Bounds} {b v : ℝ} (vr : 0≤v) (bp : b∈Set.Icc (0:ℝ) Real.pi)
    (xc : Contains X (v*Real.cos b)) (yc : Contains Y (v*Real.sin b)) (ks : List (Fin 8)) :
    b≤Real.pi*(firstRay X Y ks:ℝ) := by
  induction ks with
  | nil => simpa [firstRay] using bp.2
  | cons k ks ih =>
    by_cases h : rayEmit X Y k
    · simp only [firstRay,ite_eq_left h]
      let m := Real.pi*(cut k:ℝ)
      have u : 0≤cut k ∧ cut k≤1 := by
        have fixed : ∀ i : Fin 8,0≤cut i ∧ cut i≤1 := by native_decide
        exact fixed k
      obtain ⟨sn,co⟩ := FanScalar.Trigs.correct (read_ok (u:=cut k/2) trig_checked (by constructor <;> linarith only [u.1,u.2]))
      have ang : 2*Real.pi*((cut k/2:ℚ):ℝ)=m := by dsimp [m];push_cast;ring
      rw [ang] at sn co
      have positive := Exact.Interval.ScalarTrigInterval.positive h (subBounds_contains (mulBounds_contains xc sn) (mulBounds_contains yc co))
      have nonneg := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤cut k by exact_mod_cast u.1)
      by_contra fail
      have pos : 0<b-m := sub_pos.mpr (lt_of_not_ge fail)
      have top : b-m≤Real.pi := by linarith only [bp.2,nonneg]
      have sine := Real.sin_nonneg_of_nonneg_of_le_pi pos.le top
      rw [Real.sin_sub] at sine
      nlinarith only [positive,mul_nonneg vr sine]
    · simpa only [firstRay,ite_eq_right h] using ih

def sep (z : Bounds) := max 0 (max z.lo (-z.hi))

theorem sep_bound {Z : Bounds} {x : ℝ} (h : Contains Z x) : (sep Z:ℝ)^2≤x^2 := by
  have small : (sep Z:ℝ)≤|x| := by
    dsimp [sep];push_cast;apply max_le (abs_nonneg _)
    exact max_le (h.1.trans (le_abs_self _)) ((neg_le_neg h.2).trans (neg_le_abs _))
  have low : 0≤sep Z := le_max_left _ _
  simpa only [sq_abs] using (sq_le_sq₀ (show (0:ℝ)≤sep Z by exact_mod_cast low) (abs_nonneg _)).mpr small

def ticketAt (e:ℚ) (S U P : Bounds) : ℚ :=
  let X := xBox S U P
  let Y := yBox U P
  if 4<(sep X)^2+(sep Y)^2 then 0 else
    let B := mulBounds piBounds ⟨0,firstRay X Y rays⟩
    absUpper (subBounds (subBounds (scaleBounds (mulBounds S Y) (1/2)) (scaleBounds B e))
      (scaleBounds (radialAngle P) (price-eta)))

abbrev ticket:=ticketAt eta

theorem ticket_at_sound (e:ℚ) {S U P : Bounds} {s u a b v : ℝ}
    (hs : Contains S s) (hu : Contains U u) (ok : 0≤P.lo ∧ P.lo≤P.hi ∧ P.hi≤1/2)
    (ang : (P.lo:ℝ)*Real.pi≤a ∧ a≤(P.hi:ℝ)*Real.pi)
    (bs : b∈Set.Icc (0:ℝ) Real.pi) (rank : v∈Set.Icc (0:ℝ) 2)
    (fx : u*Real.cos a-s=v*Real.cos b) (fy : u*Real.sin a=v*Real.sin b) :
    |s*u*Real.sin a/2-(e:ℝ)*b-((price:ℝ)-(eta:ℝ))*a|≤(ticketAt e S U P:ℝ) := by
  obtain ⟨c,d,span⟩ := polarized ok ang
  have xx := subBounds_contains (mulBounds_contains hu c) hs
  have yy := mulBounds_contains hu d
  have x : Contains (xBox S U P) (v*Real.cos b) := fx ▸ xx
  have y : Contains (yBox U P) (v*Real.sin b) := fy ▸ yy
  dsimp only [ticketAt]
  split_ifs with impossible
  · have bad : (4:ℝ)<(sep (xBox S U P):ℝ)^2+(sep (yBox U P):ℝ)^2 := by exact_mod_cast impossible
    have id := congrArg (fun z : ℝ => v^2*z) (Real.sin_sq_add_cos_sq b)
    have small := (sq_le_sq₀ rank.1 (by norm_num : (0:ℝ)≤2)).mpr rank.2
    nlinarith only [bad,sep_bound x,sep_bound y,id,small]
  · have hi := ray_sound rank.1 bs x y rays
    have pass : Contains (⟨0,firstRay (xBox S U P) (yBox U P) rays⟩ : Bounds) (b/Real.pi) := by
      refine ⟨by simpa using div_nonneg bs.1 Real.pi_pos.le,(div_le_iff₀ Real.pi_pos).mpr ?_⟩
      simpa only [mul_comm] using hi
    have B := mulBounds_contains pi_contains pass
    rw [show Real.pi*(b/Real.pi)=b by field_simp] at B
    have mass := subBounds_contains (subBounds_contains (scaleBounds_contains (mulBounds_contains hs yy) (1/2))
        (scaleBounds_contains B e)) (scaleBounds_contains span (price-eta))
    apply (le_of_eq _).trans (absUpper_sound mass)
    congr 1;push_cast;ring

theorem ticket_sound {S U P : Bounds} {s u a b v : ℝ}
    (hs : Contains S s) (hu : Contains U u) (ok : 0≤P.lo ∧ P.lo≤P.hi ∧ P.hi≤1/2)
    (ang : (P.lo:ℝ)*Real.pi≤a ∧ a≤(P.hi:ℝ)*Real.pi)
    (bs : b∈Set.Icc (0:ℝ) Real.pi) (rank : v∈Set.Icc (0:ℝ) 2)
    (fx : u*Real.cos a-s=v*Real.cos b) (fy : u*Real.sin a=v*Real.sin b) :
    |s*u*Real.sin a/2-(eta:ℝ)*b-((price:ℝ)-(eta:ℝ))*a|≤(ticket S U P:ℝ) :=
  ticket_at_sound eta hs hu ok ang bs rank fx fy

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
