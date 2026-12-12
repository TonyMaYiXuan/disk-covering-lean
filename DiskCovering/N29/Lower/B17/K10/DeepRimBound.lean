module

public import DiskCovering.N29.Lower.Classification.OverlapPrice
public import DiskCovering.N29.Lower.Classification.AnnularScale
public import DiskCovering.Geometry.Circle.HarmonicCapTree

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot Exact.Interval Geometry.Circle.HarmonicCapTree

def poly (x : ℚ) := x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11+x^13/13-x^15/15+x^17/17
theorem arctan_price (x : ℚ) (pos : 0≤x) : Real.arctan (x:ℝ)≤(poly x:ℝ) := by
  let F:=fun t : ℝ=>t-t^3/3+t^5/5-t^7/7+t^9/9-t^11/11+t^13/13-t^15/15+t^17/17-Real.arctan t
  have derive (t : ℝ) : HasDerivAt F (t^18/(1+t^2)) t := by
    have v:=hasDerivAt_id t
    have d3:=v.sub ((v.pow 3).div_const 3)
    have d5:=d3.add ((v.pow 5).div_const 5)
    have d7:=d5.sub ((v.pow 7).div_const 7)
    have d9:=d7.add ((v.pow 9).div_const 9)
    have d11:=d9.sub ((v.pow 11).div_const 11)
    have d13:=d11.add ((v.pow 13).div_const 13)
    have d15:=d13.sub ((v.pow 15).div_const 15)
    have d17:=d15.add ((v.pow 17).div_const 17)
    have h:=d17.sub (Real.hasDerivAt_arctan t)
    convert h using 1 <;> first | rfl | (dsimp;field_simp [show 1+t^2≠0 by positivity];ring)
  have grow:=monotone_of_hasDerivAt_nonneg derive (fun t=>by positivity)
  have payment:=grow (show (0:ℝ)≤x by exact_mod_cast pos)
  unfold poly;push_cast
  simpa [F] using (sub_nonneg.mp (show 0≤F x by simpa [F] using payment))

theorem tangent {x z : ℝ} (xp : 0≤x) (zp : 0≤z) :
    Real.arctan x≤Real.arctan z+(x-z)/(1+z^2) := by
  let b:=(1+z^2)⁻¹
  let H:=fun t : ℝ=>Real.arctan t-b*t
  have d (t : ℝ) : HasDerivAt H ((1+t^2)⁻¹-b) t := by
    have linear : HasDerivAt (fun y : ℝ => b*y) b t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul b
    have derivative := (Real.hasDerivAt_arctan t).sub linear
    have pointwise : Real.arctan - (fun y : ℝ => b*y) = H := rfl
    rw [pointwise, one_div] at derivative
    exact derivative
  have cont : Continuous H := by unfold H;fun_prop
  have bound : H x≤H z := by
    by_cases hz : x≤z
    · have inc : MonotoneOn H (Set.Icc (0:ℝ) z) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn (f':=fun t=>(1+t^2)⁻¹-b)
        · intro t _;exact (d t).hasDerivWithinAt
        · intro t m;have r:=interior_subset m
          exact sub_nonneg.mpr (inv_le_inv₀ (by positivity) (by positivity) |>.mpr
            (add_le_add_right (pow_le_pow_left₀ r.1 r.2 2) 1))
      exact inc ⟨xp,hz⟩ ⟨zp,le_rfl⟩ hz
    · have dec : AntitoneOn H (Set.Icc z x) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn (f':=fun t=>(1+t^2)⁻¹-b)
        · intro t _;exact (d t).hasDerivWithinAt
        · intro t m;have r:=interior_subset m
          exact sub_nonpos.mpr (inv_le_inv₀ (by positivity) (by positivity) |>.mpr
            (add_le_add_right (pow_le_pow_left₀ zp r.1 2) 1))
      exact dec ⟨le_rfl,le_of_not_ge hz⟩ ⟨le_of_not_ge hz,le_rfl⟩ (le_of_not_ge hz)
  dsimp [H,b] at bound
  rw [div_eq_mul_inv];linarith only [bound]

structure Edge (j : Bool) (h m x A : ℝ) : Prop where
  h0 : 0≤h
  h1 : h≤1
  m0 : 0≤m
  x0 : 0≤x
  angle : x*(m^2-h^2)≤2*h*m
  lens : if j then ((q:ℝ)-1)^2≤m^2+h^2 else (q:ℝ)≤m+Real.sqrt (1-h^2)
  area : A≤h*(1+Real.sqrt (1-h^2))

def scale : ℕ := 100000000
def rootLo (u : ℚ) : ℚ := (Nat.sqrt (u*(scale:ℚ)^2).floor.toNat:ℚ)/scale
def cellC (b : Bounds) := rootLo (1-b.lo^2)+1/(scale:ℚ)
def cellM (j : Bool) (b : Bounds) := if j then rootLo ((q-1)^2-b.hi^2) else q-cellC b
def cellK (j : Bool) (b : Bounds) := (cellM j b)^2-b.hi^2
def cellX (j : Bool) (b : Bounds) := 2*b.hi*cellM j b/cellK j b
def center (p : ℚ) (j : Bool) (b : Bounds) := min (cellX j b) (rootLo (2*p/cellK j b-1))
def fee (p : ℚ) (j : Bool) (b : Bounds) :=
  let z:=center p j b
  let slope:=1/(1+z^2)
  p*(poly z-slope*z)+max 0 (p*slope-cellK j b/2)*cellX j b+b.hi*(1+cellC b)
def test (p limit : ℚ) (j : Bool) (b : Bounds) := decide
  (0≤p ∧ 0≤b.lo ∧ 0≤cellC b ∧ 1-b.lo^2≤(cellC b)^2 ∧ 0<cellM j b ∧
  (if j then (cellM j b)^2≤(q-1)^2-b.hi^2 else cellM j b≤q-cellC b) ∧
  0<cellK j b ∧ 0≤center p j b ∧ fee p j b<limit)
def chords (p limit : ℚ) (j : Bool) (b : Bounds) (depth : ℕ) : Bool :=
  match depth with
  | 0 => test p limit j b
  | n+1=> test p limit j b || (chords p limit j (leftHalf b) n && chords p limit j (rightHalf b) n)

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot Exact.Interval Geometry.Circle.HarmonicCapTree

theorem test_sound {p limit : ℚ} {j : Bool} {b : Bounds} {h m x A : ℝ}
    (E : Edge j h m x A) (hit : Contains b h) (yes : test p limit j b=true) :
    (p:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A<limit := by
  obtain ⟨pp,lo,cc,cl,mm,mk,kk,zz,strict⟩:=of_decide_eq_true yes
  let c:=(cellC b:ℝ)
  let v:=(cellM j b:ℝ)
  let a:=(b.hi:ℝ)
  let k:=(cellK j b:ℝ)
  let X:=(cellX j b:ℝ)
  let z:=(center p j b:ℝ)
  let t:=1/(1+z^2)
  have p0 : (0:ℝ)≤p := by exact_mod_cast pp
  have c0 : 0≤c := Rat.cast_nonneg.mpr cc
  have v0 : 0<v := Rat.cast_pos.mpr mm
  have k0 : 0<k := Rat.cast_pos.mpr kk
  have z0 : 0≤z := Rat.cast_nonneg.mpr zz
  have a0 : 0≤a := E.h0.trans hit.2
  have ra:=Real.sq_sqrt (show 0≤1-h^2 by linarith only [pow_le_pow_left₀ E.h0 E.h1 2])
  have c' : Real.sqrt (1-h^2)≤c := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) c0).mp
    rw [ra]
    have low : (0:ℝ)≤b.lo := by exact_mod_cast lo
    have up : 1-(b.lo:ℝ)^2≤c^2 := by
      simpa only [c, Rat.cast_sub, Rat.cast_one, Rat.cast_pow] using
        (Rat.cast_le (K := ℝ)).mpr cl
    linarith only [up,pow_le_pow_left₀ low hit.1 2]
  have vm : v≤m := by
    have lens:=E.lens
    cases j with
    | false =>
      have pay : cellM false b ≤ q - cellC b := by simpa using mk
      have rel : v≤(q:ℝ)-c := by
        simpa only [c, v, Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr pay
      change (q:ℝ)≤m+Real.sqrt (1-h^2) at lens
      linarith only [rel,lens,c']
    | true =>
      have pay : (cellM true b)^2 ≤ (q-1)^2-b.hi^2 := by simpa using mk
      have rel : v^2≤((q:ℝ)-1)^2-a^2 := by
        simpa only [v, a, Rat.cast_sub, Rat.cast_one, Rat.cast_pow] using
          (Rat.cast_le (K := ℝ)).mpr pay
      change ((q:ℝ)-1)^2≤m^2+h^2 at lens
      apply (sq_le_sq₀ v0.le E.m0).mp
      linarith only [rel,lens,pow_le_pow_left₀ E.h0 hit.2 2]
  have kv : k=v^2-a^2 := by simp [k,v,a,cellK]
  have rk : k≤m^2-h^2 := by
    rw [kv];linarith only [pow_le_pow_left₀ v0.le vm 2,pow_le_pow_left₀ E.h0 hit.2 2]
  have Xeq : X=2*a*v/k := by simp [X,cellX,v,a,k]
  have xpos : 0≤X := by rw [Xeq];positivity
  have reduce : m*k≤v*(m^2-h^2) := by
    rw [kv]
    have fact:=mul_nonneg (sub_nonneg.mpr vm) (add_nonneg (mul_nonneg E.m0 v0.le) (sq_nonneg a))
    have other:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ E.h0 hit.2 2) v0.le
    nlinarith only [fact,other]
  have top : x≤X := by
    rw [Xeq]
    apply (le_div_iff₀ k0).mpr
    apply le_of_mul_le_mul_left (a := m) _ (v0.trans_le vm)
    calc
        m*(x*k)=x*(m*k) := by ring
        _≤x*(v*(m^2-h^2)) := mul_le_mul_of_nonneg_left reduce E.x0
        _=v*(x*(m^2-h^2)) := by ring
        _≤v*(2*h*m) := mul_le_mul_of_nonneg_left E.angle v0.le
        _≤m*(2*a*v) := by nlinarith only [mul_le_mul_of_nonneg_right hit.2 (mul_nonneg E.m0 v0.le)]
  have bend:=mul_le_mul_of_nonneg_left (tangent E.x0 z0) p0
  have ap:=mul_le_mul_of_nonneg_left (arctan_price (center p j b) zz) p0
  have aa:=mul_le_mul hit.2 (add_le_add_right c' 1) (by positivity : 0≤1+Real.sqrt (1-h^2)) a0
  have bound:=(mul_le_mul_of_nonneg_right rk E.x0)
  let line:=(p:ℝ)*t-k/2
  have adj : line*x≤max 0 line*X := by
    by_cases neg : line≤0
    · rw [max_eq_left neg,zero_mul];exact mul_nonpos_of_nonpos_of_nonneg neg E.x0
    · rw [max_eq_right (le_of_not_ge neg)];exact mul_le_mul_of_nonneg_left top (le_of_not_ge neg)
  have score : (p:ℝ)*((poly (center p j b):ℝ)-t*z)+max 0 line*X+a*(1+c)<(limit:ℝ) := by
    simpa only [fee,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_max,Rat.cast_zero,
      Rat.cast_one,Rat.cast_ofNat,z,t,k,c,X,a,line] using (show (fee p j b:ℝ)<limit by exact_mod_cast strict)
  change (p:ℝ)*Real.arctan x≤p*(Real.arctan z+(x-z)/(1+z^2)) at bend
  have id : (x-z)/(1+z^2)=t*(x-z) := by dsimp [t];ring
  rw [id] at bend
  dsimp only [line] at adj score
  nlinarith only [bend,ap,aa,E.area,bound,adj,score]

theorem chords_sound {p limit : ℚ} {j : Bool} {b : Bounds} {h m x A : ℝ}
    (E : Edge j h m x A) (hit : Contains b h) (fuel : ℕ) (ok : chords p limit j b fuel=true) :
    (p:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A<limit := by
  induction fuel generalizing b with
  | zero => exact test_sound E hit ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with done|next
    · exact test_sound E hit done
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp next
    rcases midpoint_cases hit with l|r
    · exact ih l left
    · exact ih r right

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
