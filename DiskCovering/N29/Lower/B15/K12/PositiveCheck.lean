module

public import DiskCovering.N29.Lower.B15.K12.PositiveGeometry
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Circle.HarmonicCapTree
meta import DiskCovering.N29.Lower.B15.K12.PositiveGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
open Exact.Interval
open scoped BigOperators
def obs (i : Fin 12) : ℚ := (![1121,1805,1567,1329,883,823,1031,972,1448,1091,1240,913] : Fin 12→ℚ) i/1000
def weight (i : Fin 12) : ℚ := (![457,436,435,389,373,265,236,213,182,160,152,132] : Fin 12→ℚ) i/10000
def budget (g : ℕ) : ℚ := if g=0 then 31/100 else if g=1 then 56/125 else 179/200
def rad (u : ℕ) : ℚ := (u:ℚ)/100000
def cosine (u : ℕ) : ℚ := if u=0 then 1 else (⌈(Exact.Interval.RationalTrig.cosRadianBounds (rad u)).2*100000000⌉:ℚ)/100000000
def clip (b l h : ℚ) := max l (min h b)
def poly {K : Type*} [Field K] (b d x : K) := x^2-2*b*x+d
def legCheck (I : Bounds) (R : ℚ) (u : ℕ) : Bool := decide (0<R ∧ (u=314160 ∨
  (u≤314159 ∧ (0<I.lo ∨ 1<R) ∧ 0≤poly (R*cosine u) (R^2-1) (clip (R*cosine u) I.lo I.hi))))
def floorK (b : ℚ) := max 0 ((q-1-b)/2)
def turnCheck (b : ℚ) (u : ℕ) : Bool :=
  let c:=cosine u
  let center:=q*(1-c)/2
  decide (u≤314159 ∧ 0≤c ∧ c≤1 ∧ 0≤2*poly center ((q^2*(1-c)-1-c)/2) (clip center (floorK b) 1))
noncomputable def arc (R s : ℝ) := if s=0 then (if R≤1 then Real.pi else 0) else Real.arccos ((s^2+R^2-1)/(2*s*R))
noncomputable def mass (s : ℝ) := ∑ i,(weight i:ℝ)*arc (obs i) s

theorem params : (∀ i,0<obs i ∧ obs i<q-2 ∧ 0<weight i) ∧
  9*budget 1+3*budget 2+2*budget 0+1/50<(314159/100000:ℚ)*(2+∑ i,weight i) := by native_decide

private theorem cosine_le {u : ℕ} (h : u≤314159) : Real.cos (rad u)≤(cosine u:ℝ) := by
  by_cases z : u=0
  · subst u;norm_num [cosine,rad]
  have hi : |rad u|≤7 := by
    have ub : (u:ℚ)≤314159:=by exact_mod_cast h
    unfold rad;rw [abs_of_nonneg (by positivity)];linarith only [ub]
  have c:= (Exact.Interval.RationalTrig.cosRadian_enclosed _ hi).2
  have r : (Exact.Interval.RationalTrig.cosRadianBounds (rad u)).2≤cosine u := by
    rw [cosine,ite_eq_right z];apply (le_div_iff₀ (by norm_num)).mpr;exact Int.le_ceil _
  exact c.trans (by exact_mod_cast r)

private theorem inverse {u : ℕ} (h : u≤314159) {x : ℝ} (bound : (cosine u:ℝ)≤x) :
    Real.arccos x≤(rad u:ℝ) := by
  have ub : (u:ℝ)≤314159:=by exact_mod_cast h
  have lo : 0≤(rad u:ℝ):=by unfold rad;positivity
  have hi : (rad u:ℝ)≤Real.pi:=by unfold rad;push_cast;linarith only [ub,Real.pi_gt_d6]
  have m:=Real.arccos_le_arccos ((cosine_le h).trans bound)
  rwa [Real.arccos_cos lo hi] at m

private theorem lowerPoly (b d l h : ℚ) {x : ℝ} (lo : (l:ℝ)≤x) (hi : x≤(h:ℝ)) :
    (poly b d (clip b l h):ℝ)≤poly (b:ℝ) (d:ℝ) x := by
  have le : l≤h:=by exact_mod_cast lo.trans hi
  by_cases a : b≤l
  · rw [clip,min_eq_right (a.trans le),max_eq_left a]
    unfold poly
    have b' : (b:ℝ)≤l := by exact_mod_cast a
    have w:=mul_nonneg (sub_nonneg.mpr lo) (show 0≤x+l-2*(b:ℝ) by linarith only [b',lo])
    nlinarith only [w]
  by_cases a' : h≤b
  · rw [clip,min_eq_left a',max_eq_right le]
    unfold poly
    have b' : (h:ℝ)≤b := by exact_mod_cast a'
    have w:=mul_nonneg (sub_nonneg.mpr hi) (show 0≤2*(b:ℝ)-x-h by linarith only [b',hi])
    nlinarith only [w]
  rw [clip,min_eq_right (le_of_not_ge a'),max_eq_right (le_of_not_ge a)]
  unfold poly;nlinarith only [sq_nonneg (x-b)]

theorem leg_sound {I : Bounds} {R : ℚ} {u : ℕ} (ok : legCheck I R u=true)
    {s : ℝ} (live : Contains I s) (sp : 0≤s) : arc R s≤(rad u:ℝ) := by
  obtain ⟨rp,h⟩:=of_decide_eq_true ok
  have rp' : 0<(R:ℝ):=by exact_mod_cast rp
  by_cases z : s=0
  · subst s
    rw [arc,ite_eq_left (show (0:ℝ)=0 from rfl)]
    by_cases rle : (R:ℝ)≤1
    · rw [ite_eq_left rle]
      have full : u=314160:=by
        rcases h with h|h
        · exact h
        rcases h.2.1 with h|h
        · have z : (0:ℝ)<I.lo:=by exact_mod_cast h
          linarith only [z,live.1]
        · have z : (1:ℝ)<R:=by exact_mod_cast h
          linarith only [z,rle]
      rw [full];norm_num [rad];linarith only [Real.pi_lt_d6]
    · rw [ite_eq_right rle]
      unfold rad; positivity
  rw [arc,ite_eq_right z]
  rcases h with h|⟨h,_,ex⟩
  · rw [h];norm_num [rad];linarith only [Real.arccos_le_pi ((s^2+(R:ℝ)^2-1)/(2*s*R)),Real.pi_lt_d6]
  have keep:=lowerPoly (R*cosine u) (R^2-1) I.lo I.hi live.1 live.2
  have sign : (0:ℝ)≤((poly (R*cosine u) (R^2-1) (clip (R*cosine u) I.lo I.hi):ℚ):ℝ):=by exact_mod_cast ex
  unfold poly at sign keep
  push_cast at sign keep
  have lowerCost:=sign.trans keep
  apply inverse h
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne sp (Ne.symm z))) rp')).mpr
  nlinarith only [lowerCost]

theorem turn_sound {I : Bounds} {u : ℕ} (ok : turnCheck I.hi u=true)
    {s t : ℝ} (live : Contains I s) (data : Admissible s t) : t≤(rad u:ℝ) := by
  obtain ⟨k,m,k0,k1,sk,mk,turn⟩:=data
  obtain ⟨hu,hc,hh,cost⟩:=of_decide_eq_true ok
  let c : ℝ:=cosine u
  have c0 : 0≤c := by
    change (0:ℝ)≤(cosine u:ℝ)
    exact_mod_cast hc
  have c1 : c≤1 := by
    change (cosine u:ℝ)≤(1:ℝ)
    exact_mod_cast hh
  have inside : (floorK I.hi:ℝ)≤k := by
    unfold floorK
    push_cast
    apply max_le k0
    have bound : (3609/800:ℝ)-1-2*k≤s := by
      simpa [q] using sk
    linarith only [bound,live.2]
  let b : ℚ:=q*(1-cosine u)/2
  let d : ℚ:=(q^2*(1-cosine u)-1-cosine u)/2
  have pay : (0:ℝ)≤2*((poly b d (clip b (floorK I.hi) 1):ℚ):ℝ):=by exact_mod_cast cost
  have best:=lowerPoly b d (floorK I.hi) 1 inside (by simpa only [Rat.cast_one] using k1)
  have sign : 0≤(1-c)*((q:ℝ)-k)^2-(1+c)*(1-k^2) := by
    dsimp [b,d,poly,c] at pay best ⊢;push_cast at pay best ⊢;nlinarith only [pay,best]
  have qp : 2≤(q:ℝ)-k:=by norm_num [q];linarith only [k1]
  have md:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [qp] : 0≤(q:ℝ)-k) mk 2) (sub_nonneg.mpr c1)
  have h : 0≤1-k^2:=by nlinarith only [pow_le_pow_left₀ k0 k1 2]
  apply turn.trans (inverse hu ?_)
  apply (le_div_iff₀ (by nlinarith only [qp,mk,h,sq_nonneg (m-2)] : 0<m^2+(1-k^2))).mpr
  change c*(_)≤_
  nlinarith only [sign,md]

inductive Cover
| leaf (angle : ℕ) (fees : Fin 12→ℕ) | branch (left right : Cover)

def check (g : ℕ) (I : Bounds) : Cover→Bool
  | .leaf u a=>decide ((∀ i,legCheck I (obs i) (a i)=true) ∧ (g=0 ∨ turnCheck I.hi u=true) ∧
      (g:ℚ)*rad u+(∑ i,weight i*rad (a i))<budget g)
  | .branch x y=>check g (Geometry.Circle.HarmonicCapTree.leftHalf I) x && check g (Geometry.Circle.HarmonicCapTree.rightHalf I) y

theorem sound (g : ℕ) (C : Cover) {I : Bounds} (ok : check g I C=true) {s t : ℝ}
    (live : Contains I s) (sp : 0≤s) (valid : g≠0 → Admissible s t) :
    mass s+(g:ℝ)*t<(budget g:ℝ) := by
  induction C generalizing I with
  | branch x y left right=>
    obtain ⟨ex,ey⟩:=Bool.and_eq_true_iff.mp ok
    rcases Geometry.Circle.HarmonicCapTree.midpoint_cases live with h|h
    · exact left ex h
    · exact right ey h
  | leaf u a=>
    obtain ⟨feet,turn,pay⟩:=of_decide_eq_true ok
    have upper : mass s≤∑ i,(weight i:ℝ)*(rad (a i):ℝ):=by
      apply Finset.sum_le_sum;intro i _
      exact mul_le_mul_of_nonneg_left (leg_sound (feet i) live sp) (by exact_mod_cast (params.1 i).2.2.le)
    have angle : (g:ℝ)*t≤(g:ℝ)*(rad u:ℝ) := by
      by_cases z : g=0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (turn_sound (turn.resolve_left z) live (valid z)) (Nat.cast_nonneg _)
    have price : (g:ℝ)*(rad u:ℝ)+(∑ i,(weight i:ℝ)*(rad (a i):ℝ))<(budget g:ℝ):=by exact_mod_cast pay
    linarith only [upper,angle,price]
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
