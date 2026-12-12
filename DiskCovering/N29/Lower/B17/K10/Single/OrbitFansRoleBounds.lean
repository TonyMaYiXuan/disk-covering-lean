module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleCore

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (gram)
open Geometry.Basic (cross length length_nonneg sqDist_pos vsub)
open DiskCovering.Exact.Interval DiskCovering.Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanFine Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
open Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot B17Unit22.OrdinaryFoot
open scoped Classical

theorem funded {t:Leaf} {a b:Point} (P:Domain t a b) (j:Bool) (diam:sqDist a b≤4)
    (ab:0<cross a b) (fr:j=false→Frame a b) (r:Fin 4):
    dead t j=false ∧ (credit t j r:ℝ)≤(unit:ℝ)*
      ((if left r then corner a b (0,0) else 0)+(if right r then corner b (0,0) a else 0))/5:=by
  let x:=Geometry.Basic.SignedAngle.value a b
  let u:=corner a b (0,0);let v:=corner b (0,0) a
  have rawa : x=Geometry.Basic.VectorAngle.angle a b:=by simp [x,Geometry.Basic.SignedAngle.value,ab.le]
  have rawb : x=Geometry.Basic.VectorAngle.angle b a:=rawa.trans (Geometry.Basic.VectorAngle.angle_symm a b)
  have rightEq:v=corner b a (0,0):=Geometry.Basic.VectorAngle.angle_symm _ _
  have non:0≤u ∧ 0≤v:=⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1⟩
  have ns:=Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos ab
  have sep:a≠b:=by
    rintro rfl;have zero:cross a a=0:=by dsimp [cross];ring
    exact (ne_of_gt ab) zero
  have body:=boxes P
  obtain ⟨sin,cos⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.phase_encloses P
  change Contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.sineBox t) (Real.sin x) at sin
  change Contains (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.cosBox t) (Real.cos x) at cos
  have positive (u v : Point) (h : u≠v) : 0<length (vsub u v) := by
    apply Real.sqrt_pos.mpr
    change 0<sqDist u v
    exact sqDist_pos h
  have g₀:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.direction P.left P.right (rawa ▸ sin) (rawa ▸ cos) ns.1 (positive b a sep.symm)
  have g₁:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.direction P.right P.left (rawb ▸ sin) (rawb ▸ cos) ns.2 (positive a b sep)
  rw [←rightEq] at g₁
  have full (ordinary:j=false):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.impossible t t.A=false ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.impossible t t.B=false ∧ normalBad t=false ∧
      Real.pi*((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.normIndex t t.A:ℝ)/512)≤u ∧ Real.pi*((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.normIndex t t.B:ℝ)/512)≤v:=by
    let F:=fr ordinary
    have left:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.normal_angle (t:=t) (A:=t.A) (Geometry.Basic.VectorAngle.angle_mem_Icc (vsub b a) (vsub (0,0) a)) (fun p=>
      DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.altitude P F ab _ u _ _ P.left (length_nonneg _) (fun _ _ l _=>l) rfl p)
    have right:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.normal_angle (t:=t) (A:=t.B) (Geometry.Basic.VectorAngle.angle_mem_Icc (vsub (0,0) b) (vsub a b)) (fun p=>
      DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.altitude P F ab _ v _ _ P.right (length_nonneg _) (fun _ _ _ h=>by simpa only [rightEq] using h) rfl p)
    refine ⟨left.1,right.1,?_,left.2,right.2⟩
    apply Bool.eq_false_iff.mpr;intro bad
    obtain ⟨sp,inv⟩:=of_decide_eq_true bad
    have law:=frame_test F rfl (show (0:ℝ)≤dLow t by dsimp [dLow];exact_mod_cast le_max_left (0:ℚ) _)
      body.distLo body.wedge body.gram (show (slack t:ℝ)=(q:ℝ)^2-1-(gramHi t:ℝ) by dsimp [slack];push_cast;rfl)
      (show (0:ℝ)<slack t by exact_mod_cast sp)
    exact (not_lt_of_ge law) (by exact_mod_cast inv)
  have di:¬4<dLow t:=by exact_mod_cast not_lt_of_ge (body.distLo.trans diam)
  have indices:Real.pi*((indexFor t t.A t.B j:ℝ)/512)≤u ∧ Real.pi*((indexFor t t.B t.A j:ℝ)/512)≤v:=by
    cases hj:j with
    | true=>simpa [indexFor] using And.intro g₀ g₁
    | false=>
      obtain ⟨_,_,_,l,h⟩:=full hj
      have combine (s t:Nat) (z:ℝ) (a:Real.pi*((s:ℝ)/512)≤z)
          (b:Real.pi*((t:ℝ)/512)≤z):Real.pi*((max s t:Nat):ℝ)/512≤z:=by
        rcases le_total s t with h|h
        · rw [max_eq_right h];linarith only [b]
        · rw [max_eq_left h];linarith only [a]
      constructor
      · simpa [indexFor,mul_div_assoc] using combine _ _ u g₀ l
      · simpa [indexFor,mul_div_assoc] using combine _ _ v g₁ h
  constructor
  · cases h:j with
    | true=>simp [dead,di]
    | false=>obtain ⟨l,p,b,_,_⟩:=full h;simp [dead,di,l,p,b]
  have unitP:(0:ℝ)≤unit:=by norm_num [unit]
  have money (k:Nat) {z:ℝ} (pay:Real.pi*((k:ℝ)/512)≤z):
      (⌊(unit:ℚ)*piBounds.lo*((k:ℚ)/512)/5⌋:ℝ)≤(unit:ℝ)*z/5:=by
    have f:(⌊(unit:ℚ)*piBounds.lo*((k:ℚ)/512)/5⌋:ℝ)≤(unit:ℝ)*(piBounds.lo:ℝ)*((k:ℝ)/512)/5:=by
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le ((unit:ℚ)*piBounds.lo*((k:ℚ)/512)/5))
    have sold:=(mul_le_mul_of_nonneg_right pi_contains.1 (by positivity:0≤(k:ℝ)/512)).trans pay
    nlinarith only [f,mul_le_mul_of_nonneg_left sold unitP]
  have pay0:=money _ indices.1;have pay1:=money _ indices.2
  have sum:corner (0,0) a b+u+v=Real.pi:=Geometry.Basic.TriangleChordAngles.triangle_angle_sum (by simpa [vsub] using ab.ne')
  have delta:corner (0,0) a b=x:=by rw [rawa];simp [corner,vsub]
  rw [delta] at sum
  have endPos:0≤1-(t.hi:ℝ)/65536:=by
    have h:(t.hi:ℝ)≤12100:=by exact_mod_cast P.hi_le
    linarith only [h]
  have all: (⌊(unit:ℚ)*piBounds.lo*(1-(t.hi:ℚ)/65536)/5⌋:ℝ)≤(unit:ℝ)*(u+v)/5:=by
    have floor:(⌊(unit:ℚ)*piBounds.lo*(1-(t.hi:ℚ)/65536)/5⌋:ℝ)≤(unit:ℝ)*(piBounds.lo:ℝ)*(1-(t.hi:ℝ)/65536)/5:=by
      simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat] using
        (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le ((unit:ℚ)*piBounds.lo*(1-(t.hi:ℚ)/65536)/5))
    have cap: (piBounds.lo:ℝ)*(1-(t.hi:ℝ)/65536)≤u+v:=by
      have p:=mul_le_mul_of_nonneg_right pi_contains.1 endPos
      nlinarith only [p,P.phaseHi,sum]
    nlinarith only [floor,mul_le_mul_of_nonneg_left cap unitP]
  fin_cases r
  · norm_num [credit,left,right]
  · simpa [credit,left,right,u] using pay0
  · simpa [credit,left,right,v] using pay1
  · simpa [credit,left,right,u,v] using all
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
