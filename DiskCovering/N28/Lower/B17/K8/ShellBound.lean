module

public import DiskCovering.N28.Lower.B18.K8.ShellPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightShellBound
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount B18.EightShell B18.K8.EightShell.Price
open scoped Classical BigOperators
def threshold (p h : ℚ) (t : Box):=2*(h+p*hi t)/sn t
def test (p h : ℚ) (i : Cell) (t : Box) : Prop:=
  (w i)^2*(1-cs t)>2 ∨ h+p*hi t≤0 ∨
    (1+threshold p h t*cs t≤(w i)^2 ∧ threshold p h t≤1+(w i)^2*cs t ∧
      ((w i)^2-1+threshold p h t)^2>2*(w i)^2*threshold p h t*(1+cs t))
instance (p h : ℚ) (i : Cell) (t : Box):Decidable (test p h i t):=by unfold test; infer_instance
noncomputable section

private theorem scalar (p h : ℚ) (pp : 0≤p) (i : Cell) (t : Box) {W m θ : ℝ}
    (test : test p h i t) (mw : (w i:ℝ)^2≤W) (m0 : 0<m) (lo : (left t:ℝ)≤θ) (hiT : θ≤(right t:ℝ))
    (maxT : θ≤17/20) (raw : (W-1+m)^2≤2*W*m*(1+Real.cos θ)) :
    (h:ℝ)≤m*Real.sin θ/2-(p:ℝ)*θ := by
  obtain ⟨s0,c0,c1,top,_,_,_⟩:=angles t
  obtain ⟨si,co⟩:=box_cos t lo maxT
  have sp : (0:ℝ)<(sn t:ℝ) := by exact_mod_cast s0
  have cP : (0:ℝ)≤(cs t:ℝ) := by exact_mod_cast c0
  have cU : (cs t:ℝ)≤1 := by exact_mod_cast c1
  have th : θ≤(hi t:ℝ) :=hiT.trans (by exact_mod_cast top)
  have priceTime:=mul_le_mul_of_nonneg_left th (by exact_mod_cast pp : (0:ℝ)≤(p:ℝ))
  let a:ℝ:=(w i:ℝ)^2
  let c:ℝ:=cs t
  have wp : 0≤W := (sq_nonneg _).trans mw
  have leanRaw : (W-1+m)^2≤2*W*m*(1+c) :=raw.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right co 1) (mul_nonneg (by linarith) m0.le))
  have paid:=mul_le_mul_of_nonneg_left si m0.le
  rcases test with empty|free|⟨rad,mon,strict⟩
  · have e : 2 < a * (1 - c) := by
      change (2 : ℝ) < (w i : ℝ)^2 * (1 - (cs t : ℝ))
      exact_mod_cast empty
    have r:=mul_le_mul_of_nonneg_right mw (sub_nonneg.mpr cU)
    have g : W*(1-c)≤2 :=by
      apply (mul_le_mul_iff_right₀ m0).mp
      nlinarith only [leanRaw,sq_nonneg (m-(W-1))]
    exact False.elim (by linarith only [e,r,g])
  · have e : (h:ℝ)+(p:ℝ)*(hi t:ℝ)≤0 :=by exact_mod_cast free
    linarith only [e,priceTime,mul_nonneg m0.le (sp.le.trans si)]
  · let k:ℝ:=threshold p h t
    have a1 : 1 + k*c ≤ a := by
      change (1 : ℝ) + (threshold p h t : ℝ) * (cs t : ℝ) ≤ (w i : ℝ)^2
      exact_mod_cast rad
    have a2 : k ≤ 1 + a*c := by
      change (threshold p h t : ℝ) ≤ 1 + (w i : ℝ)^2 * (cs t : ℝ)
      exact_mod_cast mon
    have eq : 2*a*k*(1+c) < (a-1+k)^2 := by
      change 2 * (w i : ℝ)^2 * (threshold p h t : ℝ) * (1 + (cs t : ℝ)) <
        ((w i : ℝ)^2 - 1 + (threshold p h t : ℝ))^2
      exact_mod_cast strict
    have km : k≤m := by
      by_contra! small
      have mc:=mul_le_mul_of_nonneg_right small.le cP
      have R:=mul_nonneg (sub_nonneg.mpr mw) (by linarith only [mw,a1,mc] : 0≤W+a-2-2*m*c)
      have M:=mul_nonneg (sub_nonneg.mpr small.le) (by linarith only [small.le,a2] : 0≤2+2*a*c-m-k)
      nlinarith only [leanRaw,R,M,eq]
    have product : (sn t:ℝ)*k=2*((h:ℝ)+(p:ℝ)*(hi t:ℝ)) :=by
      dsimp [k,threshold]; push_cast; field_simp [sp.ne']
    have kpay:=mul_le_mul_of_nonneg_left km sp.le
    linarith only [product,kpay,paid,priceTime,mul_comm (sn t:ℝ) m]

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem actual (p₀ : ℚ) (fee : Cell → ℚ) (pPos : 0≤p₀) (all : ∀ i t,test p₀ (fee i) i t) (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (j : Fin A.rim.size) (i : Cell) (rho : (r i:ℝ)*upperRadius≤length (d (C.owner (A.supportOwner j)))) :
    (fee i:ℝ)≤cross (shellPoint A j) (shellPoint A (finRotate _ j))/(2*upperRadius^2)-(p₀:ℝ)*angle A j := by
  let p:=shellPoint A j
  let q:=shellPoint A (finRotate _ j)
  let W:=length (A.rim.outsideFace j).witness
  let θ:=angle A j
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have d0 : (0:ℝ)≤(w i:ℝ) := by
    have t : (3:ℝ)<(r i:ℝ) := by exact_mod_cast (radial i).2.2.1
    unfold w; push_cast; linarith
  obtain ⟨lower,main⟩:=original_support A hn j
  change (W^2-upperRadius^2+length p*length q)^2≤2*W^2*(length p*length q)*(1+Real.cos θ) at main
  obtain ⟨x0,x1⟩:=angle_range A h8 hu hn j
  obtain ⟨t,one,two⟩:=at_box x0.le x1.le
  have far : (w i:ℝ)≤W/upperRadius :=by
    apply (le_div_iff₀ U).mpr
    unfold w; push_cast
    linarith only [rho,lower]
  have bound:=(scalar p₀ (fee i) pPos i t (W:=(W/upperRadius)^2) (m:=length p*length q/upperRadius^2) (θ:=θ)
    (all i t) (pow_le_pow_left₀ d0 far 2)
    (div_pos (mul_pos (shell_pos A hn _) (shell_pos A hn _)) (sq_pos_of_pos U))
    one two x1.le (by
      field_simp [U.ne']; nlinarith only [main]))
  have eq:=Geometry.Basic.SignedAngle.cross_value p q
  change (fee i:ℝ)≤cross p q/(2*upperRadius^2)-(p₀:ℝ)*θ
  rw [eq, show Geometry.Basic.SignedAngle.value p q = θ from rfl]
  calc
    _ ≤ length p*length q/upperRadius^2*Real.sin θ/2 - (p₀ : ℝ)*θ := bound
    _ = _ := by ring

end
end DiskCovering.N28.Lower.B17.K8.EightShellBound
