module

public import DiskCovering.N30.Lower.B18.K10.Bare.Plain
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.BoundGeometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.ShortCaps K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring
open Ears.B18Actual.TenEarRadius Ears.B18Actual.TenEarBox Ears.B18Actual.TenEarDirected Ears.B18Actual.TenEarVariance Circles.B18Actual.TenBareCircleBounds ShellGeometry.B18Actual.TenShellBoundGeometry

abbrev Band:=Fin 270
def lowRad (j : Band):=1586+2*j.val
def highRad (j : Band):=1588+2*j.val
def radius (j : Band):=unit (highRad j)
def shellCharge (j : Band):=(Circles.B18Actual.TenBareCircleData.plain.map fun (t,w)=>(w:ℚ)/1000000*quote t (lowRad j) (highRad j)).sum
def tripleGain (j : Band) : ℚ:=if highRad j≤2050 then 0.405 else 0.285
def add (j : Band):=let c:=shellCharge j
                     if c+0.198≤tripleGain j then c else max c ((c+0.198)/3)
def box (j : Band) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=
  let u:=min Classification.B17Profile.Switch.SeventeenProfile.q (limit (radius j)+1)
  ⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,u,Classification.B17Profile.Switch.SeventeenProfile.q-1,u,0,0.44⟩
def clipped (j : Band) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : K9.Shell.Ears.TwoEars.Fan.Double.Box:=
  let B:=trimmed false r
  let w:=limit (radius j)
  {B with T:=min B.T (ShellGeometry.B18Actual.TenShellShadow.upper w B.x+ShellGeometry.B18Actual.TenShellShadow.upper w B.y)}
def leaf (j : Band) (B : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  let z:=maxChord false (radius j)
  decide (B.T<B.t ∨ 81/100<gapSq B ∨ z<K9.Shell.Ears.NinePath.Ring.Boundary.near B) ||
    ShellGeometry.B18Actual.TenShellArc.tree (K9.Shell.Ears.NinePath.Ring.Boundary.near B) (min (farSq B) z)
      (1.415-add j-K9.Shell.Ears.NinePath.Ring.Boundary.amount (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate 7.2) B) 18 0 1.571

def tree (j : Band) : Nat→K9.Shell.Ears.TwoEars.Fan.Double.Box→Bool
  | 0,r=>DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.range r && leaf j (clipped j r)
  | n+1,r=>let B:=clipped j r
    DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.range r && (leaf j B || (tree j n (B.children (axis B)).1 && tree j n (B.children (axis B)).2))

noncomputable section
variable {g a c V d x y area : ℝ} (edge : Edge false g a c V d x y) (j : Band)
variable (measured : Measured false (radius j) g d x y area) (var : (x-y)^2≤81/100)
variable (feet : ∃u v : ℝ,Foot x u ∧ Foot y v ∧ g≤u+v+(if false then 0.44 else 0))

include measured feet in
theorem fits (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (atR : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (ok : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.range r=true) :
    K9.Shell.Ears.TwoEars.Fan.Double.Fits (clipped j r) x y g:=by
  have b:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.cut_box feet r atR ok
  have shadow:=measured.gap.trans (add_le_add (ShellGeometry.B18Actual.TenShellShadow.bound atR.1.1) (ShellGeometry.B18Actual.TenShellShadow.bound atR.2.1.1))
  refine ⟨b.1,b.2.1,b.2.2.1,?_⟩
  change g≤((min (trimmed false r).T (_+_):ℚ):ℝ)
  rw [Rat.cast_min,Rat.cast_add]
  exact le_min b.2.2.2 shadow

include edge measured var in
theorem leaf_sound (B : K9.Shell.Ears.TwoEars.Fan.Double.Box) (atB : K9.Shell.Ears.TwoEars.Fan.Double.Fits B x y g) (lx : 0<B.x) (ly : 0<B.y)
    (gl : 0≤B.t) (gu : B.T≤0.566) (ok : leaf j B=true) :
    7.2*g-1.415+(add j:ℝ)≤V-area:=by
  have tight:=tighter edge B atB lx ly gl gu var
  obtain ⟨near,_,wedge⟩:=K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds edge B atB lx ly gl gu
  rcases Bool.or_eq_true_iff.mp ok with no|paid
  · rcases of_decide_eq_true no with invalid|gap|maximal
    · exact ((not_lt_of_ge (atB.2.2.1.trans atB.2.2.2)) (Rat.cast_lt.mpr invalid)).elim
    · exact ((not_lt_of_ge tight.1) (by have h := Rat.cast_lt (K := ℝ).mpr gap; push_cast at h; exact h)).elim
    · exact ((not_lt_of_ge (near.trans measured.chord)) (Rat.cast_lt.mpr maximal)).elim
  · obtain ⟨z,_,_,sq,_⟩:=edge.located
    have d0 : 0≤d:=by linarith only [sq,sq_nonneg z.rod]
    have d1 : d≤1:=by linarith only [sq,pow_le_pow_left₀ z.rod_pos.le z.rod_hi 2]
    have rs:=Real.sq_sqrt d0
    have rt : Real.sqrt d≤1:=(sq_le_sq₀ (Real.sqrt_nonneg d) zero_le_one).mp (by simpa [rs] using d1)
    let t:=Real.arcsin (Real.sqrt d)
    have sin2 : (Real.sin t)^2=d:=by rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg d]) rt,rs]
    have cost:=ShellGeometry.B18Actual.TenShellArc.payment 18 0 1.571 paid (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg d))
      (Real.arcsin_le_pi_div_two _) (by rw [sin2];exact near) (by rw [sin2,Rat.cast_min];exact le_min tight.2 measured.chord)
      (by norm_num) (by simp)
      (by norm_num;linarith only [Real.arcsin_le_pi_div_two (Real.sqrt d),Real.pi_lt_d6])
    have flux:=wedge (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate 7.2)
    have hrs : ((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate 7.2).slope : ℝ) = 7.2 := by norm_num [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate]
    have hrl : ((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate 7.2).last : ℝ) = 0 := by norm_num [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate]
    have hrd : ((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate 7.2).side : ℝ) = 0 := by norm_num [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.rate]
    rw [hrs, hrl, hrd] at flux
    simp only [add_zero, zero_mul, sub_zero] at flux
    dsimp only [Ears.B18Actual.TenEarArcPrice.price] at cost
    push_cast at cost
    norm_num at cost ⊢
    linarith only [cost,flux,measured.apex]

include edge measured var feet in
theorem sound (n : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (atR : K9.Shell.Ears.TwoEars.Fan.Double.Fits r x y g) (ok : tree j n r=true) :
    7.2*g-1.415+(add j:ℝ)≤V-area:=by
  induction n generalizing r with
  | zero=>
    obtain ⟨valid,pay⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨lx,ly,_,_,gl,gu⟩:=of_decide_eq_true valid
    exact leaf_sound edge j measured var _ (fits j measured feet r atR valid) lx ly gl
      ((min_le_left _ _).trans ((min_le_left _ _).trans gu)) pay
  | succ n ih=>
    obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ok
    have b:=fits j measured feet r atR valid
    rcases Bool.or_eq_true_iff.mp rest with pay|kids
    · obtain ⟨lx,ly,_,_,gl,gu⟩:=of_decide_eq_true valid
      exact leaf_sound edge j measured var _ b lx ly gl ((min_le_left _ _).trans ((min_le_left _ _).trans gu)) pay
    · obtain ⟨l,h⟩:=Bool.and_eq_true_iff.mp kids
      rcases K9.Shell.Ears.TwoEars.Fan.Double.choose_half (clipped j r) (axis (clipped j r)) b with lo|hi
      · exact ih _ lo l
      · exact ih _ hi h

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareShell
