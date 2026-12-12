module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGeometry
public import DiskCovering.N28.Lower.B18.PortArea

public import DiskCovering.N28.Lower.B18.K8.ShellPrice
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Price
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Minimality.FiveStar Minimality.TwoSideCapacity
open Minimality.OwnerEdgeTax Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Minimality.ThreeFan
open B16.OwnerCaps.Radial (rad)
open scoped Classical BigOperators
noncomputable section

private theorem round_down (z : ℚ) : rounded z≤z :=by
  unfold rounded
  exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)

private theorem cos_down {z : ℚ} (lo : (0:ℝ)≤z) (hi : (z:ℝ)≤1/2) :
    (rounded (cosine z):ℝ)≤Real.cos (z:ℝ) :=by
  apply le_trans ((Rat.cast_le (K := ℝ)).2 (round_down (cosine z)))
  let x:ℝ:=z
  let q:=1-x^2/32
  have pos : 0≤q :=by dsimp [q]; nlinarith only [pow_le_pow_left₀ lo hi 2]
  have q0 : 3/4≤q :=by dsimp [q]; nlinarith only [pow_le_pow_left₀ lo hi 2]
  have bound : q≤Real.cos (x/4) :=by
    have h:=Real.one_sub_sq_div_two_le_cos (x:=x/4)
    dsimp [q]; linarith only [h]
  have mid:=Real.cos_two_mul (x/4)
  rw [show 2*(x/4)=x/2 by ring] at mid
  have half : 2*q^2-1≤Real.cos (x/2) :=by linarith only [pow_le_pow_left₀ pos bound 2,mid]
  have bp : 0≤2*q^2-1 :=by nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(3/4:ℝ)) q0 2]
  have double:=Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at double
  unfold cosine; push_cast
  change 2*(2*q^2-1)^2-1≤_
  linarith only [double,pow_le_pow_left₀ bp half 2]

private theorem mixture {u δ : ℝ} (dh : 0≤δ) (le : δ≤u) (hi : u≤1/2) :
    ∃ weight : ℝ,0≤weight ∧ weight≤1 ∧ δ=weight*u ∧ weight*Real.sin u≤Real.sin δ ∧
      1-Real.cos δ≤weight*(1-Real.cos u) :=by
  by_cases zero : u=0
  · have := le_antisymm (zero ▸ le) dh
    subst δ; exact ⟨0,by norm_num,by norm_num,by simp,by simp,by simp⟩
  have pos : 0<u:=lt_of_le_of_ne (dh.trans le) (Ne.symm zero)
  let v:=δ/u
  have hl : 0≤v:=div_nonneg dh pos.le
  have hh : v≤1:=(div_le_one pos).mpr le
  have vv : v*u=δ :=div_mul_cancel₀ _ zero
  have equal : 1-v+v=1:=by ring
  have hp:=Real.pi_gt_three
  have sn:=strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ)∈Set.Icc 0 Real.pi by constructor <;> linarith)
    (show u∈Set.Icc 0 Real.pi by constructor <;> linarith) (sub_nonneg.mpr hh) hl equal
  have co:=strictConcaveOn_cos_Icc.concaveOn.2
    (show (0:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith)
    (show u∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith) (sub_nonneg.mpr hh) hl equal
  simp only [smul_eq_mul,Real.sin_zero,Real.cos_zero,mul_zero,zero_add,mul_one,vv] at sn co
  exact ⟨v,hl,hh,vv.symm,sn,by linarith only [co]⟩

def edgeBox (p₀ l₁ l₂ h₁ h₂ u : ℚ) (k : B16.OwnerCaps.Radial.Grid.Tangent) : ℚ:=
  let D:=max (h₁-l₂) (h₂-l₁)
  B16.OwnerCaps.Radial.Grid.lowerA-B16.OwnerCaps.Radial.Grid.c k+min (-B16.OwnerCaps.Radial.Grid.b k*D^2)
    (l₁*l₂*rounded (L u)/2-p₀*u-B16.OwnerCaps.Radial.Grid.b k*(D^2+2*h₁*h₂*(1-rounded (cosine u))))

theorem regular_box (p₀ l₁ l₂ h₁ h₂ s : ℚ) (tag : B16.OwnerCaps.Radial.Grid.Tangent)
    {d : Fin 28 → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    (a : Fin C.count) (f : VoronoiFace d) (side : (C.owner a,C.owner (C.next a))∈sides f)
    (ri : (l₁:ℝ)≤rad C a ∧ rad C a≤(h₁:ℝ))
    (rj : (l₂:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(h₂:ℝ))
    (h : delta C a≤(s:ℝ)) (hi : (s:ℝ)≤1/2) (i0 : 0<(l₁:ℝ)) (j0 : 0<(l₂:ℝ)) :
    (edgeBox p₀ l₁ l₂ h₁ h₂ s tag:ℝ)≤ownerCost C a+A-value f-(p₀:ℝ)*delta C a :=by
  let δ:=delta C a
  let u:ℝ:=s
  let m:ℝ:=(l₁:ℝ)*(l₂:ℝ)
  let M:ℝ:=(h₁:ℝ)*(h₂:ℝ)
  let B:ℝ:=B16.OwnerCaps.Radial.Grid.b (tag)
  let Z:ℝ:=(max (h₁-l₂) (h₂-l₁):ℝ)^2
  let cost:ℝ:=B16.OwnerCaps.Radial.Grid.c (tag)
  let k:ℝ:=rounded (L (s))
  let c:ℝ:=rounded (cosine (s))
  have dz : 0≤δ:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) a).le
  have d0 : 0≤u:=dz.trans h
  have b0 : 0≤B := by
    simpa only [Rat.cast_zero] using
      (Rat.cast_le (K := ℝ)).2 (B16.OwnerCaps.Radial.Grid.tangent_ok tag).2.2.1
  have m0 : 0≤m:=mul_nonneg i0.le j0.le
  have M0 : 0≤M:=mul_nonneg ((i0.le.trans ri.1).trans ri.2) ((j0.le.trans rj.1).trans rj.2)
  have low:=mul_le_mul ri.1 rj.1 j0.le (i0.le.trans ri.1)
  have high:=mul_le_mul ri.2 rj.2 (j0.le.trans rj.1) ((i0.le.trans ri.1).trans ri.2)
  have sn : k≤Real.sin u :=((Rat.cast_le (K := ℝ)).2 (round_down (L s))).trans
    (sine_at d0 le_rfl (by linarith only [hi]))
  have cs : c≤Real.cos u:=cos_down d0 hi
  obtain ⟨v,v0,v1,mix,sm,cm⟩:=mixture dz h hi
  have sinD : 0≤Real.sin δ:=Real.sin_nonneg_of_mem_Icc ⟨dz,by linarith only [hi,h,Real.pi_gt_three]⟩
  have gain:=mul_le_mul_of_nonneg_right low sinD
  have gain2:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left sn v0).trans sm) m0
  have tax:=mul_le_mul_of_nonneg_left (cm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cs 1) v0)) M0
  have x1 : (h₁:ℝ)-(l₂:ℝ)≤(max (h₁-l₂) (h₂-l₁):ℝ) :=by exact_mod_cast le_max_left (h₁-l₂) (h₂-l₁)
  have x2 : (h₂:ℝ)-(l₁:ℝ)≤(max (h₁-l₂) (h₂-l₁):ℝ) :=by exact_mod_cast le_max_right (h₁-l₂) (h₂-l₁)
  have diff : |rad C a-rad C (C.next a)|≤(max (h₁-l₂) (h₂-l₁):ℝ) :=
    abs_le.mpr ⟨by linarith only [ri.1,rj.2,x2],by linarith only [ri.2,rj.1,x1]⟩
  have ds:=pow_le_pow_left₀ (abs_nonneg _) diff 2
  rw [sq_abs] at ds
  obtain ⟨phase,ep,eq⟩:=B16.OwnerCaps.Radial.polar_edge hn a
  obtain ⟨cr,leg⟩:=B16.OwnerCaps.Radial.pair_polar ep eq
  obtain ⟨x,y,hz,_,hx,hy,face⟩:=side_data hn side
  have ceiling:=face.le.trans (B16.OwnerCaps.Radial.side_cap (tag) hz hx hy)
  have dc:=Real.cos_two_mul (δ/2)
  rw [show 2*(δ/2)=δ by ring] at dc
  have sinId:=Real.sin_sq_add_cos_sq (δ/2)
  have trig : 2*(Real.sin (δ/2))^2=1-Real.cos δ := by linarith only [dc,sinId]
  have product:=mul_le_mul_of_nonneg_right high (sub_nonneg.mpr (Real.cos_le_one δ))
  change (rad C a - rad C (C.next a))^2 ≤ Z at ds
  change rad C a * rad C (C.next a) * (1 - Real.cos δ) ≤ M * (1 - Real.cos δ) at product
  change _ = (rad C a - rad C (C.next a))^2 +
    4*rad C a*rad C (C.next a)*Real.sin (δ/2)^2 at leg
  have maxGap : sqDist (point (d (C.owner a))) (point (d (C.owner (C.next a))))≤Z+2*M*v*(1-c) :=by
    linear_combination (norm := ring_nf) leg + ds + 2*product + 2*tax + 2*(rad C a*rad C (C.next a))*trig
    exact le_rfl
  have final:=mul_le_mul_of_nonneg_left maxGap b0
  have weighted (x y : ℝ) : min x y≤(1-v)*x+v*y :=by
    have a:=mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr v1)
    have b:=mul_le_mul_of_nonneg_left (min_le_right x y) v0
    linarith only [a,b]
  have comb:=weighted (-B*Z) (m*k/2-(p₀:ℝ)*u-B*(Z+2*M*(1-c)))
  have repr : (edgeBox p₀ l₁ l₂ h₁ h₂ s tag:ℝ)=(B16.OwnerCaps.Radial.Grid.lowerA:ℝ)-cost+
      min (-B*Z) (m*k/2-(p₀:ℝ)*u-B*(Z+2*M*(1-c))) :=by
    unfold edgeBox
    push_cast
    dsimp only [cost,B,Z,m,k,u,M,c]
    ring_nf
  have crossEq:ownerCost C a=rad C a*rad C (C.next a)*Real.sin δ/2:=congrArg (·/2) cr
  have areaLow : (B16.OwnerCaps.Radial.Grid.lowerA:ℝ)≤A:=DiskCovering.N28.Lower.B18.PortArea.lower_area
  rw [repr,crossEq]
  change value f≤cost+B*_ at ceiling
  have pricePhase:=congrArg (fun t : ℝ=>(p₀:ℝ)*t) mix
  linarith only [comb,gain,gain2,final,ceiling,areaLow,pricePhase]

theorem regular_at (p₀ : ℚ) {d : Fin 28 → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    (a : Fin C.count) (f : VoronoiFace d) (side : (C.owner a,C.owner (C.next a))∈sides f)
    (i j : Cell) (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ))
    (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : delta C a≤(s i j:ℝ)) :
    (edgeAt p₀ i j:ℝ)≤ownerCost C a+A-value f-(p₀:ℝ)*delta C a :=by
  have si : (S i:ℝ)<1/4 :=by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).2 (radial i).2.2.2.2.2
  have sj : (S j:ℝ)<1/4 :=by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).2 (radial j).2.2.2.2.2
  exact regular_box p₀ (r i) (r j) (R i) (R j) (s i j) (tag i j) hn a f side ri rj h
    (by unfold s; push_cast; linarith only [si,sj])
    (by
      have h : (3:ℝ)<r i := by exact_mod_cast (radial i).2.2.1
      exact (by norm_num : (0:ℝ)<3).trans h)
    (by
      have h : (3:ℝ)<r j := by exact_mod_cast (radial j).2.2.1
      exact (by norm_num : (0:ℝ)<3).trans h)

theorem regular {d : Fin 28 → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius)
    (a : Fin C.count) (f : VoronoiFace d) (side : (C.owner a,C.owner (C.next a))∈sides f)
    (i j : Cell) (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ))
    (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : delta C a≤(s i j:ℝ)) :
    (E i j:ℝ)≤ownerCost C a+A-value f-12*delta C a :=
  regular_at 12 hn a f side i j ri rj h

end
end DiskCovering.N28.Lower.B18.K8.EightShell.Price
