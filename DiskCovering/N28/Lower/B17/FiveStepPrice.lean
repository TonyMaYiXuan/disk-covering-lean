module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.B17.FanSpan
meta import DiskCovering.N28.Lower.B17.FanSpan

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FiveStepPrice
open Root (upperRadius)
open Geometry.Basic (length)
open B16.OwnerCaps.Radial B16.OwnerCaps.Radial.Grid DiskCovering.N28.Lower.B17.FanSpan Classification.OwnerJensen
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Minimality.FiveStar
open Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open scoped BigOperators Classical
noncomputable section

def fee : ℚ := 89/20
def mass : ℚ := (343/100)^2
def chord5 (a : Angle) := 4*mass*(halfLo a)^2
def left5 (a : Angle) := mass*sinLo a/2+18*(2*(3141592/10^6)-T a)-12*fee-32*upperA

theorem ordinary_data : ∀ i j : Cell,
    let s := ang i + ang j;
    -fee≤r i*r j*(s-s^3/6)/2-18*s := by native_decide

def admissible (a : Angle) :=
    16<chord5 a ∨ (0<left5 a ∧ ((chord5 a≤8 ∧ 2<left5 a) ∨
      (8<chord5 a ∧ chord5 a*(16-chord5 a)<16*(left5 a)^2)))
instance (a : Angle) : Decidable (admissible a) := by unfold admissible; infer_instance

theorem all_slices : ∀ a : Angle,admissible a := by native_decide

private theorem cost {x p : ℝ} (i j : Cell) (pos : 0≤x) (cap : x≤(ang i:ℝ)+(ang j:ℝ))
    (prod : (r i:ℝ)*(r j:ℝ)≤p) :
    18*x-(fee:ℝ)≤p*Real.sin x/2 := by
  let s:ℝ:=(ang i:ℝ)+(ang j:ℝ)
  let v:ℝ:=(r i:ℝ)*(r j:ℝ)
  have ri : 0<(r i:ℝ) := by exact_mod_cast (radii_ok i).1
  have rj : 0<(r j:ℝ) := by exact_mod_cast (radii_ok j).1
  have ri5 : (r i:ℝ)<5 := by exact_mod_cast ((radii_ok i).2.1.trans_lt (radii_ok i).2.2.1)
  have rj5 : (r j:ℝ)<5 := by exact_mod_cast ((radii_ok j).2.1.trans_lt (radii_ok j).2.2.1)
  have v0:0≤v:=(mul_pos ri rj).le
  have v25:v≤25:=by dsimp [v]; nlinarith only [mul_le_mul ri5.le rj5.le rj.le (by norm_num: (0:ℝ)≤5)]
  have angle (k : Cell) : (ang k:ℝ) < 1/4 := by
    have h := (Rat.cast_lt (K := ℝ)).2 (radii_ok k).2.2.2.2
    push_cast at h
    exact h
  have ai := angle i
  have aj := angle j
  have sin0:=Real.sin_nonneg_of_mem_Icc ⟨pos,by linarith only [cap,ai,aj,Real.pi_gt_three]⟩
  have actual : v*(x-x^3/6)≤p*Real.sin x :=
    (mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube pos) v0).trans (mul_le_mul_of_nonneg_right prod sin0)
  have recorded : -(fee:ℝ)≤v*(s-s^3/6)/2-18*s := by
    have h := (Rat.cast_le (K := ℝ)).2 (ordinary_data i j)
    push_cast at h
    exact h
  have decline:=mul_le_mul_of_nonpos_left cap (show v/2-18≤0 by linarith only [v25])
  have cube:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos cap 3) v0
  nlinarith only [recorded,actual,decline,cube]

variable {d : Fin 28 → Point} {C : BoundaryCycle d}

theorem edge (hn : NormalizedCover d upperRadius) (i : Fin C.count) :
    18*delta C i-(fee:ℝ)≤ownerCost C i := by
  obtain ⟨j,hj,_,aj⟩:=cell_for C hn i
  obtain ⟨k,hk,_,ak⟩:=cell_for C hn (C.next i)
  have r0 : 0≤(r k:ℝ) := by exact_mod_cast (radii_ok k).1.le
  have p:=mul_le_mul hj hk r0 (show 0≤length (d (C.owner i))/upperRadius from (by norm_num : (0:ℝ)≤343/100).trans (posrad hn i))
  have h:=cost j k (DiskCovering.N28.Lower.B17.FanSpan.gap hn i).1 ((footprint_edge hn i).trans (add_le_add aj ak)) p
  obtain ⟨_,left,right⟩:=polar_edge hn i
  have eq:=(pair_polar left right).1
  simpa only [ownerCost,eq,B16.OwnerCaps.Radial.rad] using h

theorem lens_price {x M Z sag : ℝ} (x0 : 0≤x) (x1 : x≤5/4) (pm : (mass:ℝ)≤M)
    (ch : 4*M*(Real.sin (x/2))^2≤Z) (zh : Z≤16) (sagSq : 16*sag^2≤Z*(16-Z)) :
    32*A<18*(2*Real.pi-x)-12*(fee:ℝ)+M*Real.sin x/2-sag := by
  obtain ⟨a,lo,hi⟩:=slice x x0 x1
  obtain ⟨s0,su,h0,hu⟩:=sine_ok a
  have pp : 0≤(mass:ℝ) := by norm_num [mass]
  have as0 : 0≤(t a:ℝ) := by unfold t; positivity
  have sn:=(show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (t a):ℝ) by exact_mod_cast su).trans
    (Minimality.ThreeFan.sine_at as0 lo x1)
  have hs:=(show (halfLo a:ℝ)≤(Minimality.ThreeFan.L (t a/2):ℝ) by exact_mod_cast hu).trans
    (Minimality.ThreeFan.sine_at (by push_cast; linarith only [as0]) (by push_cast; linarith only [lo]) (v:=x/2) (by linarith only [x1]))
  have sh0 : (0:ℝ)≤(halfLo a:ℝ) := by exact_mod_cast h0
  have zlo:(chord5 a:ℝ)≤Z := by
    have h:=mul_le_mul pm (pow_le_pow_left₀ sh0 hs 2) (sq_nonneg _) (pp.trans pm)
    unfold chord5; push_cast; linarith only [h,ch]
  have strict : sag<(left5 a:ℝ) := by
    rcases all_slices a with empty|⟨pos,h|h⟩
    · have hi : (16:ℝ)<(chord5 a:ℝ) := by exact_mod_cast empty
      linarith only [hi,zlo,zh]
    · have mid : (2:ℝ)<(left5 a:ℝ) := by exact_mod_cast h.2
      apply lt_of_le_of_lt _ mid
      by_contra! big
      have h:=mul_pos (sub_pos.mpr big) (by linarith only [big] : 0<sag+2)
      nlinarith only [h,sagSq,sq_nonneg (Z-8)]
    · have hl : (0:ℝ)<(left5 a:ℝ) := by exact_mod_cast pos
      have e : (8:ℝ)<(chord5 a:ℝ) := by exact_mod_cast h.1
      have sep : (chord5 a:ℝ)*(16-(chord5 a:ℝ))<16*(left5 a:ℝ)^2 := by exact_mod_cast h.2
      have mon:=mul_nonneg (sub_nonneg.mpr zlo) (show 0≤Z+(chord5 a:ℝ)-16 by linarith only [e,zlo])
      by_contra! no
      have bad:=pow_le_pow_left₀ hl.le no 2
      nlinarith only [sagSq,mon,sep,bad]
  have gain:=mul_le_mul pm sn (by exact_mod_cast s0) (pp.trans pm)
  have Aup:A≤(upperA:ℝ) := B16.OwnerCaps.Radial.A_hi
  unfold left5 at strict; push_cast at strict
  linarith only [strict,hi,gain,Aup,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B17.FiveStepPrice
