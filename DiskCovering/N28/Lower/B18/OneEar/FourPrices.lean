module

public import DiskCovering.N28.Lower.B18.OneEar.SubfanLedger
meta import DiskCovering.N28.Lower.B18.OneEar.SubfanLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.FourPrices
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open B17.FourCut (Angle Slab sinLo halfLo above atAngle Leg)
open FourFan.Grid (upperA)
open DiskCovering.N28.Lower.B18.FourFan (rad posrad)
open scoped Classical BigOperators

def mass : ℚ := (343/100)^2
def z (a : Angle):=4*mass*(halfLo a)^2
def earn (a : Angle):=mass*sinLo a/2-FourFan.Grid.P*above a
def slot (a : Angle) : Slab:=⟨min 2400 (600*z a).floor.toNat,by omega⟩
def left (a : Angle):=earn a+578/100

private def checked (a : Angle) : Prop :=
  (4<z a ∨ ((slot a).val/600:ℚ)≤z a ∧ -(161/100:ℚ)≤earn a+DiskCovering.N28.Lower.B18.OneEar.Budget.T (slot a)) ∧
  (16<z a ∨ 0<left a ∧ (2<left a ∨ 8<z a ∧ z a*(16-z a)<16*(left a)^2))
private instance (a : Angle) : Decidable (checked a):=by unfold checked; infer_instance
private theorem boxes : ∀ a,checked a:=by native_decide

private theorem edgeChunk (a : Fin 64) : ∀ b (j : K8.EightShell.Price.Cell),
    -(474/1000:ℚ)≤K8.EightShell.Price.edgeAt FourFan.Grid.P (K8.EightShell.Price.join a b) j:=by revert a; native_decide
theorem edge (i j : K8.EightShell.Price.Cell) : -(474/1000:ℚ)≤K8.EightShell.Price.edgeAt FourFan.Grid.P i j :=by
  let a:Fin 64:=⟨i.val/8,by have:=i.isLt; omega⟩
  let b:Fin 8:=⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  exact (show K8.EightShell.Price.join a b=i from Fin.ext (by dsimp [K8.EightShell.Price.join,a,b]; omega)) ▸ edgeChunk a b j

noncomputable section
private theorem lower_bounds {x m q : ℝ} (x0 : 0≤x) (x1 : x≤5/4) (mm : (mass:ℝ)≤m)
    (ch : 4*m*(Real.sin (x/2))^2≤q) : ∃ a : Angle,(z a:ℝ)≤q ∧ (earn a:ℝ)≤m*Real.sin x/2-(FourFan.Grid.P:ℝ)*x :=by
  obtain ⟨a,al,ah⟩:=B17.FourCut.choose_angle x0 x1
  obtain ⟨s0,sn,h0,sh⟩:=B17.FourCut.angles a
  have a0:(0:ℝ)≤atAngle a:=by unfold atAngle; positivity
  have sine:=(show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (atAngle a):ℝ) by exact_mod_cast sn).trans
    (Minimality.ThreeFan.sine_at a0 al x1)
  have half:=(show (halfLo a:ℝ)≤(Minimality.ThreeFan.L (atAngle a/2):ℝ) by exact_mod_cast sh).trans
    (Minimality.ThreeFan.sine_at (v := x / 2)
      (by push_cast; linarith only [a0]) (by push_cast; linarith only [al]) (by linarith only [x1]))
  have pos:(0:ℝ)≤mass:=by norm_num [mass]
  have width:=mul_le_mul mm (pow_le_pow_left₀ (by exact_mod_cast h0) half 2) (sq_nonneg _) (pos.trans mm)
  have gain:=mul_le_mul mm sine (by exact_mod_cast s0) (pos.trans mm)
  refine ⟨a,?_,?_⟩
  · unfold z; push_cast; linarith only [width,ch]
  · unfold earn
    push_cast
    norm_num [FourFan.Grid.P]
    linarith only [gain,ah]

theorem seam {x m : ℝ} (leg : Leg) (x0 : 0≤x) (x1 : x≤5/4) (mm : (mass:ℝ)≤m)
    (ch : 4*m*(Real.sin (x/2))^2≤leg.squared) :
    -(161/100:ℝ)≤m*Real.sin x/2+A-leg.area-(FourFan.Grid.P:ℝ)*x :=by
  obtain ⟨a,zl,el⟩:=lower_bounds x0 x1 mm ch
  rcases (boxes a).1 with no|⟨base,bill⟩
  · have H:(4:ℝ)<z a:=by exact_mod_cast no
    linarith only [leg.cap,zl,H]
  have below : ((slot a).val : ℝ)/600 ≤ (z a:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 base
  have pay:=DiskCovering.N28.Lower.B18.OneEar.Budget.rebate leg (slot a) (below.trans zl)
  have H : -(161/100:ℝ) ≤ (earn a:ℝ)+DiskCovering.N28.Lower.B18.OneEar.Budget.T (slot a) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 bill
  linarith only [el,pay,H]

theorem fan {x m q sag : ℝ} (x0 : 0≤x) (x1 : x≤5/4) (mm : (mass:ℝ)≤m)
    (ch : 4*m*(Real.sin (x/2))^2≤q) (cap : q≤16) (lens : 16*sag^2≤q*(16-q)) :
    -(578/100:ℝ)<m*Real.sin x/2-sag-(FourFan.Grid.P:ℝ)*x :=by
  obtain ⟨a,zl,el⟩:=lower_bounds x0 x1 mm ch
  rcases (boxes a).2 with no|⟨pos,simple|⟨large,k⟩⟩
  · have H:(16:ℝ)<z a:=by exact_mod_cast no
    linarith only [H,zl,cap]
  · have H:(2:ℝ)<left a:=by exact_mod_cast simple
    have s:sag≤2:=by
      by_contra! big
      have strict:=mul_pos (sub_pos.mpr big) (show 0<sag+2 by linarith only [big])
      nlinarith only [strict,lens,sq_nonneg (q-8)]
    unfold left at H; push_cast at H; linarith only [s,el,H]
  · have h0:(0:ℝ)<left a:=by exact_mod_cast pos
    have hi:(8:ℝ)<z a:=by exact_mod_cast large
    have hs:(z a:ℝ)*(16-z a)<16*(left a:ℝ)^2:=by exact_mod_cast k
    have mon:=mul_nonneg (sub_nonneg.mpr zl) (show 0≤q+(z a:ℝ)-16 by linarith only [hi,zl])
    have s:sag<(left a:ℝ):=by by_contra! bad; nlinarith only [lens,hs,mon,pow_le_pow_left₀ h0.le bad 2]
    unfold left at s; push_cast at s; linarith only [s,el]

theorem incompatible {regular cut cap angles : ℝ}
    (ordinary : -12*(474/1000:ℝ)≤regular)
    (seam : -(161/100:ℝ)≤cut) (fan : -(578/100:ℝ)<cap)
    (turns : angles=2*Real.pi) : 31*A<regular+cut+cap+(FourFan.Grid.P:ℝ)*angles :=by
  have area:=B16.OwnerCaps.Radial.A_hi
  norm_num [FourFan.Grid.P,upperA] at area ⊢
  rw [turns]
  linarith only [ordinary,seam,fan,Real.pi_gt_d6,area]
end
end DiskCovering.N28.Lower.B18.OneEar.FourPrices
