module

public import DiskCovering.N28.Lower.B17.Several.EightData
public import DiskCovering.N28.Lower.B17.Several.EightSupport
meta import DiskCovering.N28.Lower.B17.Several.EightData
meta import DiskCovering.N28.Lower.B17.Several.EightSupport

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Eight

open B18.K8.EightShell.Price (r)
open OneEar.Octagon (OctCell OctAngle V credit mu)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open DiskCovering.N28.Lower.B17.FourCut (Slab sinLo halfLo atAngle above tax)
open Minimality.OwnerEdgeTax (A)
abbrev Group:=Fin 64
def group (i : OctCell):Group:=⟨i.val/8,by have:=i.isLt;omega⟩
def radial:=read DiskCovering.N28.Lower.B17.Several.EightData.radii
def hops:=read DiskCovering.N28.Lower.B17.Several.EightData.paths
def endings:=read DiskCovering.N28.Lower.B17.Several.EightData.endings
attribute [irreducible] radial hops endings
def R (i : Group):=num radial i.val
def bnd (n : Fin 2) (i : Group):=num hops (2*i.val+n.val)
def jumpBnd (n : Fin 2) (i : Group):=num endings (2*i.val+n.val)
def z (i j : Group) (a : OctAngle):=4*R i*R j*(halfLo a)^2
def slot (i j : Group) (a : OctAngle):Slab:=⟨min 2400 (600*z i j a).floor.toNat,by omega⟩
private theorem boxes : ∀ i : OctCell,0≤R (group i) ∧ R (group i)≤r i ∧
  ∀ n : Fin 2,bnd n (group i)≤OneEar.Octagon.V (6+n.val) i+credit i :=by native_decide
def eligible (i j : Group) (a : OctAngle) : Prop :=
  4<z i j a ∨ ((slot i j a).val/600:ℚ)≤z i j a ∧
    ∀ n : Fin 2,jumpBnd n i≤bnd n j+R i*R j*sinLo a/2+B18.OneEar.Budget.T (slot i j a)-24*above a
instance (i j : Group) (a : OctAngle) : Decidable (eligible i j a):=by unfold eligible;infer_instance
private def scanRow (i j : Group) (a : OctAngle) : Bool :=
  let d := z i j a
  if 4 < d then true else
    let k := slot i j a
    let fee := R i*R j*sinLo a/2+B18.OneEar.Budget.T k-24*above a
    decide (((k.val/600:ℚ)≤d) ∧
      ∀ n : Fin 2, jumpBnd n i≤bnd n j+fee)

private theorem scan_row_iff (i j : Group) (a : OctAngle) :
    scanRow i j a = true ↔ eligible i j a := by
  by_cases h : 4 < z i j a
  · simp [scanRow, eligible, h]
  · simp [scanRow, eligible, h, sub_eq_add_neg, add_assoc]

private theorem allRows : ∀ (i j : Group) (a : OctAngle), scanRow i j a = true := by native_decide

private theorem rows (i : Group) : ∀ j a, eligible i j a := fun j a =>
  (scan_row_iff i j a).mp (allRows i j a)
theorem total : ∀ i : OctCell,(241/5)*upperA<jumpBnd 0 (group i)+jumpBnd 1 (group i)+2*credit i+16*mu+(471/10)*(2*(3141592/10^6)) :=by native_decide
noncomputable section
theorem scalar (n : Fin 2) (i j : OctCell) (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) {x m : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (mass : (r i:ℝ)*(r j:ℝ)≤m)
    (chord : 4*m*(Real.sin (x/2))^2≤leg.squared) :
    (jumpBnd n (group i):ℝ)≤(OneEar.Octagon.V (6+n.val) j:ℝ)+credit j+m*Real.sin x/2+(A-leg.area)-24*x :=by
  let u:=group i
  let v:=group j
  obtain ⟨ru,ri,_⟩:=boxes i
  obtain ⟨rv,rj,vj⟩:=boxes j
  have pos : (0:ℝ)≤(R u:ℝ)*(R v:ℝ):=by exact_mod_cast mul_nonneg ru rv
  have mm : (R u:ℝ)*(R v:ℝ)≤m:=(by exact_mod_cast mul_le_mul ri rj rv (ru.trans ri) :
    (R u:ℝ)*(R v:ℝ)≤(r i:ℝ)*(r j:ℝ)).trans mass
  obtain ⟨a,al,ah⟩:=DiskCovering.N28.Lower.B17.FourCut.choose_angle x0 x1
  obtain ⟨s0,sn,h0,sh⟩:=DiskCovering.N28.Lower.B17.FourCut.angles a
  have a0:(0:ℝ)≤atAngle a:=by unfold atAngle; positivity
  have sine:=(show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (atAngle a):ℝ) by exact_mod_cast sn).trans
    (Minimality.ThreeFan.sine_at a0 al x1)
  have half : (halfLo a : ℝ) ≤ Real.sin (x/2) := by
    apply ((Rat.cast_le (K := ℝ)).2 sh).trans
    apply Minimality.ThreeFan.sine_at (a := atAngle a / 2)
    · push_cast
      linarith only [a0]
    · push_cast
      linarith only [al]
    · linarith only [x1]
  have chordLo : (z u v a:ℝ)≤leg.squared :=by
    have h:=mul_le_mul mm (pow_le_pow_left₀ (by exact_mod_cast h0) half 2) (sq_nonneg _) (pos.trans mm)
    unfold z; push_cast; nlinarith only [chord,h]
  rcases rows u v a with impossible|⟨base,margin⟩
  · have t:(4:ℝ)<(z u v a:ℝ):=by exact_mod_cast impossible
    have cap : leg.squared ≤ 4 := leg.cap
    exact ((t.trans_le chordLo).not_ge cap).elim
  have leg_bound:=B18.OneEar.Budget.rebate leg (slot u v a)
    ((show ((slot u v a).val:ℝ)/600≤(z u v a:ℝ) by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 base).trans chordLo)
  have snm:=mul_le_mul mm sine (by exact_mod_cast s0) (pos.trans mm)
  have cash : (jumpBnd n u:ℝ)≤(bnd n v:ℝ)+(R u:ℝ)*R v*sinLo a/2+B18.OneEar.Budget.T (slot u v a)-24*(above a:ℝ):=by exact_mod_cast margin n
  have last : (bnd n v:ℝ)≤(OneEar.Octagon.V (6+n.val) j:ℝ)+credit j:=by exact_mod_cast vj n
  nlinarith only [cash,leg_bound,snm,last,ah]
end
end DiskCovering.N28.Lower.B17.Several.Eight
