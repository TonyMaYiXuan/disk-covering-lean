module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.B17.OneEar.Octagon.Data
public import DiskCovering.N28.Lower.B17.K8.Joint
public import DiskCovering.N28.Lower.B18.OneEar.BudgetGrid
public import DiskCovering.N28.Lower.B18.K8.OuterCost
public import DiskCovering.N28.Lower.B17.FourCutPrice
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B17.OneEar.Octagon.Data
meta import DiskCovering.N28.Lower.B17.K8.Joint
meta import DiskCovering.N28.Lower.B18.OneEar.BudgetGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Octagon

open B18.K8.EightShell.Price (edgeAt join)
open B16.OwnerCaps.Radial.Grid (read num upperA)
open DiskCovering.N28.Lower.B17.FourCut (Slab sinLo halfLo atAngle above tax)
open Minimality.OwnerEdgeTax (A)
abbrev OctCell:=B18.K8.EightShell.Price.Cell
abbrev OctAngle:=DiskCovering.N28.Lower.B17.FourCut.Angle
abbrev Group:=Fin 32
def mu : ℚ:=-141/20
def credit (i : OctCell):=min 0 (K8.EightJoint.H i-mu)
def step (i j : OctCell):=edgeAt 24 i j+credit i+credit j
def group (i : OctCell) : Group:=⟨i.val/16,by have:=i.isLt; omega⟩
def heights:=read Data.paths
def radMin:=read Data.radii
def leftMin:=read Data.leftEnds
def endMin:=read Data.ends
attribute [irreducible] heights radMin endMin leftMin
def V (n : Nat) (i : OctCell):=num heights (n*512+i.val)
def R (a : Group):=num radMin a.val
def W7 (a : Group):=num leftMin a.val
def W (a : Group):=num endMin a.val
def z (i j : Group) (a : OctAngle):=4*R i*R j*(halfLo a)^2
def slot (i j : Group) (a : OctAngle) : Slab:=⟨min 2400 (600*z i j a).floor.toNat,by omega⟩

private theorem transitionsPassed : DiskCovering.N28.Lower.B17.OneEar.PathCertificate.check 8 step heights = true :=
  by native_decide

theorem trans (n : Fin 8) (i j : OctCell) : V (n.val+1) i≤step i j+V n.val j := by
  simpa only [DiskCovering.N28.Lower.B17.OneEar.PathCertificate.numerator, V, num] using DiskCovering.N28.Lower.B17.OneEar.PathCertificate.sound transitionsPassed n i j

theorem bounds : ∀ i : OctCell,V 0 i=0 ∧ 0≤R (group i) ∧ R (group i)≤B18.K8.EightShell.Price.r i ∧ W (group i)≤V 8 i+credit i ∧ W7 (group i)≤V 7 i+credit i :=by native_decide
private def check (i j : Group) (a : OctAngle) : Prop :=
  4<z i j a ∨ ((slot i j a).val/600:ℚ)≤z i j a ∧
    (246/5)*upperA < W7 i+W j+R i*R j*sinLo a/2+B18.OneEar.Budget.T (slot i j a)+16*mu+(471/10)*(2*(3141592/10^6))-24*above a
private instance (i j : Group) (a : OctAngle) : Decidable (check i j a) :=by unfold check; infer_instance
private theorem endings (i : Group) : ∀ j a,check i j a :=by revert i; native_decide

theorem path {n : Nat} (hn : n≤8) (s : Nat→OctCell) :
    V n (s 0) ≤ ∑ k∈Finset.range n,step (s k) (s (k+1)) :=by
  induction n generalizing s with
  | zero=>simp [(bounds _).1]
  | succ n ih=>
    have h:=trans (⟨n,by omega⟩:Fin 8) (s 0) (s 1)
    have rest:=ih (by omega) (fun k=>s (k+1))
    rw [Finset.sum_range_succ'] 
    exact le_trans h (by linarith only [rest])

noncomputable section
theorem scalar (i j : OctCell) (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) {x m : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (mass : (B18.K8.EightShell.Price.r i:ℝ)*(B18.K8.EightShell.Price.r j:ℝ)≤m)
    (chord : 4*m*(Real.sin (x/2))^2≤leg.squared) :
    (246/5)*A < (V 7 i:ℝ)+(V 8 j:ℝ)+credit i+credit j+m*Real.sin x/2+(A-leg.area)+
      16*(mu:ℝ)+(471/10)*(2*Real.pi)-24*x :=by
  let u:=group i
  let v:=group j
  obtain ⟨_,ru,ri,vi⟩:=bounds i
  obtain ⟨_,rv,rj,vj⟩:=bounds j
  have pos : (0:ℝ)≤(R u:ℝ)*(R v:ℝ):=by exact_mod_cast mul_nonneg ru rv
  have mm : (R u:ℝ)*(R v:ℝ)≤m:=(by exact_mod_cast mul_le_mul ri rj rv (ru.trans ri) :
    (R u:ℝ)*(R v:ℝ)≤(B18.K8.EightShell.Price.r i:ℝ)*(B18.K8.EightShell.Price.r j:ℝ)).trans mass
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
    unfold z; push_cast; linarith only [chord,h]
  rcases endings u v a with impossible|⟨base,margin⟩
  · have t:(4:ℝ)<(z u v a:ℝ):=by exact_mod_cast impossible
    linarith only [leg.cap,chordLo,t]
  have baseReal := (Rat.cast_le (K := ℝ)).2 base
  push_cast at baseReal
  have leg_bound := B18.OneEar.Budget.rebate leg (slot u v a) (baseReal.trans chordLo)
  have snm:=mul_le_mul mm sine (by exact_mod_cast s0) (pos.trans mm)
  have cash := (Rat.cast_lt (K := ℝ)).2 margin
  push_cast at cash
  have up : A≤(upperA:ℝ):=B16.OwnerCaps.Radial.A_hi
  have v₁ : (W7 u:ℝ)≤(V 7 i:ℝ)+credit i:=by exact_mod_cast vi.2
  have v₂ : (W v:ℝ)≤(V 8 j:ℝ)+credit j:=by exact_mod_cast vj.1
  linarith only [cash,leg_bound,snm,v₁,v₂,up,Real.pi_gt_d6,ah]
end
end DiskCovering.N28.Lower.B17.OneEar.Octagon
