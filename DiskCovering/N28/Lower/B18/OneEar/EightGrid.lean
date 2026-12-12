module

public import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
public import DiskCovering.N28.Lower.B18.OneEar.EightData
public import DiskCovering.N28.Lower.B18.OneEar.BudgetGrid
public import DiskCovering.N28.Lower.B18.K8.OuterCost
public import DiskCovering.N28.Lower.B17.FourCutPrice
meta import DiskCovering.N28.Lower.B17.OneEar.PathCertificate
meta import DiskCovering.N28.Lower.B18.OneEar.EightData
meta import DiskCovering.N28.Lower.B18.OneEar.BudgetGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Eight
open K8.EightShell.Price (Cell r edgeAt join)
open FourFan.Grid (read num upperA)
open B17.FourCut (Slab Angle sinLo halfLo atAngle above tax)
open Minimality.OwnerEdgeTax (A)
abbrev Group:=Fin 32
def mu : ℚ:=-313/100
def credit (i : Cell):=min 0 (K8.EightShell.Price.H i-mu)
def step (i j : Cell):=edgeAt 12 i j+credit i+credit j
def group (i : Cell) : Group:=⟨i.val/16,by have:=i.isLt; omega⟩
def heights:=read Data.paths
def radMin:=read Data.radii
def endMin:=read Data.ends
attribute [irreducible] heights radMin endMin
def V (n : Nat) (i : Cell):=num heights (n*512+i.val)
def R (a : Group):=num radMin a.val
def W (a : Group):=num endMin a.val
def z (i j : Group) (a : Angle):=4*R i*R j*(halfLo a)^2
def slot (i j : Group) (a : Angle) : Slab:=⟨min 2400 (600*z i j a).floor.toNat,by omega⟩

private theorem step_symmetric (i j : Cell) : step i j = step j i := by
  have w : K8.EightShell.Price.s i j = K8.EightShell.Price.s j i := add_comm _ _
  have d : K8.EightShell.Price.dist i j = K8.EightShell.Price.dist j i := max_comm _ _
  have g : K8.EightShell.Price.g i j = K8.EightShell.Price.g j i := by
    unfold K8.EightShell.Price.g
    rw [w,d]
    ring
  have tag : K8.EightShell.Price.tag i j = K8.EightShell.Price.tag j i := by
    apply Fin.ext
    change min 149 ((50 * K8.EightShell.Price.g i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * K8.EightShell.Price.g j i + 1/2).floor.toNat - 1)
    rw [g]
  unfold step edgeAt
  rw [tag, d, g, w, mul_comm (r i) (r j)]
  ring

private theorem transitionsPassed : B17.OneEar.PathCertificate.checkSymmetric 8 step heights = true :=
  by native_decide

theorem trans (n : Fin 8) (i j : Cell) : V (n.val+1) i≤step i j+V n.val j := by
  simpa only [B17.OneEar.PathCertificate.numerator, V, num] using
    B17.OneEar.PathCertificate.sound_symmetric step_symmetric transitionsPassed n i j

theorem bounds : ∀ i : Cell,V 0 i=0 ∧ 0≤R (group i) ∧ R (group i)≤r i ∧ W (group i)≤V 8 i+credit i :=by native_decide
private def check (i j : Group) (a : Angle) : Prop :=
  4<z i j a ∨ ((slot i j a).val/600:ℚ)≤z i j a ∧
    (95/2)*upperA < W i+W j+R i*R j*sinLo a/2+DiskCovering.N28.Lower.B18.OneEar.Budget.T (slot i j a)+16*mu+(93/4)*(2*(3141592/10^6))-12*above a
private instance (i j : Group) (a : Angle) : Decidable (check i j a) :=by unfold check; infer_instance
private def endCheck (i j : Group) (a : Angle) : Bool :=
  let dist := z i j a
  if 4<dist then true else
    let k := slot i j a
    decide (((k.val/600:ℚ)≤dist) ∧
      (95/2)*upperA < W i+W j+R i*R j*sinLo a/2+DiskCovering.N28.Lower.B18.OneEar.Budget.T k+16*mu+
        (93/4)*(2*(3141592/10^6))-12*above a)

private theorem end_check_iff (i j : Group) (a : Angle) :
    endCheck i j a = true ↔ check i j a := by
  by_cases h : 4<z i j a <;> simp [endCheck, check, h]

private theorem allEndings : ∀ (i j : Group) (a : Angle), endCheck i j a = true := by native_decide

private theorem endings (i : Group) : ∀ j a, check i j a := fun j a =>
  (end_check_iff i j a).mp (allEndings i j a)

theorem path {n : Nat} (hn : n≤8) (s : Nat→Cell) :
    V n (s 0) ≤ ∑ k∈Finset.range n,step (s k) (s (k+1)) :=by
  induction n generalizing s with
  | zero=>simp [(bounds _).1]
  | succ n ih=>
    have h:=trans (⟨n,by omega⟩:Fin 8) (s 0) (s 1)
    have rest:=ih (by omega) (fun k=>s (k+1))
    rw [Finset.sum_range_succ'] 
    exact le_trans h (by linarith only [rest])

noncomputable section
theorem scalar (i j : Cell) (leg : B17.FourCut.Leg) {x m : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (mass : (r i:ℝ)*(r j:ℝ)≤m)
    (chord : 4*m*(Real.sin (x/2))^2≤leg.squared) :
    (95/2)*A < (V 8 i:ℝ)+(V 8 j:ℝ)+credit i+credit j+m*Real.sin x/2+(A-leg.area)+
      16*(mu:ℝ)+(93/4)*(2*Real.pi)-12*x :=by
  let u:=group i
  let v:=group j
  obtain ⟨_,ru,ri,vi⟩:=bounds i
  obtain ⟨_,rv,rj,vj⟩:=bounds j
  have pos : (0:ℝ)≤(R u:ℝ)*(R v:ℝ):=by exact_mod_cast mul_nonneg ru rv
  have mm : (R u:ℝ)*(R v:ℝ)≤m:=(by exact_mod_cast mul_le_mul ri rj rv (ru.trans ri) :
    (R u:ℝ)*(R v:ℝ)≤(r i:ℝ)*(r j:ℝ)).trans mass
  obtain ⟨a,al,ah⟩:=B17.FourCut.choose_angle x0 x1
  obtain ⟨s0,sn,h0,sh⟩:=B17.FourCut.angles a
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
  have leg_bound := DiskCovering.N28.Lower.B18.OneEar.Budget.rebate leg (slot u v a) (baseReal.trans chordLo)
  have snm:=mul_le_mul mm sine (by exact_mod_cast s0) (pos.trans mm)
  have cash := (Rat.cast_lt (K := ℝ)).2 margin
  push_cast at cash
  have up : A≤(upperA:ℝ):=B16.OwnerCaps.Radial.A_hi
  have v₁ : (W u:ℝ)≤(V 8 i:ℝ)+credit i:=by exact_mod_cast vi
  have v₂ : (W v:ℝ)≤(V 8 j:ℝ)+credit j:=by exact_mod_cast vj
  linarith only [cash,leg_bound,snm,v₁,v₂,up,Real.pi_gt_d6,ah]
end
end DiskCovering.N28.Lower.B18.OneEar.Eight
