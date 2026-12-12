module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipBudget
public import DiskCovering.N29.Lower.B17.K10.DeepRimExit
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitTipBudget
meta import DiskCovering.N29.Lower.B17.K10.DeepRimExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalArea Bridge.Classification.SeventeenBridgeCorner
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Exact.Interval Geometry.Circle.HarmonicCapTree
open scoped BigOperators Classical

def tariff (jump bare : Bool) : ℚ :=
  if jump then (if bare then 2414/1000 else 354/100) else (if bare then 997/1000 else 2208/1000)
def root (b : Bounds) := rootLo (1-b.hi^2)
def credit (b : Bounds) := b.lo*(1+root b)
def leaf (j bare : Bool) (b : Bounds) :=
  decide (0≤b.lo ∧ 0≤root b ∧ (root b)^2≤1-b.hi^2) &&
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test 10 (tariff j bare + if bare then credit b else 0) j b
def cells (j bare : Bool) (b : Bounds) : Nat→Bool
  | 0=>leaf j bare b
  | k+1=>leaf j bare b || (cells j bare (leftHalf b) k && cells j bare (rightHalf b) k)

set_option maxRecDepth 20000 in
theorem paid : ∀ j bare,cells j bare ⟨0,1⟩ 18=true := by native_decide

private theorem local_cell {j bare : Bool} {h m x A : ℝ} {b : Bounds}
    (E : Edge j h m x A) (hit : Contains b h) (ok : leaf j bare b=true) :
    10*Real.arctan x-(m^2-h^2)*x/2+(if bare then 0 else A)<tariff j bare := by
  obtain ⟨check,coeff⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨lo,rs,rsq⟩:=of_decide_eq_true check
  cases bare with
  | false=>simpa using (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test_sound E hit coeff)
  | true=>
    have r0 : (0:ℝ)≤root b:=by exact_mod_cast rs
    have top : ((root b:ℝ))^2≤1-(b.hi:ℝ)^2:=by exact_mod_cast rsq
    have both:0≤1-h^2:=by nlinarith only [E.h0,E.h1,sq_nonneg h,mul_nonneg E.h0 (sub_nonneg.mpr E.h1)]
    have low : (root b:ℝ)≤Real.sqrt (1-h^2):=by
      apply (sq_le_sq₀ r0 (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt both]
      linarith only [top,pow_le_pow_left₀ E.h0 hit.2 2]
    have rebate : (credit b:ℝ)≤h*(1+Real.sqrt (1-h^2)):=by
      have l: (0:ℝ)≤b.lo:=by exact_mod_cast lo
      simpa [credit] using (mul_le_mul hit.1 (add_le_add_right low 1) (by positivity : 0≤1+(root b:ℝ)) E.h0)
    let V : Edge j h m x (credit b:ℝ):={E with area:=rebate}
    have value:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test_sound V hit coeff
    simp only [ite_true,Rat.cast_add,Rat.cast_ofNat] at value ⊢
    linarith

theorem cell_bound {j bare : Bool} {h m x A : ℝ} (E : Edge j h m x A) :
    10*Real.arctan x-(m^2-h^2)*x/2+(if bare then 0 else A)<tariff j bare := by
  have sound {b : Bounds} (h0 : Contains b h) (k : Nat) (ok : cells j bare b k=true) :
      10*Real.arctan x-(m^2-h^2)*x/2+(if bare then 0 else A)<tariff j bare := by
    induction k generalizing b with
    | zero => exact local_cell E h0 ok
    | succ n ih =>
      rcases Bool.or_eq_true_iff.mp ok with leaf|bank
      · exact local_cell E h0 leaf
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp bank
        rcases midpoint_cases h0 with left|right
        · exact ih left l
        · exact ih right r
  have hit : Contains ⟨0,1⟩ h := by simpa only [Contains,Rat.cast_zero,Rat.cast_one] using And.intro E.h0 E.h1
  exact sound hit 18 (paid j bare)

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

theorem original_edge (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (i : Slot)
    (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) (bare : Bool) :
    10*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-wedge d (ownerAt D hb i) (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))+
      (if bare then 0 else area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)) < tariff (decide (i∈origins D hb)) bare := by
  obtain ⟨h,m,x,edge,ang,wedge⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.original_edge M coarse cap E T pos i live
  have price:=cell_bound (bare:=bare) edge
  rwa [ang,wedge] at price

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.TipStar
