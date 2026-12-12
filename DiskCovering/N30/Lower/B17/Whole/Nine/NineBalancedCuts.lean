module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
open Root (upperRadius upperRadiusQ)
open NineAnnulus.Chart DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees Classification.UnifiedKernels.HermitianBudget
open scoped Fin.NatCast

def balanced : Digits := [1,1,1,1,1,1,1,1,0]
def length (k : Fin 3) : ℕ := if k=2 then 4 else 2
def span (k : Fin 3) : Fin 9 := (2+k.val:ℕ)
structure Extra where
  price : Price
  multiplier : ℕ
  deriving Inhabited

def leg (k : Fin 3) (i : Fin 9) (p : Extra) : Row 69 :=
  rodRow (center (.inr i)) (center (.inr (i+span k)))
    ((p.multiplier:ℚ)/p.price.grid) ((length k:ℚ)^2)

def check (k : Fin 3) (i : Fin 9) (p : Extra) : Bool :=
  decide (p.price.grid>0 ∧ p.price.grid≤1024 ∧ p.price.rods.size=112 ∧ p.price.diagonal.size=17) &&
    Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor
      (leg k i p :: system (word balanced) p.price) objective

theorem longer (k : Fin 3) (i : Fin 9) (p : Extra) (accepted : check k i p=true) {t : ℝ}
    (pos : 0≤t) (cap : t≤upperRadius) (T : Realized (word balanced) t) :
    (length k:ℝ)^2*t^2<sqDist (T.center (.inr i)) (T.center (.inr (i+span k))) := by
  by_contra! close
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor _ _
    (Bool.and_eq_true_iff.mp accepted).2 (point T) _ (objective_paid T)
  intro row mem
  rcases List.mem_cons.mp mem with rfl|other
  · apply rod_at_radius _ _ _ _ _ _ pos cap (by positivity)
    simpa only [center_at,Rat.cast_pow,Rat.cast_natCast] using close
  · exact physical_rows p.price T pos cap row other

end DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
