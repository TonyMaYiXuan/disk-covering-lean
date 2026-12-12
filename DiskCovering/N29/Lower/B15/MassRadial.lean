module

public import DiskCovering.N29.Lower.B15.TwoStepBoxAll
public import DiskCovering.N29.Lower.B15.K12.PositiveSupply

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
open Exact.Interval Geometry.Circle.HarmonicCapTree K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive

def rA : ℚ:=28/25
def rB : ℚ:=289/200
def wA : ℚ:=1319/2500
def wB : ℚ:=173/500
def turnPrice : ℚ:=16072/1000
def plainPrice : ℚ:=-(54785/10000)
def pairPrice : ℚ:=-(53998/10000)
noncomputable def supply (s : ℝ) := (wA:ℝ)*arc rA s+(wB:ℝ)*arc rB s
def fee (u : ℕ×ℕ) := wA*rad u.1+wB*rad u.2
def brackets (I : Bounds) (u : ℕ×ℕ) := legCheck I rA u.1 && legCheck I rB u.2

theorem arcs_sound {I : Bounds} {u : ℕ×ℕ} {s : ℝ} (ok : brackets I u=true) (inside : Contains I s) (lo : 0 ≤ s) :
    supply s≤(fee u:ℝ) := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
  have one:=leg_sound a inside lo
  have two:=leg_sound b inside lo
  unfold supply fee wA wB;push_cast;linarith only [one,two]

inductive Tree
| leaf (a b : ℕ)
| branch (l h : Tree)
deriving Inhabited

def radialCheck (goal : ℚ) (I : Bounds) : Tree→Bool
  | .leaf a b=>brackets I (a,b) && decide (fee (a,b)≤goal)
  | .branch l h=>radialCheck goal (leftHalf I) l && radialCheck goal (rightHalf I) h

theorem radial_sound {goal : ℚ} {I : Bounds} {s : ℝ} (tr : Tree) (ok : radialCheck goal I tr=true)
    (inside : Contains I s) (pos : 0 ≤ s) : supply s≤(goal:ℝ) := by
  induction tr generalizing I with
  | leaf a b=>
    obtain ⟨test,pay⟩:=Bool.and_eq_true_iff.mp ok
    exact (arcs_sound test inside pos).trans (by exact_mod_cast of_decide_eq_true pay)
  | branch l h il ih=>
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    exact (midpoint_cases inside).elim (fun x=>il a x) (fun x=>ih b x)

def range (i : Fin 4097) : Bounds:=⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.q-1-2*(i.val:ℚ)/4096,5⟩
def index (F : Bounds) : Fin 4097:=⟨min 4096 ⌈4096*(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi⌉₊,by omega⟩

theorem index_bound (F : Bounds) : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi ≤ ((index F).val:ℚ)/4096 := by
  have upper : (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi≤1:=min_le_left _ _
  have h : ⌈4096*(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi⌉₊≤4096:=by
    apply Nat.ceil_le.mpr;push_cast;linarith only [upper]
  change _ ≤ ((min 4096 ⌈4096*(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi⌉₊:ℕ):ℚ)/4096
  rw [min_eq_right h]
  have le:=Nat.le_ceil (4096*(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.unitWave true F).hi)
  linarith only [le]

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass
