module

public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
meta import DiskCovering.N24.Lower.Minimality.OwnerCount
meta import DiskCovering.Exact.Root.IntegerDifferenceClosure

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.RodWindows
open DiskCovering.N24.Lower.Minimality (comparisonQ)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi DiskCovering.Exact.Root.IntegerDifferenceClosure
noncomputable section

abbrev unit : ℤ := 10000000
def pathCap : Fin 9 → ℤ
  | 0 => 0 | 1 => 391396 | 2 => 788871 | 3 => 1199411 | 4 => 1632236
  | 5 => 2101399 | 6 => 2632430 | 7 => 3286379 | 8 => 4381913

def turnCap (k : Fin 9) : ℚ := (pathCap k:ℚ)/unit

theorem cap_sine (k : Fin 9) (hk : k.val ≠ 0) :
    (k.val:ℝ)*(comparisonQ:ℝ)/2 ≤ Real.sin (Real.pi*(turnCap k:ℝ)) := by
  have hf : ∀ j : Fin 9, j.val ≠ 0 → DiskCovering.Exact.Interval.RationalTrig.checkSinTurn (turnCap j/2)
      (j.val*comparisonQ/2) 1 = true := by native_decide
  have h := (DiskCovering.Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ (hf k hk)).1
  push_cast at h
  convert h using 2; ring

def Chain {m : ℕ} (z : Fin m → Point) (r : ℝ) : Fin m → List (Fin m) → Fin m → Prop
  | i, [], j => i=j
  | i, k::ks, j => length (vsub (z i) (z k)) ≤ r ∧ Chain z r k ks j

theorem chain_length {m : ℕ} (z : Fin m → Point) (r : ℝ) (i j : Fin m)
    (walk : List (Fin m)) (hw : Chain z r i walk j) :
    length (vsub (z i) (z j)) ≤ walk.length*r := by
  induction walk generalizing i with
  | nil =>
    change i=j at hw
    subst j
    simp [vsub,length,sqNorm]
  | cons k ks ih =>
    have tri := length_vsub_triangle (z i) (z k) (z j)
    have rest := ih k hw.2
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [hw.1]

/-- A short undirected rod path has two possible lifts on the same ordered circle. -/
theorem chord_alternative {k : Fin 9} (hk : k.val≠0) {u v : ℝ}
    (ho : v-u ∈ Set.Icc (0:ℝ) 1)
    (hd : length (vsub (boundaryPoint v) (boundaryPoint u)) ≤ k.val*(comparisonQ:ℝ)) :
    v-u ≤ (turnCap k:ℝ) ∨ 1-(turnCap k:ℝ) ≤ v-u := by
  let t := min (v-u) (1-(v-u))
  have ht : 0≤t := le_min ho.1 (sub_nonneg.mpr ho.2)
  have ht2 : t ≤ 1/2 := by
    dsimp [t]
    rcases le_total (v-u) (1-(v-u)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have he : Real.sin (Real.pi*t)=Real.sin (Real.pi*(v-u)) := by
    by_cases h : v-u ≤ 1-(v-u)
    · simp [t,min_eq_left h]
    · rw [show t=1-(v-u) from min_eq_right (le_of_not_ge h),mul_sub,mul_one,Real.sin_pi_sub]
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht)
    (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left ht2 Real.pi_pos.le] : Real.pi*t≤Real.pi)
  have sq := length_sq (vsub (boundaryPoint v) (boundaryPoint u))
  change (length (vsub (boundaryPoint v) (boundaryPoint u)))^2 = sqDist (boundaryPoint v) (boundaryPoint u) at sq
  rw [boundaryPoint_chord_sq,←he] at sq
  have un : 0 ≤ (comparisonQ:ℝ) := by norm_num [comparisonQ]
  have hsq := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (Nat.cast_nonneg _) un)).mpr hd
  have hs : Real.sin (Real.pi*t) ≤ k.val*(comparisonQ:ℝ)/2 :=
    (sq_le_sq₀ hn (by positivity)).mp (by nlinarith only [sq,hsq])
  have hmin : t ≤ (turnCap k:ℝ) := by
    by_contra! neg
    have bounds : 0 ≤ turnCap k := by fin_cases k <;> norm_num [turnCap,pathCap]
    have hh : 0 ≤ (turnCap k : ℝ) := by exact_mod_cast bounds
    have hl : -(Real.pi / 2) ≤ Real.pi * (turnCap k : ℝ) :=
      (neg_nonpos.mpr (by positivity)).trans (mul_nonneg Real.pi_pos.le hh)
    have H := Real.sin_lt_sin_of_lt_of_le_pi_div_two hl
      (show Real.pi*t≤Real.pi/2 by nlinarith [mul_le_mul_of_nonneg_left ht2 Real.pi_pos.le])
      (mul_lt_mul_of_pos_left neg Real.pi_pos)
    linarith [cap_sine k hk]
  rcases min_le_iff.mp hmin with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

end

structure Pair (B : ℕ) where
  i : Fin B
  j : Fin B
  k : Fin 9
  deriving DecidableEq

abbrev Table := Array (Array ℤ)
def top : ℤ := 2*unit
def read {B} (m : Table) (i j : Fin B) := matrixGet top m i j
def tighten {B} (m : Table) (a : Pair B) : Table :=
  let b := pathCap a.k
  matrixOfFn (fun i j : Fin B =>
    let h := read m i j
    if i=a.i ∧ j=a.j ∧ b<h ∧ h<unit-b then b
    else if i=a.j ∧ j=a.i ∧ b< -h ∧ -h<unit-b then b-unit else h)

def rounds {B : ℕ} (pairs : List (Pair B)) : ℕ → Table → Table
  | 0,m => closeFrom B top m
  | n+1,m => rounds pairs n (pairs.foldl tighten (closeFrom B top m))

noncomputable section

def Bounds {B} (θ : Fin B → ℝ) (m : Table) : Prop :=
  ∀ i j, θ j-θ i ≤ (read m i j:ℝ)
def Alternative {B} (θ : Fin B → ℝ) (a : Pair B) : Prop :=
  θ a.j-θ a.i ≤ (pathCap a.k:ℝ) ∨ ((unit-pathCap a.k:ℤ):ℝ) ≤ θ a.j-θ a.i

theorem tighten_sound {B} {θ : Fin B → ℝ} {m : Table} (h : Bounds θ m) (a : Pair B) (hw : Alternative θ a) :
    Bounds θ (tighten m a) := by
  intro i j
  rw [read,tighten,matrixOfFn_get]
  dsimp only
  split_ifs with h1 h2
  · obtain ⟨rfl,rfl,_,ha⟩ := h1
    rcases hw with f | g
    · exact f
    · have hr : (read m a.i a.j:ℝ) < ((unit-pathCap a.k:ℤ):ℝ) := by exact_mod_cast ha
      linarith [h a.i a.j]
  · obtain ⟨rfl,rfl,hlo,ha⟩ := h2
    rcases hw with f | g
    · have hr : -(read m a.j a.i:ℝ) < ((unit-pathCap a.k:ℤ):ℝ) := by exact_mod_cast ha
      have lb : (pathCap a.k:ℝ) < -(read m a.j a.i:ℝ) := by exact_mod_cast hlo
      linarith [h a.j a.i]
    · push_cast at g ⊢
      linarith
  · exact h i j

theorem close_sound {B} {θ : Fin B → ℝ} {m : Table} (h : Bounds θ m) : Bounds θ (closeFrom B top m) := by
  let x (i : ℕ) := if hi : i<B then θ ⟨i,hi⟩ else 0
  intro i j
  have H := closeFrom_sound top m x (fun a b => by simpa [x,a.isLt,b.isLt,read] using h a b) i j
  simpa [x,i.isLt,j.isLt,read] using H

theorem rounds_sound {B} {θ : Fin B → ℝ} (pairs : List (Pair B)) (n : ℕ) (m : Table)
    (hm : Bounds θ m) (hp : ∀ p ∈ pairs, Alternative θ p) : Bounds θ (rounds pairs n m) := by
  have fold (ls : List (Pair B)) (t : Table) (ht : Bounds θ t) (hl : ∀ p∈ls,Alternative θ p) :
      Bounds θ (ls.foldl tighten t) := by
    induction ls generalizing t with
    | nil => exact ht
    | cons a as ih => exact ih _ (tighten_sound ht a (hl a (by simp))) (fun p h => hl p (by simp [h]))
  induction n generalizing m with
  | zero => exact close_sound hm
  | succ n ih => exact ih _ (fold pairs _ (close_sound hm) hp)

theorem negative_diagonal {B} {θ : Fin B → ℝ} {m : Table} (h : Bounds θ m)
    (i : Fin B) (bad : read m i i < 0) : False := by
  have t := h i i
  have q : (read m i i:ℝ)<0 := by exact_mod_cast bad
  linarith

end
end DiskCovering.N24.Lower.Exact.Kernels.RodWindows
