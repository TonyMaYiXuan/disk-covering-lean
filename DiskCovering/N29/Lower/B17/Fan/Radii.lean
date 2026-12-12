module

public import DiskCovering.N29.Lower.B17.Fan.Product
public import DiskCovering.N29.Lower.B17.TipOuter
public import DiskCovering.N29.Lower.Classification.CappedMinimum

@[expose] public section

/-! Exact original radius bins for the one-ear transfer. A single chosen
bin is reused whenever the same owner appears as the end of two fans. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct
open DiskCovering.N29.Lower.B17.B17Unit22 (tri)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def unit : Nat := 10000000
def grid (lo hi n i : Nat) : ℚ := (lo+(hi-lo)*i/n:Nat)/(unit:ℚ)
def ownerGrid (n i : Nat) := grid 35112500 44163100 n i
def shellGrid (n i : Nat) := grid 15112500 49000000 n i

theorem bin (B : Nat→ℝ) (x : ℝ) {n : Nat} (low : B 0≤x) (high : x≤B (n+1)) :
    ∃ i : Fin (n+1), B i.val≤x ∧ x≤B (i.val+1) := by
  induction n with
  | zero => exact ⟨0,low,high⟩
  | succ k ih =>
    by_cases cut : x≤B (k+1)
    · obtain ⟨i,hl,hu⟩ := ih cut
      exact ⟨⟨i.val,by omega⟩,hl,hu⟩
    · exact ⟨⟨k+1,by omega⟩,le_of_not_ge cut,high⟩

private theorem endpoints (a b n : Nat) (ab : a≤b) :
    grid a b (n+1) 0=(a:ℚ)/unit ∧ grid a b (n+1) (n+1)=(b:ℚ)/unit := by
  simp [grid,Nat.add_sub_of_le ab,Nat.mul_div_cancel _ (Nat.zero_lt_succ n)]

theorem owner_min {w : List Int} {p : Nat→Point} (D : Ring w p) (i : Fin 17) :
    (3609/800-1:ℝ)≤length (p i.val) := by
  obtain ⟨z,norm,contact,_⟩ := D.switches i
  have lz : length z=(q:ℝ) := (sq_eq_sq₀ (length_nonneg _) (by norm_num [q])).mp ((length_sq _).trans norm)
  have a := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (show sqDist (p i.val) z≤1^2 by simpa using contact)
  have t : length z≤length (vsub z (p i.val))+length (p i.val) := by simpa [vsub] using length_vsub_triangle z (p i.val) (0,0)
  rw [length_vsub_swap,lz] at t
  norm_num [q] at t; linarith only [a,t]

theorem site_max {n : Nat} {d : Fin n→Point} {rho : ℝ} {label : Fin 29 ↪ Fin n}
    (L : CappedMinimum 29 n rho d) (coarse : (10/49:ℝ)≤rho) (i : Nat) :
    length (scaled d label i)≤441631/100000 := by
  have rad := L.radial_wall (label (site i))
  have lower := (sq_le_sq₀ (by norm_num : (0:ℝ)≤10/49) L.covering.1).mpr coarse
  apply (sq_le_sq₀ (length_nonneg _) (by norm_num)).mp
  rw [length_sq]
  change sqNorm (vsmul (q:ℝ) (d (label (site i)))) ≤ _
  have eq (v : Point) : sqNorm (vsmul (q:ℝ) v)=(q:ℝ)^2*sqNorm v := by dsimp [sqNorm,vsmul];ring
  rw [eq];norm_num [q];nlinarith only [rad,lower]

theorem owner_bins {n : Nat} {d : Fin n→Point} {rho : ℝ} {w : List Int} {label : Fin 29 ↪ Fin n}
    (D : Ring w (scaled d label)) (L : CappedMinimum 29 n rho d) (coarse : (10/49:ℝ)≤rho)
    (b : Nat) :
    ∃ index : Fin 17→Fin (b+1), ∀ i,
      (ownerGrid (b+1) (index i).val:ℝ)≤length (scaled d label i.val) ∧
      length (scaled d label i.val)≤(ownerGrid (b+1) ((index i).val+1):ℝ) := by
  have ends := endpoints 35112500 44163100 b (by decide)
  have all (i : Fin 17) : ∃ z : Fin (b+1),
      (ownerGrid (b+1) z.val:ℝ)≤length (scaled d label i.val) ∧
      length (scaled d label i.val)≤(ownerGrid (b+1) (z.val+1):ℝ) := by
    apply bin (fun z => (ownerGrid (b+1) z:ℝ))
    · change (grid 35112500 44163100 (b+1) 0:ℝ)≤_
      rw [ends.1]
      have positive := owner_min D i
      norm_num [unit] at positive ⊢
      exact positive
    · have hi := site_max (label:=label) L coarse i.val
      change _≤(grid 35112500 44163100 (b+1) (b+1):ℝ)
      rw [ends.2];norm_num [unit];exact hi
  choose idx h using all
  exact ⟨idx,h⟩

theorem shell_min {w : List Int} {p : Nat→Point} (D : Ring w p) (s : Fin 10) (i : Fin 17)
    (sameFace : 17+s.val∈fs w (17+s.val) ∧ i.val∈fs w (17+s.val)) :
    (3609/800-3:ℝ)≤length (p (17+s.val)) := by
  obtain ⟨o,h⟩ := D.common ⟨17+s.val,by omega⟩
  have ab := same_ball (r:=1) (p:=p i.val) (q:=p (17+s.val)) (o:=o)
    (by simpa using h i.val sameFace.2) (by simpa using h (17+s.val) sameFace.1)
  have dist := Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le (show (0:ℝ)≤2 by norm_num) (show sqDist (p i.val) (p (17+s.val))≤2^2 by simpa using ab)
  have tri : length (p i.val)≤length (vsub (p i.val) (p (17+s.val)))+length (p (17+s.val)) := by
    simpa [vsub] using length_vsub_triangle (p i.val) (p (17+s.val)) (0,0)
  linarith only [dist,tri,owner_min D i]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct
