module

public import DiskCovering.N16.Lower.Classification.FanRodSound
public import DiskCovering.N16.Lower.Classification.RodPath

@[expose] public section

/-! Checked finite rod paths are bound to one actual auxiliary table. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_vsub_swap vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- Every checked rod step belongs to the very same model auxiliary table. -/
theorem fanEdge_checked_rod_steps (B : ℕ) (faces : List Face) (e : FanEdge)
    (hkind : e.kind = 2) (hcheck : fanEdgeCheck B faces e = true) :
    ∀ i < e.path.length-1,
      (fanGet e.path i, fanGet e.path (i+1)) ∈ auxiliary B faces ∨
      (fanGet e.path (i+1), fanGet e.path i) ∈ auxiliary B faces := by
  have hs := hcheck
  simp [fanEdgeCheck, hkind, List.all_eq_true] at hs
  have hsteps : ∀ i < e.path.length-1,
      fanRodEdge B faces (fanGet e.path i) (fanGet e.path (i+1)) = true := by tauto
  intro i hi
  exact fanRodEdge_auxiliary B faces _ _ (hsteps i hi)

/-- The nodes may be any actual realization, as long as every rod of this
same model auxiliary table is bound to a real rod of length at most `ρ`. -/
theorem fanEdge_actual_rods (ρ : ℝ) (z : ℕ → Point)
    (B : ℕ) (faces : List Face) (e : FanEdge)
    (hkind : e.kind = 2) (hcheck : fanEdgeCheck B faces e = true)
    (hrods : ∀ e ∈ auxiliary B faces, length (vsub (z e.2) (z e.1)) ≤ ρ) :
    ∀ i < e.path.length-1,
      length (vsub (z (fanGet e.path (i+1))) (z (fanGet e.path i))) ≤ ρ := by
  intro i hi
  rcases fanEdge_checked_rod_steps B faces e hkind hcheck i hi with hf | hr
  · exact hrods _ hf
  · rw [length_vsub_swap]
    exact hrods _ hr

/-- The checked model path has its advertised real rod length. -/
theorem fanEdge_actual_path_length (ρ : ℝ) (z : ℕ → Point)
    (B : ℕ) (faces : List Face) (e : FanEdge)
    (hkind : e.kind = 2) (hcheck : fanEdgeCheck B faces e = true)
    (hrods : ∀ e ∈ auxiliary B faces, length (vsub (z e.2) (z e.1)) ≤ ρ) :
    length (vsub (z (fanGet e.path (e.path.length-1))) (z (fanGet e.path 0))) ≤
        ((e.path.length-1 : ℕ) : ℝ)*ρ := by
  exact rodPath_distance (fun i => z (fanGet e.path i)) (e.path.length-1) ρ
    (fanEdge_actual_rods ρ z B faces e hkind hcheck hrods)

/-- A kind-2 checked path bounds its actual endpoint chord by the same four
or six rods recorded in the certificate. -/
theorem fanEdge_actual_endpoint_length (ρ : ℝ) (z : ℕ → Point) (hr0 : 0 ≤ ρ)
    (B : ℕ) (faces : List Face) (e : FanEdge)
    (hkind : e.kind = 2) (hcheck : fanEdgeCheck B faces e = true)
    (hrods : ∀ e ∈ auxiliary B faces, length (vsub (z e.2) (z e.1)) ≤ ρ) :
    length (vsub (z e.target) (z e.source)) ≤
        (if e.cap == 21143 then (4 : ℝ) else 6)*ρ := by
  have hs := hcheck
  simp [fanEdgeCheck, hkind, List.all_eq_true] at hs
  have hfirst : e.path.head? = some e.source := by tauto
  have hlast : e.path.getLast? = some e.target := by tauto
  have hlen : e.path.length ≤ (if e.cap = 21143 then 4 else 6) + 1 := by tauto
  have hcount : e.path.length-1 ≤ if e.cap == 21143 then 4 else 6 := by
    by_cases hc : e.cap = 21143 <;> simp [hc] at hlen ⊢ <;> omega
  have he₀ : fanGet e.path 0 = e.source := by
    unfold fanGet
    rw [← List.head?_eq_getElem?, hfirst]
    rfl
  have he₁ : fanGet e.path (e.path.length-1) = e.target := by
    unfold fanGet
    rw [← List.getLast?_eq_getElem?, hlast]
    rfl
  have hrod := fanEdge_actual_path_length ρ z B faces e hkind hcheck hrods
  rw [he₀,he₁] at hrod
  have hcountR : ((e.path.length-1 : ℕ) : ℝ) ≤
      (if e.cap == 21143 then (4 : ℝ) else 6) := by
    split_ifs at hcount ⊢ <;> exact_mod_cast hcount
  exact hrod.trans (mul_le_mul_of_nonneg_right hcountR hr0)

end
end DiskCovering.N16.Lower.Classification
