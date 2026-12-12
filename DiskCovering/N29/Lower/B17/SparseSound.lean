module

public import DiskCovering.N29.Lower.B17.SparseMatrix
public import DiskCovering.N29.Lower.B17.SparsePaths

@[expose] public section

/-! A retained rectangle and a borrowed word both use the original face and
anchor labels to realize the same priced rods. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SparseSound
open Geometry.Basic (length vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix DiskCovering.N29.Lower.B17.B17Unit22.SparsePaths DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi

theorem retained_check (f : SparseRow → Bool)
    (h : sourceRows.toList.all (fun row => retired.contains row.key || f row) = true)
    {row : SparseRow} (mem : row ∈ sourceRows.toList) (kept : row.key ∉ retired) : f row = true := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h row mem) with bad | good
  · exact False.elim (kept (List.contains_iff_mem.mp bad))
  · exact good

private theorem rectangle_excludes {p : Nat → Point} {g : Fin 17 → ℝ} {r : ℝ} {w : List Int}
    {row : SparseRow} (source : wordCheck row w = true) (matrix : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check row = true)
    (budgetOK : rowBudgetOK row = true)
    (hr : 0 ≤ r) (hu : r ≤ (upperBound : ℝ)) (gaps : PhysicalGaps p g)
    (actual : ∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r) : False := by
  have surface := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source).1).2
  have raw := physical_lower matrix p gaps.unit_length
  have paths := energy_of_word source hr actual
  have owner := owner_from_surface surface actual
  have anchor := area_from_physical_gaps gaps
  have budget := (of_decide_eq_true budgetOK).2
  have budgetR : ((pathCharge (sparsePrices row) : ℝ)+(row.ownerPrice : ℝ)*39*(ownerFaceArea : ℝ))*
      (upperBound : ℝ)^2+(row.diagonal.sum : ℝ) < (row.scale : ℝ)*(areaFloor : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_intCast, Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr budget
  have order := pow_le_pow_left₀ hr hu 2
  have oc : 0 ≤ (ownerFaceArea : ℝ) := by norm_num [ownerFaceArea]
  have paid := mul_le_mul_of_nonneg_left order (show (0 : ℝ) ≤
      (pathCharge (sparsePrices row) : ℝ)+(row.ownerPrice : ℝ)*39*(ownerFaceArea : ℝ) from
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) oc))
  have o := mul_le_mul_of_nonneg_left owner (show (0 : ℝ) ≤ row.ownerPrice by positivity)
  have a := mul_le_mul_of_nonneg_left anchor (show (0 : ℝ) ≤ row.scale by positivity)
  nlinarith only [raw,paths,budgetR,paid,o,a]

private theorem donor_excludes {p : Nat → Point} {g : Fin 17 → ℝ} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ donorPackets.toList) (hc : c ∈ pack.cases) (binding : donorBinding pack = true)
    (matrix : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check (donorRow pack) = true) (surface : checkSurface c.word = true)
    (hr : 0 ≤ r) (hu : r ≤ (upperBound : ℝ)) (gaps : PhysicalGaps p g)
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r) : False := by
  obtain ⟨_,_,scale,diag,owner,vals⟩ := of_decide_eq_true binding
  have source := physical_lower matrix p gaps.unit_length
  have form : (pack.priceScale : ℝ)*cycleArea p 0 ≤ energy p pack.priced+
      (pack.multipliers.getD 0 0 : ℝ)*cycleArea p 17+(pack.diagonal.sum : ℝ) := by
    rw [scale,diag,owner,energy_eq_of_weighted p vals]
    exact source
  have o := owner_from_surface surface actual
  have factor : 0 ≤ 39*(ownerFaceArea : ℝ) := by norm_num [ownerFaceArea]
  have ou := o.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hu 2) factor)
  exact donor_contradiction hp hc hr hu actual (area_from_physical_gaps gaps) ou form

theorem exclude_original_rectangle {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {row : SparseRow}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (source : wordCheck row w = true) (matrix : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check row = true)
    (budgetOK : rowBudgetOK row = true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) : False := by
  have vf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source).1).1
  obtain ⟨p,g,hg,rods,_,_⟩ := realize_original_word freq cover vf H actualFaces
  exact rectangle_excludes source matrix budgetOK cover.1 cap hg rods

theorem exclude_original_donor {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {pack : Packet} {c : PaidWord}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hp : pack ∈ donorPackets.toList) (hc : c ∈ pack.cases) (binding : donorBinding pack = true)
    (matrix : DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check (donorRow pack) = true)
    (faceCheck : (validFaces c.word && checkSurface c.word) = true) (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces c.word).getD i.val []) ∈ K.1) : False := by
  have ⟨vf,surface⟩ := Bool.and_eq_true_iff.mp faceCheck
  obtain ⟨p,g,hg,rods,_,_⟩ := realize_original_word freq cover vf H actualFaces
  exact donor_excludes hp hc binding matrix surface cover.1 cap hg rods

end DiskCovering.N29.Lower.B17.B17Unit22.SparseSound
