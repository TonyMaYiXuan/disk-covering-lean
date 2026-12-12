module

public import DiskCovering.N29.Lower.B17.TipOuter
meta import DiskCovering.N29.Lower.B17.TipOuter

@[expose] public section

/-! The actual two-tip case excludes 696 more original words. This deduction
uses the same owner polygon, same clipped edge and same selected twenty-four
physical faces on both sides of the strict inequality. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.TipChain
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot

theorem exclude {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r≤(Root.cap:ℝ))
    (hit : words[i]?=some w) (prev : Sector.Mixed.Sample.remaining w i=true) (tips : selected w=true)
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) : False := by
  have row := List.all_eq_true.mp checked (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  have both : balances w=true ∧ shape w=true ∧ pricesFit w=true ∧ validFaces w=true := by
    simpa [prev,tips,and_assoc] using row
  obtain ⟨cb,cs,prices,vf⟩ := both
  obtain ⟨s1,s4,_,_,_,_⟩ := of_decide_eq_true cs
  let p := scaled d label
  have ring := from_original w freq cover cap H vf real
  have lower := outer_lower ring cs prices
  have upper := bound w p cb
  have ub := twentyFour_upper freq cover H w real s1 s4
  have qpos : (0:ℝ)<q := by norm_num [q]
  have sr : (q:ℝ)*r≤1 := (mul_le_mul_of_nonneg_left cap qpos.le).trans (by norm_num [q,Root.cap])
  have one := (sq_le_sq₀ (mul_nonneg qpos.le cover.1) (by norm_num : (0:ℝ)≤1)).mpr sr
  have scale := twoTip_scale (q:ℝ) w (fun v => d (label (site v)))
  have up : twoTipBudget w p≤8279219/290625 := by
    change twoTipBudget w (fun v => vsmul (q:ℝ) (d (label (site v)))) ≤ _
    rw [scale]
    nlinarith only [mul_le_mul_of_nonneg_left ub (sq_nonneg (q:ℝ)),one]
  change 20*Real.pi-3433/100≤flux p rim-_ at lower
  linarith only [lower,upper,up,Real.pi_gt_d4]

def remaining (w : List Int) (i : Nat) := Sector.Mixed.Sample.remaining w i && !selected w

theorem counts : (words.zipIdx.filter (fun v => remaining v.1 v.2)).length=4328 ∧
    (words.zipIdx.filter (fun v => remaining v.1 v.2 || DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex v.2)).length=4336 := by
  native_decide

private theorem no_tips {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hit : words[i]? = some w) (prev : Sector.Mixed.Sample.remaining w i=true)
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    selected w=false := by
  cases h : selected w with
  | false => rfl
  | true => exact (exclude freq cover cap hit prev h H real).elim

theorem refined_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1) :
    ∃ i, words[i]? = some w ∧ (remaining w i = true ∨
      (DiskCovering.N29.Lower.B17.B17Unit22.Unrestricted.switchIndex i = true ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)) := by
  obtain ⟨i,hit,live | deep⟩ := Sector.Mixed.Sample.refined_original_word freq hn cover cap hw order H real
  · exact ⟨i,hit,Or.inl (by simp [remaining,live,no_tips freq cover cap hit live H real])⟩
  · exact ⟨i,hit,Or.inr deep⟩

theorem remaining_original_word {n : Nat} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (hn : n ≤ 29) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hw : w ∈ words) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label ((faceSites faces w).getD j.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) :
    ∃ i, words[i]? = some w ∧ remaining w i = true := by
  obtain ⟨i,hit,live⟩ := Sector.Mixed.Sample.remaining_original_word freq hn cover cap hw order H real far total
  exact ⟨i,hit,by simp [remaining,live,no_tips freq cover cap hit live H real]⟩

end DiskCovering.N29.Lower.B17.B17Unit22.TipChain
