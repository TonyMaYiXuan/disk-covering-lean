module

public import DiskCovering.N17.Lower.Classification.B13OuterCaps
meta import DiskCovering.N17.Lower.Classification.B13OuterCaps
public import DiskCovering.N17.Lower.Classification.B13RadialComparisonInput
meta import DiskCovering.N17.Lower.Classification.B13RadialComparisonInput

@[expose] public section

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.AngleIncrement
open DiskCovering.N17.Lower.Classification.ActualPrice ActualPriceInput.ActualPrice
open scoped BigOperators

namespace B13EarIndices

def next (i : Nat) : Nat := (i+1)%13

theorem three_arc_count : ∀ i : Fin 13,
    (next (next (next i.val))+13-i.val)%13=3 := by native_decide

theorem three_wraps : ∀ i : Fin 13,
    (if next i.val < i.val then (1:Nat) else 0)+
      (if next (next i.val)<next i.val then 1 else 0)+
      (if next (next (next i.val)) < next (next i.val) then 1 else 0)=
      if next (next (next i.val)) < i.val then 1 else 0 := by native_decide

end B13EarIndices

noncomputable section

open scoped Classical

namespace PreparedCover
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

variable {ρ : ℝ} (G : PreparedCover ρ)

def earArc (i : Fin G.boundary.count) : ℝ :=
  G.arc i+G.arc (G.next i)+G.arc (G.next (G.next i))

theorem thirteen_three_arc_forward (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) :
    G.earArc i=G.forwardTurn i (G.next (G.next (G.next i))) := by
  unfold earArc
  rw [←G.forwardTurn_next_eq_arc,←G.forwardTurn_next_eq_arc,←G.forwardTurn_next_eq_arc]
  let j : Fin 13 := ⟨i.val,by simpa only [hB] using i.isLt⟩
  have hw := DiskCovering.N17.Lower.Classification.B13EarIndices.three_wraps j
  have hw' :
      (if (G.next i).val < i.val then (1:ℝ) else 0)+
        (if (G.next (G.next i)).val < (G.next i).val then 1 else 0)+
        (if (G.next (G.next (G.next i))).val < (G.next (G.next i)).val then 1 else 0)=
        if (G.next (G.next (G.next i))).val < i.val then 1 else 0 := by
    have hn :
        (if (G.next i).val < i.val then (1:Nat) else 0)+
          (if (G.next (G.next i)).val < (G.next i).val then 1 else 0)+
          (if (G.next (G.next (G.next i))).val < (G.next (G.next i)).val then 1 else 0)=
          if (G.next (G.next (G.next i))).val < i.val then 1 else 0 := by
      simp only [PreparedCover.next,Fin.val_mk,hB,DiskCovering.N17.Lower.Classification.B13EarIndices.next,j] at hw ⊢
      exact hw
    exact_mod_cast hn
  dsimp only [forwardTurn]
  linarith

theorem thirteen_ear_arc_bounds (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    0≤G.earArc i ∧ G.earArc i≤2037/10000 := by
  constructor
  · dsimp [earArc]
    linarith [(G.arc_pos i),(G.arc_pos (G.next i)),G.arc_pos (G.next (G.next i))]
  · rw [G.thirteen_three_arc_forward hB i]
    apply le_of_lt
    apply G.four_rods_forward_short i (G.next (G.next (G.next i)))
      (G.outer_edge_four_rods i (G.next (G.next i)) hear)
    let j : Fin 13 := ⟨i.val,by simpa only [hB] using i.isLt⟩
    have h := DiskCovering.N17.Lower.Classification.B13EarIndices.three_arc_count j
    have hc : G.forwardCount i (G.next (G.next (G.next i)))=3 := by
      simpa only [forwardCount,PreparedCover.next,Fin.val_mk,hB,DiskCovering.N17.Lower.Classification.B13EarIndices.next,j] using h
    omega

/-- Both endpoints use the same real face witness.  These are actual
one-rod and three-rod paths, before replacing ρ by U. -/
theorem true_ear_anchor_rods (i : Fin G.boundary.count) (f : G.Face)
    (hf : f.val={G.boundary.owner i,G.boundary.owner (G.next i),
      G.boundary.owner (G.next (G.next i))}) :
    (length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i)))≤ρ ∧
      length (vsub (G.startAnchor (G.next (G.next (G.next i))))
        (G.centers (G.boundary.owner i)))≤3*ρ) ∧
    (length (vsub (G.startAnchor (G.next (G.next (G.next i))))
        (G.centers (G.boundary.owner (G.next (G.next i)))))≤ρ ∧
      length (vsub (G.startAnchor i)
        (G.centers (G.boundary.owner (G.next (G.next i)))))≤3*ρ) := by
  have hi : G.boundary.owner i∈f.val := by rw [hf]; simp
  have hc : G.boundary.owner (G.next (G.next i))∈f.val := by rw [hf]; simp
  have hra := G.cell_rod (G.boundary.arc_endpoints i).1
  change length (vsub (G.startAnchor i) (G.centers (G.boundary.owner i))) ≤ ρ at hra
  have hrc := (G.anchor_rods (G.next (G.next i))).1
  have hpa := G.face_witness_rods f _ hi
  have hpc := G.face_witness_rods f _ hc
  have hdist : length (vsub (G.centers (G.boundary.owner i))
      (G.centers (G.boundary.owner (G.next (G.next i)))))≤2*ρ := by
    have h := length_vsub_triangle (G.centers (G.boundary.owner i)) f.witness
      (G.centers (G.boundary.owner (G.next (G.next i))))
    rw [length_vsub_swap (G.centers (G.boundary.owner i)) f.witness] at h
    linarith
  have hfarA := length_vsub_triangle (G.anchor (G.next (G.next i)))
    (G.centers (G.boundary.owner (G.next (G.next i)))) (G.centers (G.boundary.owner i))
  have hfarC := length_vsub_triangle (G.startAnchor i) (G.centers (G.boundary.owner i))
    (G.centers (G.boundary.owner (G.next (G.next i))))
  rw [length_vsub_swap (G.centers (G.boundary.owner (G.next (G.next i))))
    (G.centers (G.boundary.owner i))] at hfarA
  have hend : G.startAnchor (G.next (G.next (G.next i)))=G.anchor (G.next (G.next i)) := by
    rw [G.next_eq_finRotate (G.next (G.next i)),G.start_anchor_next]
  rw [hend]
  exact ⟨⟨hra,by linarith⟩,⟨hrc,by linarith⟩⟩

theorem thirteen_ear_Q_conditions (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    RadialConditions .q (G.earArc i) ‖pointComplex (G.centers (G.boundary.owner i))‖ ∧
    RadialConditions .q (G.earArc i)
      ‖pointComplex (G.centers (G.boundary.owner (G.next (G.next i))))‖ := by
  obtain ⟨f,hf⟩ := G.thirteen_ear_face_exists hB i hear
  have hrods := G.true_ear_anchor_rods i f hf
  let j := G.next (G.next (G.next i))
  let θ₀ := 2*Real.pi*G.ownerTurn i.val
  let θ₁ := 2*Real.pi*(G.ownerTurn j.val+if j.val < i.val then 1 else 0)
  have hleft : circlePoint θ₀=G.startAnchor i := (G.startAnchor_eq_ownerTurn i).symm
  have hright : circlePoint θ₁=G.startAnchor j := G.startAnchor_shifted i j
  have hgap : θ₁-θ₀=2*Real.pi*G.earArc i := by
    rw [G.thirteen_three_arc_forward hB i]
    dsimp [θ₁,θ₀,forwardTurn,j]
    ring
  have hρ : ρ<(U:ℝ) := by simpa only [cast_U] using G.radius_upper
  have rods (x y : Point) (h : length (vsub x y)≤ρ) :
      ‖pointComplex x-pointComplex y‖≤(U:ℝ) := by
    rw [pointComplex_sub,pointComplex_norm]
    exact h.trans hρ.le
  have rods3 (x y : Point) (h : length (vsub x y)≤3*ρ) :
      ‖pointComplex x-pointComplex y‖≤3*(U:ℝ) := by
    rw [pointComplex_sub,pointComplex_norm]
    linarith
  constructor
  · apply ear_anchor_conditions (θ₀:=θ₀) (θ₁:=θ₁)
      (pointComplex (G.centers (G.boundary.owner i))) hgap
    · rw [hleft]
      exact rods _ _ hrods.1.1
    · rw [hright]
      exact rods3 _ _ hrods.1.2
  · apply ear_anchor_conditions_of_cos (θ₀:=θ₁) (θ₁:=θ₀)
      (pointComplex (G.centers (G.boundary.owner (G.next (G.next i)))))
    · rw [show θ₀-θ₁=-(θ₁-θ₀) by ring,Real.cos_neg,hgap]
    · rw [hright]
      exact rods _ _ hrods.2.1
    · rw [hleft]
      exact rods3 _ _ hrods.2.2

end PreparedCover

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length length_vsub_swap)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem q_unit_increment (j : Fin S.cycle.length) {h : ℝ}
    (hh : 0≤h ∧ h≤2037/10000)
    (hrod : RadialConditions .q h
      ‖pointComplex (G.centers (G.boundary.owner (S.support j)))‖) :
    |S.toLocal.increment j|≤2*Real.pi*(441/1000-h) := by
  let b := pointComplex (G.centers (G.boundary.owner (S.support j)))
  let w := pointComplex (S.witness j)
  have hρ : ρ<(U:ℝ) := by simpa only [cast_U] using G.radius_upper
  have hx : ‖pointComplex (S.point j)-w‖≤ρ := by
    dsimp [w]
    rw [pointComplex_sub,pointComplex_norm,length_vsub_swap]
    exact (S.witness_rods j).1
  have hy : ‖pointComplex (S.point (finRotate S.cycle.length j))-w‖≤ρ := by
    dsimp [w]
    rw [pointComplex_sub,pointComplex_norm,length_vsub_swap]
    exact (S.witness_rods j).2.1
  have hw : ‖w-b‖≤ρ := by
    dsimp [w,b]
    rw [pointComplex_sub,pointComplex_norm]
    exact (S.witness_rods j).2.2
  have hangle := witness_increment_abs_price G.radius_nonneg hρ
    (G.owner_gt_two_U _) hx hy hw
  have hprice := DiskCovering.N17.Lower.Classification.B13RadialComparison.q_unit_price hh hrod
  have hbound : |S.toLocal.increment j|/(2*Real.pi)≤441/1000-h := by
    change |S.toLocal.increment j|/(2*Real.pi)≤radialValue .f ‖b‖ at hangle
    linarith
  simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0<2*Real.pi)).mp hbound

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
