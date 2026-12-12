module

public import DiskCovering.N30.Lower.Classification.InteriorStarCredit
public import DiskCovering.N30.Lower.B16.Individual.OriginalRow
public import DiskCovering.N30.Lower.Classification.NineShellEars

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.StarPayments
open DiskCovering.N30.Lower.Classification.B16.Individual.StarPayments (credit star_credit)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.Classification.OwnerAreaBudget DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.StarAngleSupport DiskCovering.N30.Lower.B16.TwoFiveStars
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (root : InteriorVertex D.center)

def deepStar (z : Fin D.m) : Prop := z∈originalBlock root ∧ z∉shellSites D.center

theorem contained {z : Fin D.m} (hz : deepStar D root z) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center z ⊆ faces D.center (originalBlock root) := by
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => ?_⟩
  by_cases e : z=j
  · exact e ▸ hz.1
  · exact block_deep_neighbors root (deep_bypass D.normalizedCover) hz.1 hz.2
      (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f e ((mem_star f z).mp hf) hj)

theorem triangle_upper : maximumArea≤(triangleCap:ℝ) := by
  unfold maximumArea triangleCap
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]

theorem cost_one (f : D.Face) : (2*D.rho^2)*tax D.rho f ≤ DiskCovering.N30.Lower.B16.Individual.RimFlux.rowDeficit D f := by
  unfold DiskCovering.N30.Lower.B16.Individual.RimFlux.rowDeficit DiskCovering.N30.Lower.B16.Individual.PhysicalFloor.edgeFlux
  rw [face_flux_eq D f]
  unfold tax
  nlinarith only [mul_le_mul_of_nonneg_left triangle_upper (sq_nonneg D.rho)]

/-- The paid tax and the original Schur row use exactly the same face subset. -/
theorem pays {F : Finset D.Face} (hF : F⊆faces D.center (originalBlock root)) {d : ℕ}
    (h : (d:ℝ)/1000 ≤ ∑ f∈F,tax D.rho f) : DiskCovering.N30.Lower.B16.Individual.RimFlux.Pays D (originalBlock root) d := by
  refine ⟨F,hF,?_⟩
  have HH := mul_le_mul_of_nonneg_left h (show 0≤2*D.rho^2 by positivity)
  rw [Finset.mul_sum] at HH
  exact HH.trans (Finset.sum_le_sum (fun f _ => cost_one D f))

def degree (z : Fin D.m) := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z).card

/-- Disjoint face subscriptions can be added. Adjacent five-stars use their
joint angle-price proof on the union, counting shared faces once. -/
inductive Bill : Finset D.Face → ℕ → Prop
  | empty : Bill ∅ 0
  | one (z : Fin D.m) (hz : deepStar D root z) :
      Bill (star D.center z) (credit (degree D z))
  | pair (z w : Fin D.m) (hz : deepStar D root z) (hw : deepStar D root w)
      (hne : z≠w) (h₁ : degree D z=5) (h₂ : degree D w=5) :
      Bill (star D.center z∪star D.center w) 540
  | add {F G : Finset D.Face} {a b : ℕ} (hF : Bill F a) (hG : Bill G b)
      (hd : Disjoint F G) : Bill (F∪G) (a+b)

theorem real_bill {F : Finset D.Face} {a : ℕ} (h : Bill D root F a) :
    F⊆faces D.center (originalBlock root) ∧ (a:ℝ)/1000≤∑ f∈F,tax D.rho f := by
  induction h with
  | empty => simp
  | one z hz => exact ⟨contained D root hz,star_credit D
      (mem_interiorSites.mp (originalBlock_subset root hz.1))⟩
  | pair z w hz hw hne hd he =>
    refine ⟨Finset.union_subset (contained D root hz) (contained D root hw),?_⟩
    have H := union_tax D.normalizedCover (positive_radius D)
      (mem_interiorSites.mp (originalBlock_subset root hz.1))
      (mem_interiorSites.mp (originalBlock_subset root hw.1)) hne hd he
    linarith only [H]
  | add _ _ hd h₁ h₂ =>
    refine ⟨Finset.union_subset h₁.1 h₂.1,?_⟩
    rw [Finset.sum_union hd,Nat.cast_add]
    linarith only [h₁.2,h₂.2]

theorem excludes {ρ : ℝ} (M : StrictModel ρ) (hn : M.count≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (i : Fin 6513)
    (hk : (entry i).k=P.size) (mark : DiskCovering.N30.Lower.B16.Individual.OriginalRim.Marking M.diagram hb P (entry i).code)
    {F : Finset M.diagram.Face} {d : ℕ} (h : Bill M.diagram M.root F d) (hd : (entry i).debit≤d) : False := by
  obtain ⟨hf,hs⟩ := real_bill M.diagram M.root h
  apply excluded_original_row M hn hb P i hk mark
  apply pays M.diagram M.root hf
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by norm_num)).trans hs

end
end DiskCovering.N30.Lower.B16.Individual.StarPayments
