module

public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafAllocation
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.StarPackets

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint
open Root (radius)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven Classification.UnifiedKernels
open scoped BigOperators Classical

abbrev Fee := ℕ × ℚ

def shellFloor (r : Fee) : ℚ := (r.1:ℚ)/65536

def weightQ : ℚ := 9078243/6250000

def settles (rows : List Fee) (k cap a b c d : ℚ) : Bool :=
  match OneDeep.Eleven.Scalar.jointBudget k a b c d with
  | none => false
  | some base => rows.any fun r => decide (shellFloor r ≤ c ∧ base + weightQ*r.2 ≤ cap)

def check (rows : List Fee) (k cap : ℚ) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | fuel, a, b, c, d =>
    let low := max c (a-2)
    let high := min b (d+2)
    if decide (d+2<a) || settles rows k cap a high low d then true
    else match fuel with
      | 0 => false
      | n+1 =>
        if high-a ≥ d-low then
          let mid := (a+high)/2
          check rows k cap n a mid low d && check rows k cap n mid high low d
        else
          let mid := (low+d)/2
          check rows k cap n a high low mid && check rows k cap n a high mid d

private theorem settles_sound {rows : List Fee} {k cap a b c d : ℚ} {o t source : ℝ}
    (op : 0 < o) (tp : 0 < t) (ob : o ∈ Set.Icc (a:ℝ) (b:ℝ))
    (tb : t ∈ Set.Icc (c:ℝ) (d:ℝ))
    (prices : ∀ r ∈ rows, (shellFloor r:ℝ) ≤ t → source ≤ (r.2:ℝ))
    (ok : settles rows k cap a b c d = true) :
    endpointFee o t + OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.rings t + OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.outerRings o/k +
      (weightQ:ℝ)*source ≤ (cap:ℝ) := by
  cases hx : OneDeep.Eleven.Scalar.jointBudget k a b c d with
  | none => simp [settles, hx] at ok
  | some fee =>
    obtain ⟨r, member, paid⟩ := List.any_eq_true.mp (by simpa only [settles,hx] using ok)
    have cert : shellFloor r ≤ c ∧ fee + weightQ*r.2 ≤ cap := of_decide_eq_true paid
    have lower : (shellFloor r:ℝ) ≤ (c:ℝ) := by exact_mod_cast cert.1
    have total : (fee:ℝ) + (weightQ:ℝ)*(r.2:ℝ) ≤ (cap:ℝ) := by exact_mod_cast cert.2
    exact (add_le_add (OneDeep.Eleven.Scalar.jointBudget_sound op tp ob tb hx)
      (mul_le_mul_of_nonneg_left (prices r member (lower.trans tb.1))
        (by norm_num [weightQ] : (0:ℝ) ≤ (weightQ:ℝ)))).trans total

/-- The original connecting rod clips both axes at every division of the rectangle. -/
theorem sound {rows : List Fee} {k cap a b c d : ℚ} {o t source : ℝ}
    (op : 0 < o) (tp : 0 < t) (rod : o ≤ t+2)
    (prices : ∀ r ∈ rows, (shellFloor r:ℝ) ≤ t → source ≤ (r.2:ℝ))
    (fuel : ℕ) (ob : o ∈ Set.Icc (a:ℝ) (b:ℝ)) (tb : t ∈ Set.Icc (c:ℝ) (d:ℝ))
    (ok : check rows k cap fuel a b c d = true) :
    endpointFee o t + OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.rings t + OneDeep.Eleven.Scalar.amount OneDeep.Eleven.Scalar.outerRings o/k +
      (weightQ:ℝ)*source ≤ (cap:ℝ) := by
  induction fuel generalizing a b c d with
  | zero =>
    have yes : (decide (d+2<a) || settles rows k cap a (min b (d+2)) (max c (a-2)) d) = true := by
      by_contra bad
      simp [check,bad] at ok
    rcases Bool.or_eq_true_iff.mp yes with impossible | paid
    · have gap : (d:ℝ)+2 < (a:ℝ) := by exact_mod_cast (of_decide_eq_true impossible : d+2<a)
      linarith only [gap, rod, ob.1, tb.2]
    · have hi : o ≤ ((min b (d+2):ℚ):ℝ) := by
        push_cast; exact le_min ob.2 (by linarith only [rod,tb.2])
      have lo : (((max c (a-2)):ℚ):ℝ) ≤ t := by
        push_cast; exact max_le tb.1 (by linarith only [rod,ob.1])
      exact settles_sound op tp ⟨ob.1,hi⟩ ⟨lo,tb.2⟩ prices paid
  | succ n ih =>
    have hi : o ≤ ((min b (d+2):ℚ):ℝ) := by
      push_cast; exact le_min ob.2 (by linarith only [rod,tb.2])
    have lo : (((max c (a-2)):ℚ):ℝ) ≤ t := by
      push_cast; exact max_le tb.1 (by linarith only [rod,ob.1])
    simp only [check] at ok
    split at ok
    next yes =>
      rcases Bool.or_eq_true_iff.mp yes with impossible | paid
      · have gap : (d:ℝ)+2 < (a:ℝ) := by exact_mod_cast (of_decide_eq_true impossible : d+2<a)
        linarith only [gap, rod, ob.1, tb.2]
      · exact settles_sound op tp ⟨ob.1,hi⟩ ⟨lo,tb.2⟩ prices paid
    next =>
      split at ok
      next =>
        have halves := Bool.and_eq_true_iff.mp ok
        rcases le_total o ((((a+min b (d+2))/2:ℚ):ℝ)) with l | r
        · exact ih ⟨ob.1,l⟩ ⟨lo,tb.2⟩ halves.1
        · exact ih ⟨r,hi⟩ ⟨lo,tb.2⟩ halves.2
      next =>
        have halves := Bool.and_eq_true_iff.mp ok
        rcases le_total t ((((max c (a-2)+d)/2:ℚ):ℝ)) with l | r
        · exact ih ⟨ob.1,hi⟩ ⟨lo,l⟩ halves.1
        · exact ih ⟨ob.1,hi⟩ ⟨r,tb.2⟩ halves.2

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The original deep-neighbor distance realizes the eccentricity interval of this price. -/
theorem source_price {z : Fin M.diagram.m} (single : deepSites M.diagram.center = {z})
    (j : Fin P.size) (r : Classification.UnifiedKernels.StarPackets.Source) (valid : r.accept = true) (nonneg : 0 ≤ r.limit)
    (base : (r.radius:ℝ) ≤ rad M P j) : sourceBill M P z j ≤ (r.limit:ℝ) := by
  let S := scaledSite M.diagram (P.vertex j)
  let Z := scaledSite M.diagram z
  by_cases hit : j ∈ near M.diagram P z
  · have nz := neighbor_range M.diagram z (P.vertex j) (Finset.mem_filter.mp hit).2
    have left := length_vsub_triangle S Z (0,0)
    rw [length_vsub_zero, length_vsub_zero] at left
    have right := length_vsub_triangle S (0,0) Z
    rw [length_vsub_zero, length_vsub_swap (0,0) Z, length_vsub_zero] at right
    have zz := z_bound M single
    change length Z ≤ E at zz
    have ecc : (length S - length (vsub S Z))^2 ≤ (Classification.UnifiedKernels.StarPackets.E:ℝ)^2 := by
      have lower : -(length Z) ≤ length S - length (vsub S Z) := by linarith only [right]
      have upper : length S - length (vsub S Z) ≤ length Z := by linarith only [left]
      have square := mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr lower)
      have bound := pow_le_pow_left₀ (length_nonneg Z) zz 2
      have eq : (Classification.UnifiedKernels.StarPackets.E:ℝ) = E := by norm_num [Classification.UnifiedKernels.StarPackets.E,E]
      rw [eq]
      nlinarith only [square,bound]
    have moved := r.moved valid base nz.1 nz.2 ecc
    simp only [sourceBill, ite_eq_left hit]
    simpa only [endCap, Classification.UnifiedKernels.StarPackets.b, Classification.UnifiedKernels.StarPackets.c, Classification.UnifiedKernels.StarPackets.E, b,c,E,
      Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] using moved
  · simp only [sourceBill, ite_eq_right hit]
    exact_mod_cast nonneg

end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafJoint
