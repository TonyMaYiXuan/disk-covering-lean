module

public import DiskCovering.N23.Lower.Classification.SharedEarShadow
public import DiskCovering.N23.Lower.Classification.R1IncompleteNormalCollision
public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion

@[expose] public section

/-! A true repeated pair of normal faces is merged before the new
shared-ear prices are summed. The existing same-arc comparison
H₀ ≤ N + 1/15 supplies the merged price. The exact repeated-owner
deficit cancels the second occurrence of that same original arc. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

def sharedShadowCost (hz : ShellNeighbors D S) (c : Charge D S) : ℝ :=
  (match c with
    | .inl _ => 2063 / 10000
    | .inr _ => 73 / 400) - (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)

private theorem sum_le_drop_pair {α : Type*} [Fintype α] [DecidableEq α]
    (v b : α → ℝ) (i j : α) (hij : i ≠ j) {ε : ℝ}
    (hrest : ∀ k, k ≠ i → k ≠ j → v k ≤ b k)
    (hpair : v i + v j ≤ b i + ε) :
    (∑ k : α, v k) ≤ (∑ k : α, b k) - b j + ε := by
  have hj : j ∈ (Finset.univ : Finset α).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hvi := Finset.sum_erase_add (Finset.univ : Finset α) v (Finset.mem_univ i)
  have hvj := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) v hj
  have hbi := Finset.sum_erase_add (Finset.univ : Finset α) b (Finset.mem_univ i)
  have hbj := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) b hj
  have hsum := Finset.sum_le_sum (s := ((Finset.univ : Finset α).erase i).erase j)
    (fun k hk => hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1)
  linarith only [hvi, hvj, hbi, hbj, hsum, hpair]

namespace NormalPair
variable {D S} (P : NormalPair D S)

theorem shared_zero_price (hz : ShellNeighbors D S) :
    edgeTurn D S P.left.val + edgeTurn D S P.right.val ≤
      sharedShadowCost D S hz (.inl P.left) + 1/15 := by
  have hnet := P.net_bound (η := 0)
    (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
  simp only [zero_mul, sub_zero] at hnet
  change edgeTurn D S P.left.val + edgeTurn D S P.right.val ≤
    DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value 0 P.arc at hnet
  have hcompare := DiskCovering.N23.Lower.Geometry.RepeatedOwnerNormalComparison.zero_repeated_le_normal
    P.physical_arc
  have hnormal : pricedEnvelope .E U 0 P.arc =
      DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal P.arc := by
    rw [pricedEnvelope, DiskCovering.N23.Lower.Geometry.R1ClusterCoupledConcavity.zero_envelopeProfile_eq P.radial_gt_three]
    simp only [DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal, basicCapacity, DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span, Nat.cast_one]
  rw [hnormal] at hcompare
  have hprice := DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_affine P.physical_arc
  change edgeTurn D S P.left.val + edgeTurn D S P.right.val ≤
    2063/10000 - P.arc + 1/15
  linarith only [hnet, hcompare, hprice]

end NormalPair

private theorem shared_patch_turn (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) :
    edgeTurn D S f.val ≤ ∑ j : Fin 2, sharedShadowCost D S hz (.inr (f,j)) := by
  have hp := shared_short_patch_shadow D S hz f hf
  have h0 := DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,0))
  have h1 := DiskCovering.N23.Lower.Geometry.SharedEarShadow.port_affine (portArc_mem D S hz (f.val,1))
  have ht := edgeTurn_le_edgeView D S f.val
  simp only [Fin.sum_univ_two]
  change edgeTurn D S f.val ≤
    (73/400 - portArc D S hz (f.val,0)) + (73/400 - portArc D S hz (f.val,1))
  linarith only [hp, h0, h1, ht]

theorem shared_normal_pair_demand (hz : ShellNeighbors D S) (P : NormalPair D S)
    (hshort : ∀ f : PatchFace D S, ShortPatch D S hz f) :
    1 ≤ (∑ c : Charge D S, sharedShadowCost D S hz c) -
      sharedShadowCost D S hz (.inl P.right) + 1/15 := by
  have hN := sum_le_drop_pair
    (fun n : NormalFace D S => edgeTurn D S n.val)
    (fun n : NormalFace D S => sharedShadowCost D S hz (.inl n))
    P.left P.right P.left_ne_right
    (fun n _ _ => (edgeTurn_le_edgeView D S n.val).trans
      ((shared_normal_shadow D S n).trans
        (DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal_affine (D.physical_arc _))))
    (P.shared_zero_price hz)
  have hP := Finset.sum_le_sum (s := (Finset.univ : Finset (PatchFace D S)))
    (fun f _ => shared_patch_turn D S hz f (hshort f))
  have hd := edgeTurn_sum D S hz
  rw [sum_faces D S] at hd
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  linarith only [hd, hN, hP]

theorem b14_shared_normal_pair_budget
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hq : D.outsideCentral.card = 0) (hz : ShellNeighbors D S)
    (P : NormalPair D S)
    (hshort : ∀ f : PatchFace D S, ShortPatch D S hz f) :
    1 ≤ ((Fintype.card (NormalFace D S) : ℝ)-1)*(2063/10000) +
      2*(Fintype.card (PatchFace D S) : ℝ)*(73/400)-1 +
      (15-(Fintype.card (Charge D S) : ℝ))*(gapCap : ℝ) + 1/15 := by
  have hne : (Sum.inl P.left : Charge D S) ≠ .inl P.right :=
    fun h => P.left_ne_right (Sum.inl.inj h)
  have he : chargeOwner D S hz (.inl P.left) = chargeOwner D S hz (.inl P.right) :=
    P.repeated
  have hrepeat := selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    (.inl P.left) (.inl P.right) hne he
  have h := shared_normal_pair_demand D S hz P hshort
  have ha := selected_deficit_bound D S hz
  rw [hB, hrepeat] at ha
  simp only [ownerDeficit, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat] at ha
  have hconst : (∑ c : Charge D S, match c with
      | .inl _ => (2063/10000 : ℝ)
      | .inr _ => (73/400 : ℝ)) =
      (Fintype.card (NormalFace D S) : ℝ)*(2063/10000) +
        2*(Fintype.card (PatchFace D S) : ℝ)*(73/400) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [sharedShadowCost, Finset.sum_sub_distrib] at h
  rw [hconst] at h
  linarith only [h, ha]

theorem r1_at_most_six_root_normal_pair_excludes
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree ≤ 6) (P : NormalPair D S) : False := by
  let hsn := single_deep_shell_neighbors D S hz
  have hc := r1_charge_count_eq_eight D S hB hs hz hq
  have hp := r1_full_charge_degree_patch_identity D S hz hc
  have hn := charge_card D S
  have hpr : (2 : ℝ) ≤ Fintype.card (PatchFace D S) := by
    exact_mod_cast (show 2 ≤ Fintype.card (PatchFace D S) by omega)
  have hnr : (Fintype.card (NormalFace D S) : ℝ) +
      2*(Fintype.card (PatchFace D S) : ℝ) = 8 := by
    exact_mod_cast (show Fintype.card (NormalFace D S) +
      2*Fintype.card (PatchFace D S) = 8 by omega)
  have hb := b14_shared_normal_pair_budget D S hB hs hq hsn P
    (r1_all_patches_short D S hB hs hz hq)
  rw [hc] at hb
  norm_num [gapCap, -Fintype.card_subtype_compl] at hb
  nlinarith only [hb, hpr, hnr]

theorem r1_at_most_six_root_normal_owner_injective
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree ≤ 6) :
    Function.Injective (fun n : NormalFace D S =>
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)) := by
  intro f g he
  by_contra hne
  obtain ⟨P, _⟩ := normalPair_of_collision_b14 D S
    (single_deep_shell_neighbors D S hz) hB hq f g hne he
  exact r1_at_most_six_root_normal_pair_excludes D S hB hs hz hq hd P

def normalFaceOfEdge (i : Fin D.centralBoundary.size) (hi : normalEdge D S i) :
    NormalFace D S := ⟨⟨D.centralBoundary.insideFace i, hi⟩, i, rfl⟩

theorem normalFaceOfEdge_index (i : Fin D.centralBoundary.size)
    (hi : normalEdge D S i) :
    normalIndex D S (normalFaceOfEdge D S i hi).val
      (normalFaceOfEdge D S i hi).property = i := by
  exact normal_index_unique D S
    (normalIndex_normal D S (normalFaceOfEdge D S i hi).val
      (normalFaceOfEdge D S i hi).property) hi
    (normalIndex_face D S (normalFaceOfEdge D S i hi).val
      (normalFaceOfEdge D S i hi).property)

theorem r1_at_most_six_zero_three_roots_excludes
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree ≤ 6) (i : Fin D.centralBoundary.size)
    (hi : D.fanLength i = 0)
    (hp : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex ((finRotate D.centralBoundary.size).symm i)))
    (hm : VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i))
    (hn : VoronoiAdjacent D.center S.site
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) : False := by
  let p := (finRotate D.centralBoundary.size).symm i
  have hleft : normalEdge D S p := both_neighbors_normal D S p hp (by
    simpa only [p, Equiv.apply_symm_apply] using hm)
  have hright : normalEdge D S i := both_neighbors_normal D S i hm hn
  let P : NormalPair D S :=
    { left := normalFaceOfEdge D S p hleft
      right := normalFaceOfEdge D S i hright
      adjacent := by
        rw [normalFaceOfEdge_index, normalFaceOfEdge_index]
        exact ((finRotate D.centralBoundary.size).apply_symm_apply i).symm
      repeated := by
        rw [normalFaceOfEdge_index, normalFaceOfEdge_index]
        exact (D.fan_zero_iff_support_repeat hq i).mp hi }
  exact r1_at_most_six_root_normal_pair_excludes D S hB hs hz hq hd P

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
