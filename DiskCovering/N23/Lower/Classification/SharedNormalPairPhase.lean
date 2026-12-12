module

public import DiskCovering.N23.Lower.Classification.SharedEarNormalPair
public import DiskCovering.N23.Lower.Classification.SharedEarPhase
public import DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice

@[expose] public section

/-! Shared-ear phase pricing with one actual repeated normal pair.
The pair retains its original signed turn and both original root phases.
Its common owner is counted once by the exact repeated-deficit identity. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section

variable (D : StrictVoronoiCover) (S : OriginStar D)

def sharedPhaseCost (hz : ShellNeighbors D S) (normal port price : ℝ)
    (c : Charge D S) : ℝ :=
  (match c with | .inl _ => normal | .inr _ => port) -
    price*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)

private theorem sum_drop_pair {α : Type*} [Fintype α] [DecidableEq α]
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

theorem shared_normal_pair_phase_demand (hz : ShellNeighbors D S)
    (P : NormalPair D S) (hshort : ∀ f : PatchFace D S, ShortPatch D S hz f)
    {η arcPrice normal port merged : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hN : ∀ a ∈ physicalDomain U, pricedEnvelope .E U η a ≤ normal-arcPrice*a)
    (hP : ∀ a ∈ physicalDomain U, DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a ≤ port-arcPrice*a)
    (hH : ∀ a ∈ physicalDomain U,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value η a ≤ merged-arcPrice*a) :
    1 ≤ (∑ c : Charge D S, sharedPhaseCost D S hz normal port arcPrice c) -
      sharedPhaseCost D S hz normal port arcPrice (.inl P.right) + merged-normal +
      (2-(Fintype.card (PatchFace D S) : ℝ)/2)*η +
      (Fintype.card (PatchFace D S) : ℝ)*η^2/(16*(8/125 : ℝ)) := by
  have hnormal (n : NormalFace D S) :
      edgeTurn D S n.val-η*edgePhase D S n.val ≤
        sharedPhaseCost D S hz normal port arcPrice (.inl n) := by
    let o := D.supportOwner (normalIndex D S n.val n.property)
    have h₀ := normal_phase_shadow_at D S n (D.physical_arc o)
      (D.owner_radius_lower o) hη
    have h₁ := hN ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o) (D.physical_arc o)
    have h₂ := edgeTurn_le_edgeView D S n.val
    change edgeTurn D S n.val-η*edgePhase D S n.val ≤
      normal-arcPrice*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (normalIndex D S n.val n.property))
    linarith only [h₀, h₁, h₂]
  have hpair :
      (edgeTurn D S P.left.val-η*edgePhase D S P.left.val) +
      (edgeTurn D S P.right.val-η*edgePhase D S P.right.val) ≤
        sharedPhaseCost D S hz normal port arcPrice (.inl P.left) + (merged-normal) := by
    have h₀ := P.net_bound hη
    have h₁ := hH P.arc P.physical_arc
    change edgeTurn D S P.left.val+edgeTurn D S P.right.val-
      η*(edgePhase D S P.left.val+edgePhase D S P.right.val) ≤
        DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value η P.arc at h₀
    change (edgeTurn D S P.left.val-η*edgePhase D S P.left.val) +
      (edgeTurn D S P.right.val-η*edgePhase D S P.right.val) ≤
        normal-arcPrice*P.arc+(merged-normal)
    linarith only [h₀, h₁]
  have hn := sum_drop_pair
    (fun n : NormalFace D S => edgeTurn D S n.val-η*edgePhase D S n.val)
    (fun n : NormalFace D S => sharedPhaseCost D S hz normal port arcPrice (.inl n))
    P.left P.right P.left_ne_right (fun n _ _ => hnormal n) hpair
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (PatchFace D S)))
    (fun f _ => show edgeTurn D S f.val-η*edgePhase D S f.val ≤
      (∑ j : Fin 2, sharedPhaseCost D S hz normal port arcPrice (.inr (f,j))) -
        η/2+η^2/(16*(8/125 : ℝ)) from by
      have h₀ := short_patch_phase_price_at D S hz f (hshort f)
        (η:=η) (D.physical_arc _) (D.physical_arc _)
        (D.owner_radius_lower _) (D.owner_radius_lower _)
      have h₁ := hP _ (D.physical_arc (D.supportOwner (portEdge D S hz f.val 0)))
      have h₂ := hP _ (D.physical_arc (D.supportOwner (portEdge D S hz f.val 1)))
      have h₃ := edgeTurn_le_edgeView D S f.val
      simp only [Fin.sum_univ_two]
      change edgeTurn D S f.val-η*edgePhase D S f.val ≤
        (port-arcPrice*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz f.val 0))) +
        (port-arcPrice*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (portEdge D S hz f.val 1))) -
        η/2+η^2/(16*(8/125 : ℝ))
      linarith only [h₀, h₁, h₂, h₃])
  have hd := edgeTurn_sum D S hz
  have hb := mul_le_mul_of_nonneg_left (edgePhase_budget D S) hη.1
  rw [sum_faces D S] at hd hb
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hn hp
  linear_combination hn + hp + hb - hd

theorem b14_shared_normal_pair_phase_budget
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hq : D.outsideCentral.card = 0) (hz : ShellNeighbors D S)
    (P : NormalPair D S) (hshort : ∀ f : PatchFace D S, ShortPatch D S hz f)
    {η arcPrice normal port merged : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) (hprice : 0 ≤ arcPrice)
    (hN : ∀ a ∈ physicalDomain U, pricedEnvelope .E U η a ≤ normal-arcPrice*a)
    (hP : ∀ a ∈ physicalDomain U, DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a ≤ port-arcPrice*a)
    (hH : ∀ a ∈ physicalDomain U,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value η a ≤ merged-arcPrice*a) :
    1 ≤ ((Fintype.card (NormalFace D S) : ℝ)-2)*normal +
      2*(Fintype.card (PatchFace D S) : ℝ)*port+merged +
      (2-(Fintype.card (PatchFace D S) : ℝ)/2)*η +
      (Fintype.card (PatchFace D S) : ℝ)*η^2/(16*(8/125 : ℝ)) +
      arcPrice*((15-(Fintype.card (Charge D S) : ℝ))*(gapCap : ℝ)-1) := by
  have hne : (Sum.inl P.left : Charge D S) ≠ .inl P.right :=
    fun h => P.left_ne_right (Sum.inl.inj h)
  have hrepeat := selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    (.inl P.left) (.inl P.right) hne P.repeated
  have h := shared_normal_pair_phase_demand D S hz P hshort hη hN hP hH
  have ha := selected_deficit_bound D S hz
  rw [hB, hrepeat] at ha
  simp only [ownerDeficit, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat] at ha
  have hma := mul_le_mul_of_nonneg_left ha hprice
  have hconst : (∑ c : Charge D S, match c with
      | .inl _ => normal | .inr _ => port) =
      (Fintype.card (NormalFace D S) : ℝ)*normal +
        2*(Fintype.card (PatchFace D S) : ℝ)*port := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [sharedPhaseCost, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [hconst] at h
  nlinarith only [h, hma]

theorem r1_seven_root_normal_pair_excludes
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree = 7) (P : NormalPair D S) : False := by
  let hsn := single_deep_shell_neighbors D S hz
  have hc := r1_charge_count_eq_eight D S hB hs hz hq
  have hp := r1_full_charge_degree_patch_identity D S hz hc
  have hn := charge_card D S
  have hp1 : Fintype.card (PatchFace D S) = 1 := by omega
  have hn6 : Fintype.card (NormalFace D S) = 6 := by omega
  have hb := b14_shared_normal_pair_phase_budget D S hB hs hq hsn P
    (r1_all_patches_short D S hB hs hz hq)
    (by norm_num : (19/200 : ℝ) ∈ Set.Icc (0 : ℝ) (3/10))
    (by norm_num : (0 : ℝ) ≤ 99/100)
    (fun _ ha => DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice.normal_bound ha)
    (fun _ ha => DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice.port_bound ha)
    (fun _ ha => DiskCovering.N23.Lower.Geometry.SharedShadowRepeatedPrice.repeated_bound ha)
  rw [hc, hp1, hn6] at hb
  norm_num only [Nat.cast_ofNat, sub_self, sub_zero, one_mul, mul_one] at hb
  norm_num [gapCap] at hb

theorem r1_seven_root_normal_owner_injective
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree = 7) :
    Function.Injective (fun n : NormalFace D S =>
      chargeOwner D S (single_deep_shell_neighbors D S hz) (.inl n)) := by
  intro f g he
  by_contra hne
  obtain ⟨P, _⟩ := normalPair_of_collision_b14 D S
    (single_deep_shell_neighbors D S hz) hB hq f g hne he
  exact r1_seven_root_normal_pair_excludes D S hB hs hz hq hd P

theorem r1_seven_zero_three_roots_excludes
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hd : D.rootDegree = 7) (i : Fin D.centralBoundary.size)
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
  exact r1_seven_root_normal_pair_excludes D S hB hs hz hq hd P

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
