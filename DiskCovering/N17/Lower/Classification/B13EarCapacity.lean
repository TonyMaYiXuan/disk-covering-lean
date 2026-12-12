module

public import DiskCovering.N17.Lower.Classification.B13EarGeometry

@[expose] public section

/-! Zero- and one-guard B13 ears are excluded directly on the actual
supported cycle.  All other owners remain in the responsibility sum;
the proof does not assume there are no additional ears. -/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Basic.AngleIncrement
open scoped BigOperators Classical

noncomputable section

namespace PreparedCover

variable {ρ : ℝ} (G : PreparedCover ρ)

def earOwners (i : Fin G.boundary.count) : Finset (Fin G.boundary.count) :=
  {i,G.next i,G.next (G.next i)}

theorem earOwners_card (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (G.earOwners i).card=3 := by
  have hab : i≠G.next i := (G.next_ne i).symm
  have hbc : G.next i≠G.next (G.next i) := (G.next_ne (G.next i)).symm
  have hac : i≠G.next (G.next i) := by
    intro h
    exact hear.1 (congrArg G.boundary.owner h)
  simp [earOwners,hab,hbc,hac]

theorem earOwners_sum (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (∑ j∈G.earOwners i,G.arc j)=G.earArc i := by
  have hab : i≠G.next i := (G.next_ne i).symm
  have hbc : G.next i≠G.next (G.next i) := (G.next_ne (G.next i)).symm
  have hac : i≠G.next (G.next i) := by
    intro h
    exact hear.1 (congrArg G.boundary.owner h)
  simp [earOwners,earArc,hab,hbc,hac,add_assoc]

theorem selected_finset_arc_lower (T : Finset (Fin G.boundary.count))
    (M : Nat) (hB : G.boundary.count≤T.card+M) :
    1-(M:ℝ)*arcTurnCap≤∑ j∈T,G.arc j := by
  let other := Finset.univ\T
  have hcard : other.card≤M := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
    simp only [Finset.card_fin]
    omega
  have hcardR : (other.card:ℝ)≤M := by exact_mod_cast hcard
  have hsum : (∑ j∈other,G.arc j)≤(M:ℝ)*arcTurnCap := by
    calc
      _ ≤ ∑ _j∈other,arcTurnCap :=
        Finset.sum_le_sum (fun j _ => (G.arc_lt_cap j).le)
      _ = (other.card:ℝ)*arcTurnCap := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (by norm_num [arcTurnCap])
  have hsplit : (∑ j∈other,G.arc j)+(∑ j∈T,G.arc j)=1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ T)]
    exact G.arc_sum
  linarith

end PreparedCover

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

theorem thirteen_length (hB : G.boundary.count=13) : S.cycle.length=4 := by
  have hsum := G.counts_sum
  have hi := S.length_eq_inner
  change G.boundary.count+G.innerCount=17 at hsum
  omega

theorem unit_capacity_on (T : Finset (Fin S.cycle.length)) :
    (∑ j∈T,|S.toLocal.increment j|)≤
      2*Real.pi*((T.card:ℝ)*(291/1000)-∑ j∈T,G.arc (S.support j)) := by
  have hsingle (j : Fin S.cycle.length) :
      |S.toLocal.increment j|≤2*Real.pi*(291/1000-G.arc (S.support j)) := by
    have h := S.toLocal.actual_F1 j
    change |S.toLocal.increment j|≤
      2*Real.pi*(2908621/10000000-G.arc (S.support j)) at h
    nlinarith [Real.pi_pos]
  have hsum := Finset.sum_le_sum (fun j (_ : j∈T) => hsingle j)
  have hform : (∑ j∈T,2*Real.pi*(291/1000-G.arc (S.support j)))=
      2*Real.pi*((T.card:ℝ)*(291/1000)-∑ j∈T,G.arc (S.support j)) := by
    rw [←Finset.mul_sum,Finset.sum_sub_distrib]
    simp
  rwa [hform] at hsum

theorem zero_guard_ear_impossible (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i)
    (hn : ∀ j : Fin S.cycle.length,S.support j∉G.earOwners i) : False := by
  let guards := Finset.univ.image S.support
  have hinj := S.support_injective_B13 hB
  have hlen := S.thirteen_length hB
  have hcard : guards.card=4 := by
    simp only [guards,Finset.card_image_of_injective _ hinj,Finset.card_fin,hlen]
  have hd : Disjoint guards (G.earOwners i) := by
    apply Finset.disjoint_left.mpr
    intro g hg he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    exact hn j he
  have hcount : (guards∪G.earOwners i).card=7 := by
    rw [Finset.card_union_of_disjoint hd,hcard,G.earOwners_card i hear]
  have hselected := G.selected_finset_arc_lower (guards∪G.earOwners i) 6 (by omega)
  have himage : (∑ g∈guards,G.arc g)=∑ j : Fin S.cycle.length,G.arc (S.support j) :=
    Finset.sum_image hinj.injOn
  rw [Finset.sum_union hd,himage,G.earOwners_sum i hear] at hselected
  have hcap := S.unit_capacity_on Finset.univ
  simp only [Finset.card_fin,hlen,Nat.cast_ofNat] at hcap
  have harc := (G.thirteen_ear_arc_bounds hB i hear).2
  have hbudget : (4:ℝ)*(291/1000)-(∑ j : Fin S.cycle.length,G.arc (S.support j))<1 := by
    norm_num [arcTurnCap] at hselected
    linarith
  have habs : |S.toLocal.angleSum|≤∑ j : Fin S.cycle.length,|S.toLocal.increment j| :=
    Finset.abs_sum_le_sum_abs _ _
  apply S.excludes_of_capacity
  change |S.toLocal.angleSum|<2*Real.pi
  exact (habs.trans hcap).trans_lt (by nlinarith [Real.pi_pos])

theorem one_guard_ear_impossible (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (j : Fin S.cycle.length)
    (hj : S.support j∈G.earOwners i)
    (hn : ∀ k : Fin S.cycle.length,k≠j→S.support k∉G.earOwners i) : False := by
  let rest : Finset (Fin S.cycle.length) := Finset.univ.erase j
  let guards := rest.image S.support
  have hinj := S.support_injective_B13 hB
  have hlen := S.thirteen_length hB
  have hrest : rest.card=3 := by simp [rest,hlen]
  have hcard : guards.card=3 := by
    rw [Finset.card_image_of_injective _ hinj]
    exact hrest
  have hd : Disjoint guards (G.earOwners i) := by
    apply Finset.disjoint_left.mpr
    intro g hg he
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    exact hn k (Finset.mem_erase.mp hk).1 he
  have hcount : (guards∪G.earOwners i).card=6 := by
    rw [Finset.card_union_of_disjoint hd,hcard,G.earOwners_card i hear]
  have hselected := G.selected_finset_arc_lower (guards∪G.earOwners i) 7 (by omega)
  have himage : (∑ g∈guards,G.arc g)=∑ k∈rest,G.arc (S.support k) :=
    Finset.sum_image hinj.injOn
  rw [Finset.sum_union hd,himage,G.earOwners_sum i hear] at hselected
  obtain ⟨f,hf⟩ := G.thirteen_ear_face_exists hB i hear
  have hmid := G.true_ear_middle_not_guard S i f hf j
  have hQ := G.thirteen_ear_Q_conditions hB i hear
  have hqrod : DiskCovering.N17.Lower.Classification.ActualPrice.RadialConditions .q (G.earArc i)
      ‖pointComplex (G.centers (G.boundary.owner (S.support j)))‖ := by
    simp only [DiskCovering.N17.Lower.Classification.PreparedCover.earOwners,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with h | h | h
    · simpa only [h] using hQ.1
    · exact (hmid h).elim
    · simpa only [h] using hQ.2
  have hq := S.q_unit_increment j (G.thirteen_ear_arc_bounds hB i hear) hqrod
  have hcap := S.unit_capacity_on rest
  rw [hrest] at hcap
  norm_num only [Nat.cast_ofNat] at hcap
  have hsplit := Finset.sum_erase_add Finset.univ (fun k => |S.toLocal.increment k|)
    (Finset.mem_univ j)
  have habs : |S.toLocal.angleSum|≤∑ k : Fin S.cycle.length,|S.toLocal.increment k| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsum : |S.toLocal.angleSum|≤
      2*Real.pi*((3:ℝ)*(291/1000)+441/1000-G.earArc i-∑ k∈rest,G.arc (S.support k)) := by
    change (∑ k∈rest,|S.toLocal.increment k|)+|S.toLocal.increment j|=
      ∑ k : Fin S.cycle.length,|S.toLocal.increment k| at hsplit
    nlinarith
  have hbudget : (3:ℝ)*(291/1000)+441/1000-G.earArc i-
      (∑ k∈rest,G.arc (S.support k))<1 := by
    norm_num [arcTurnCap] at hselected
    linarith
  apply S.excludes_of_capacity
  change |S.toLocal.angleSum|<2*Real.pi
  exact hsum.trans_lt (by nlinarith [Real.pi_pos])

theorem ear_two_guards (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    ∃ j k : Fin S.cycle.length,j≠k ∧
      S.support j∈G.earOwners i ∧ S.support k∈G.earOwners i := by
  by_cases he : ∃ j : Fin S.cycle.length,S.support j∈G.earOwners i
  · obtain ⟨j,hj⟩ := he
    by_cases he' : ∃ k : Fin S.cycle.length,k≠j ∧ S.support k∈G.earOwners i
    · obtain ⟨k,hkj,hk⟩ := he'
      exact ⟨j,k,hkj.symm,hj,hk⟩
    · exact False.elim (S.one_guard_ear_impossible hB i hear j hj
        (fun k hkj hk => he' ⟨k,hkj,hk⟩))
  · exact False.elim (S.zero_guard_ear_impossible hB i hear (fun j hj => he ⟨j,hj⟩))

/-- Every remaining ear has both endpoints among the four actual guards.
Its skipped middle is absent from all inner-incident faces. -/
theorem ear_endpoints_guards (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) :
    (∃ j : Fin S.cycle.length,S.support j=i) ∧
    (∃ j : Fin S.cycle.length,S.support j=G.next (G.next i)) := by
  obtain ⟨j,k,hjk,hj,hk⟩ := S.ear_two_guards hB i hear
  obtain ⟨f,hf⟩ := G.thirteen_ear_face_exists hB i hear
  have hjm := G.true_ear_middle_not_guard S i f hf j
  have hkm := G.true_ear_middle_not_guard S i f hf k
  have hinj := S.support_injective_B13 hB
  simp only [DiskCovering.N17.Lower.Classification.PreparedCover.earOwners,Finset.mem_insert,Finset.mem_singleton] at hj hk
  rcases hj with hj | hj | hj <;> rcases hk with hk | hk | hk
  all_goals first
    | exact False.elim (hjm hj)
    | exact False.elim (hkm hk)
    | exact False.elim (hjk (hinj (hj.trans hk.symm)))
    | exact ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    | exact ⟨⟨k,hk⟩,⟨j,hj⟩⟩

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
