module

public import DiskCovering.N17.Lower.Classification.B13TwoGuardGeometry
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

@[expose] public section

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.Basic.AngleIncrement DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators Classical

noncomputable section

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G)

/-- The whole two-edge block has price .641; the other two original
support edges have unit F price .291.  With all thirteen responsibility
arcs retained, their total strict capacity is at most .995 turns. -/
theorem two_guard_ear_impossible (hB : G.boundary.count=13)
    (i : Fin G.boundary.count) (hear : G.IsEar i) (j : Fin S.cycle.length)
    (hends : (S.support j=i ∧ S.support (finRotate S.cycle.length j)=G.next (G.next i)) ∨
      (S.support j=G.next (G.next i) ∧ S.support (finRotate S.cycle.length j)=i))
    (f : G.Face) (hb : G.boundary.owner (S.support j)∈f.val)
    (hc : G.boundary.owner (S.support (finRotate S.cycle.length j))∈f.val)
    (hv : S.cycle.vertex (finRotate S.cycle.length j)∈f.val) : False := by
  let k := finRotate S.cycle.length j
  let rest : Finset (Fin S.cycle.length) := (Finset.univ.erase j).erase k
  let guards := rest.image S.support
  have hinj := S.support_injective_B13 hB
  have hlen := S.thirteen_length hB
  have hjk : j≠k := (rotate_ne (by have:=S.length_ge_three; omega) j).symm
  have hk : k∈(Finset.univ.erase j : Finset (Fin S.cycle.length)) := by simp [hjk.symm]
  have hrest : rest.card=2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hk]
    simp [hlen]
  have hcard : guards.card=2 := by
    rw [Finset.card_image_of_injective _ hinj]
    exact hrest
  obtain ⟨ear,hface⟩ := G.thirteen_ear_face_exists hB i hear
  have hrestOutside : ∀ t∈rest,S.support t∉G.earOwners i := by
    intro t ht htEar
    have htk : t≠k := (Finset.mem_erase.mp ht).1
    have htj : t≠j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have hmid := G.true_ear_middle_not_guard S i ear hface t
    simp only [DiskCovering.N17.Lower.Classification.PreparedCover.earOwners,Finset.mem_insert,Finset.mem_singleton] at htEar
    rcases hends with ⟨hj,hk⟩ | ⟨hj,hk⟩
    all_goals
      rcases htEar with htEar | htEar | htEar
      all_goals first
        | exact hmid htEar
        | exact htj (hinj (htEar.trans hj.symm))
        | exact htk (hinj (htEar.trans hk.symm))
  have hd : Disjoint guards (G.earOwners i) := by
    apply Finset.disjoint_left.mpr
    intro g hg he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hg
    exact hrestOutside t ht he
  have hcount : (guards∪G.earOwners i).card=5 := by
    rw [Finset.card_union_of_disjoint hd,hcard,G.earOwners_card i hear]
  have hselected := G.selected_finset_arc_lower (guards∪G.earOwners i) 8 (by omega)
  have himage : (∑ g∈guards,G.arc g)=∑ t∈rest,G.arc (S.support t) :=
    Finset.sum_image hinj.injOn
  rw [Finset.sum_union hd,himage,G.earOwners_sum i hear] at hselected
  have hblock := S.two_guard_ear_price hB i hear j hends f hb hc hv
  have hrestCap := S.unit_capacity_on rest
  rw [hrest] at hrestCap
  norm_num only [Nat.cast_ofNat] at hrestCap
  have hsplit₁ := Finset.sum_erase_add Finset.univ S.toLocal.increment (Finset.mem_univ j)
  have hsplit₂ := Finset.sum_erase_add (Finset.univ.erase j) S.toLocal.increment hk
  have hsplit : S.toLocal.angleSum=
      (∑ t∈rest,S.toLocal.increment t)+(S.toLocal.increment j+S.toLocal.increment k) := by
    change (∑ t∈Finset.univ.erase j,S.toLocal.increment t)+S.toLocal.increment j=
      S.toLocal.angleSum at hsplit₁
    change (∑ t∈rest,S.toLocal.increment t)+S.toLocal.increment k=
      ∑ t∈Finset.univ.erase j,S.toLocal.increment t at hsplit₂
    linarith
  have htriangle : |S.toLocal.angleSum|≤
      (∑ t∈rest,|S.toLocal.increment t|)+|S.toLocal.increment j+S.toLocal.increment k| := by
    rw [hsplit]
    have hsum := Finset.abs_sum_le_sum_abs (f := S.toLocal.increment) rest
    have habs := abs_add_le (∑ t∈rest,S.toLocal.increment t)
      (S.toLocal.increment j+S.toLocal.increment k)
    linarith
  have hcap : |S.toLocal.angleSum|≤
      2*Real.pi*((2:ℝ)*(291/1000)+641/1000-G.earArc i-∑ t∈rest,G.arc (S.support t)) := by
    change |S.toLocal.increment j+S.toLocal.increment k|≤
      2*Real.pi*(641/1000-G.earArc i) at hblock
    nlinarith
  have hbudget : (2:ℝ)*(291/1000)+641/1000-G.earArc i-
      (∑ t∈rest,G.arc (S.support t))<1 := by
    norm_num [arcTurnCap] at hselected
    linarith
  apply S.excludes_of_capacity
  change |S.toLocal.angleSum|<2*Real.pi
  exact hcap.trans_lt (by nlinarith [Real.pi_pos])

end SupportedCycle
end
end DiskCovering.N17.Lower.Classification
