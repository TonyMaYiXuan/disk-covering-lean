module

public import DiskCovering.N17.Lower.Classification.B12FanBounds
public import DiskCovering.N17.Lower.Classification.ActiveRingRebase
public import DiskCovering.N17.Lower.Classification.ExpandedDomain
public import DiskCovering.N17.Lower.Geometry.FiniteIndexList
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

@[expose] public section

/-! Extract the enlarged B12 parameter from the actual mixed word.

The ear list is the increasing list of the actual ear edges in the
same outer cut as the actual fan word.  All original twelve owner labels
are recovered by the exact insertion-prefix formula.  No ear restriction
from the original 1,145-member domain is used in this construction.
-/

namespace DiskCovering.N17.Lower.Classification.B12Word
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N17.Lower.Geometry.FiniteIndexList DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift
open DiskCovering.N17.Lower.Classification.DirectCertificate
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G}
  (R : G.ActiveOuterRing) (hB : G.boundary.count=12)
  {N : S.NormalizedMixedWord (DiskCovering.N17.Lower.Classification.PreparedCover.ActiveOuterRing.toRingData G R hB)}
  (D : N.Reindexed)

def ears : Finset (Fin R.count) :=
  Finset.univ.filter (fun i => D.outerLabel i∈R.earEdges)

theorem mem_ears (i : Fin R.count) :
    i∈ears R hB D ↔ D.outerLabel i∈R.earEdges := by simp [ears]

theorem ears_card : (ears R hB D).card=R.earEdges.card := by
  classical
  apply Finset.card_bij (fun i _ => D.outerLabel i)
  · intro i hi
    exact (mem_ears R hB D i).mp hi
  · intro i hi j hj he
    exact D.outerLabel.injective he
  · intro j hj
    exact ⟨D.outerLabel.symm j,(mem_ears R hB D _).mpr
      (by simpa only [Equiv.apply_symm_apply] using hj),D.outerLabel.apply_symm_apply j⟩

def parameter : DiskCovering.N17.Lower.Classification.DirectCertificate.Parameter :=
  ⟨D.word.fanList,indices (ears R hB D)⟩

theorem parameter_fan_sum : (parameter R hB D).fan.sum=R.count :=
  D.word.fanList_sum

theorem parameter_ears_length : (parameter R hB D).ears.length=R.earEdges.card := by
  exact (indices_length (ears R hB D)).trans (ears_card R hB D)

theorem inner_length (_D : N.Reindexed) : S.cycle.length=5 := by
  have h := S.length_eq_inner
  change S.cycle.length=17-G.boundary.count at h
  rw [hB] at h
  omega

theorem parameter_mem : parameter R hB D∈DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain := by
  let E := ears R hB D
  let pred : ℕ → Bool := fun j => if h : j<R.count then decide ((⟨j,h⟩ : Fin R.count)∈E) else false
  have hfanSum : D.word.fanList.sum = R.count := D.word.fanList_sum
  have hlen : D.word.fanList.length=5 :=
    D.word.fanList_length.trans (inner_length R hB D)
  have hfan : ∀ k∈D.word.fanList,1≤k ∧ k≤4 := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    have hj' : j<S.cycle.length := List.mem_range.mp hj
    exact ⟨D.fan_positive_B12 hB ⟨j,hj'⟩,R.fan_le_four hB D ⟨j,hj'⟩⟩
  have hsum : D.word.fanList.sum+((List.range D.word.fanList.sum).filter pred).length=12 := by
    rw [hfanSum]
    change R.count+(indices E).length=12
    rw [indices_length,ears_card,R.count_add_earEdges,hB]
  have hm : 6≤D.word.fanList.sum ∧ D.word.fanList.sum≤12 := by
    rw [hfanSum]
    refine ⟨R.count_ge_six,?_⟩
    have hc := R.count_add_earEdges
    rw [hB] at hc
    omega
  have h := DiskCovering.N17.Lower.Classification.ExpandedDomain.physicalDomain_complete D.word.fanList pred hlen hfan hm hsum
  simpa only [parameter,hfanSum,DiskCovering.N17.Lower.Geometry.FiniteIndexList.indices,E,pred] using h

def start : Fin G.boundary.count := R.outer (D.outerLabel ⟨0,R.count_pos⟩)

def outer (i : ℕ) : Fin G.boundary.count := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner (start R hB D) i

def innerIndex (i : ℕ) : Fin S.cycle.length :=
  ⟨i%S.cycle.length,Nat.mod_lt _ (by have := S.length_ge_three; omega)⟩

def site (v : ℕ) : Fin 17 :=
  if v<12 then G.boundary.owner (outer R hB D v)
  else D.innerSite (innerIndex (S:=S) (v-12))

theorem site_outer (i : ℕ) (hi : i<12) :
    site R hB D i=G.boundary.owner (outer R hB D i) := by simp only [site,hi,ite_true]

theorem site_inner (j : Fin S.cycle.length) :
    site R hB D (12+j.val)=D.innerSite j := by
  have hi : innerIndex (S:=S) j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [site,show ¬12+j.val<12 by omega,ite_false,Nat.add_sub_cancel_left,hi]

theorem ears_rebase_prefix (k : ℕ) :
    ((ears R hB D).filter (fun e => e.val<k)).card =
      (((R.rebase hB D.outerLabel).earEdges).filter (fun e => e.val<k)).card := by
  classical
  let Q := R.rebase hB D.outerLabel
  let cast : Fin R.count ≃ Fin Q.count := finCongr (R.rebase_count hB D.outerLabel).symm
  apply Finset.card_bij (fun i _ => cast i)
  · intro i hi
    have hh := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨?_,hh.2⟩
    apply (R.rebase_ear hB D.outerLabel D.outerLabel_forward i).mpr
    exact (mem_ears R hB D i).mp hh.1
  · intro i hi j hj he
    exact cast.injective he
  · intro j hj
    have hh := Finset.mem_filter.mp hj
    refine ⟨cast.symm j,Finset.mem_filter.mpr ⟨?_,hh.2⟩,cast.apply_symm_apply j⟩
    apply (mem_ears R hB D _).mpr
    apply (R.rebase_ear hB D.outerLabel D.outerLabel_forward (cast.symm j)).mp
    change cast (cast.symm j) ∈ Q.earEdges
    rw [Equiv.apply_symm_apply]
    exact hh.1

theorem active_lt (j : ℕ) (hj : j<R.count) :
    active (parameter R hB D) j<12 := by
  have h := DiskCovering.N17.Lower.Geometry.FiniteIndexList.active_lt (ears R hB D) hj
  rw [ears_card,R.count_add_earEdges,hB] at h
  exact h

theorem ear_middle_lt {e : ℕ} (he : e∈(parameter R hB D).ears) :
    active (parameter R hB D) e+1<12 := by
  obtain ⟨he0,heE⟩ := DiskCovering.N17.Lower.Geometry.FiniteIndexList.mem_indices.mp he
  have h := DiskCovering.N17.Lower.Geometry.FiniteIndexList.ear_active_succ_lt heE
  rw [ears_card,R.count_add_earEdges,hB] at h
  exact h

/-- Exact inversion of ear insertion in the same actual outer cut. -/
theorem active_owner (j : Fin R.count) :
    outer R hB D (active (parameter R hB D) j.val)=R.outer (D.outerLabel j) := by
  apply Fin.ext
  have h := R.rebase_owner_formula hB D.outerLabel D.outerLabel_forward j
  change ((start R hB D).val+active (parameter R hB D) j.val)%G.boundary.count=_
  refine (show ((start R hB D).val+active (parameter R hB D) j.val)%G.boundary.count =
    ((start R hB D).val+j.val+
      (((R.rebase hB D.outerLabel).earEdges).filter (fun e => e.val<j.val)).card)%G.boundary.count from ?_).trans ?_
  swap
  · exact h.symm
  unfold DiskCovering.N17.Lower.Classification.DirectCertificate.active
  change ((start R hB D).val+(j.val+
    ((indices (ears R hB D)).filter (fun e => decide (e<j.val))).length))%G.boundary.count=_
  rw [DiskCovering.N17.Lower.Geometry.FiniteIndexList.filter_lt_length,ears_rebase_prefix]
  simp only [start,Nat.add_assoc]

theorem site_active (j : ℕ) :
    site R hB D (active (parameter R hB D) (j%R.count))=D.outerSite j := by
  rw [site_outer _ _ _ _ (active_lt R hB D _ (Nat.mod_lt _ R.count_pos))]
  rw [active_owner R hB D ⟨j%R.count,Nat.mod_lt _ R.count_pos⟩]
  rfl

theorem actual_ear {e : ℕ} (he : e∈(parameter R hB D).ears) :
    G.IsEar (outer R hB D (active (parameter R hB D) e)) := by
  obtain ⟨he0,heE⟩ := DiskCovering.N17.Lower.Geometry.FiniteIndexList.mem_indices.mp he
  rw [active_owner R hB D ⟨e,he0⟩]
  exact (R.earEdges_iff _).mp ((mem_ears R hB D _).mp heE)

theorem ear_middle_owner {e : ℕ} (_he : e∈(parameter R hB D).ears) :
    outer R hB D (active (parameter R hB D) e+1)=
      G.next (outer R hB D (active (parameter R hB D) e)) := by
  exact (DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift.owner_next _ _).trans (G.next_eq_finRotate _).symm

theorem ear_right_owner {e : ℕ} (he : e∈(parameter R hB D).ears) :
    outer R hB D (active (parameter R hB D) ((e+1)%R.count))=
      G.next (G.next (outer R hB D (active (parameter R hB D) e))) := by
  obtain ⟨he0,heE⟩ := DiskCovering.N17.Lower.Geometry.FiniteIndexList.mem_indices.mp he
  rw [active_owner R hB D ⟨(e+1)%R.count,Nat.mod_lt _ R.count_pos⟩,
    active_owner R hB D ⟨e,he0⟩]
  have hnext : (⟨(e+1)%R.count,Nat.mod_lt _ R.count_pos⟩ : Fin R.count)=
      finRotate R.count ⟨e,he0⟩ := by
    apply Fin.ext
    simp only [finRotate_val]
  rw [hnext]
  have hforward : D.outerLabel (finRotate R.count ⟨e,he0⟩) =
      finRotate R.count (D.outerLabel ⟨e,he0⟩) := D.outerLabel_forward _
  rw [hforward,R.successor]
  have hear : G.IsEar (R.outer (D.outerLabel ⟨e,he0⟩)) :=
    (R.earEdges_iff _).mp ((mem_ears R hB D _).mp heE)
  simp only [DiskCovering.N17.Lower.Classification.PreparedCover.activeNext,hear,ite_true]

end
end DiskCovering.N17.Lower.Classification.B12Word
