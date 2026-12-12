module

public import DiskCovering.N11.Lower.Classification.CensusTransportGeometry
meta import DiskCovering.N11.Lower.Classification.CensusTransportGeometry

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def selectedSupport11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (s : MaskState) : Prop :=
  ∀ i ∈ bitIndices s.selected faceUniverse.size,
    ∃ f ∈ input.data.faces.toFinset, i = faceIndex f

theorem faceUniverse_get?_injective11 :
    ∀ i j : Fin faceUniverse.size,
      faceUniverse[i.val]? = faceUniverse[j.val]? → i.val = j.val := by
  native_decide

theorem selectedSupport11_initial {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) :
    selectedSupport11 input (initialState input.data.boundaryCount) := by
  intro i hi
  change i ∈ bitIndices 0 faceUniverse.size at hi
  simp [bitIndices] at hi

theorem selectedSupport11_advance {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {s : MaskState} (hs : selectedSupport11 input s)
    (f : DiskCovering.N11.Lower.Classification.WeakCensus11.Face) (hf : f ∈ input.data.faces.toFinset) :
    selectedSupport11 input (advance s (faceIndex f)) := by
  intro i hi
  change i ∈ bitIndices
    (Nat.lor s.selected (oneBit (faceIndex f))) faceUniverse.size at hi
  rw [mem_bitIndices_lor] at hi
  rcases hi with hi | hi
  · exact hs i hi
  · have h := (mem_bitIndices_oneBit (faceIndex f) faceUniverse.size i).mp hi
    exact ⟨f, hf, h.1⟩

theorem selected_bits_eq_faceMask11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (hsupport : selectedSupport11 input s)
    (hfull : selectedTargetFaces input s = input.data.faces.toFinset) :
    bitIndices s.selected faceUniverse.size =
      bitIndices (faceMaskOfList input.data.faces) faceUniverse.size := by
  have hsub : ∀ f ∈ input.data.faces, f ∈ faceUniverse.toList :=
    weak_faces_subset_universe input
  have hmem : ∀ i, i ∈ bitIndices s.selected faceUniverse.size ↔
      i ∈ bitIndices (faceMaskOfList input.data.faces) faceUniverse.size := by
    intro i
    constructor
    · intro hi
      obtain ⟨f, hf, hif⟩ := hsupport i hi
      have hfList : f ∈ input.data.faces := by simpa using hf
      have hidx : faceIndex f ∈ bitIndices
          (faceMaskOfList input.data.faces) faceUniverse.size :=
        faceIndex_mem_faceMaskOfList input.data.faces f hfList hsub
      simpa [hif] using hidx
    · intro hi
      have hlt : i < faceUniverse.size :=
        List.mem_range.mp (List.mem_filter.mp hi).1
      have htest : Nat.testBit (faceMaskOfList input.data.faces) i = true :=
        (List.mem_filter.mp hi).2
      have hsel : i ∈ selectedIndices input.data.faces := by
        rw [faceMaskOfList_eq_maskFromIndices, foldMask_testBit] at htest
        exact of_decide_eq_true htest
      have hget : ∃ f, faceUniverse[i]? = some f ∧ f ∈ input.data.faces := by
        unfold selectedIndices at hsel
        have hsel' := List.mem_filter.mp hsel
        cases h : faceUniverse[i]? with
        | none => simp [h] at hsel'
        | some f =>
            exact ⟨f, rfl, of_decide_eq_true (by simpa [h] using hsel'.2)⟩
      obtain ⟨f, hget, hf⟩ := hget
      have hfU := hsub f hf
      have hidxlt : faceIndex f < faceUniverse.size := faceIndex_lt_size f hfU
      have hidxget := faceUniverse_get?_faceIndex f hfU
      have heq : i = faceIndex f := by
        exact faceUniverse_get?_injective11 ⟨i, hlt⟩ ⟨faceIndex f, hidxlt⟩
          (hget.trans hidxget.symm)
      have hfsel : f ∈ selectedTargetFaces input s := by
        rw [hfull]
        simpa using hf
      have hfidx : faceIndex f ∈ bitIndices s.selected faceUniverse.size := by
        exact (mem_selectedFacesByMask_iff s.selected input.data.faces f).mp hfsel |>.2
      simpa [heq] using hfidx
  have hn₁ : (bitIndices s.selected faceUniverse.size).Nodup :=
    List.nodup_range.filter _
  have hn₂ : (bitIndices (faceMaskOfList input.data.faces) faceUniverse.size).Nodup :=
    List.nodup_range.filter _
  have hp : List.Perm (bitIndices s.selected faceUniverse.size)
      (bitIndices (faceMaskOfList input.data.faces) faceUniverse.size) := by
    apply (List.perm_ext_iff_of_nodup hn₁ hn₂).2
    intro i
    exact hmem i
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => by omega)
    ((List.pairwise_lt_range).filter _) ((List.pairwise_lt_range).filter _) hp

theorem selected_decode_eq_input11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ) (s : MaskState)
    (hsupport : selectedSupport11 input s)
    (hfull : selectedTargetFaces input s = input.data.faces.toFinset) :
    decodeFaces s.selected = input.data.faces := by
  have hbits := selected_bits_eq_faceMask11 input s hsupport hfull
  unfold decodeFaces
  rw [hbits]
  exact weak_faceMask_decode input

theorem classifyRows_true_at11
    (rows : Array CensusState11) (keys : Array (Array ℕ))
    (farkas : Array FarkasRow11) (survivors : List CensusState11)
    (hcheck : classifyRows rows keys farkas survivors = true)
    (i : ℕ) (row : CensusState11) (key : Array ℕ)
    (hrow : rows[i]? = some row) (hkey : keys[i]? = some key) :
    classifyOne row key farkas survivors = true := by
  unfold classifyRows at hcheck
  rcases Bool.and_eq_true_iff.mp hcheck with ⟨_, hall⟩
  have hi : i < rows.size := by
    by_contra hnot
    have hnone : rows[i]? = none := by
      simp [hnot]
    simp [hnone] at hrow
  have hi' := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
  simpa [hrow, hkey] using hi'

theorem classifyOne_true_unpack11
    (row : CensusState11) (key : Array ℕ)
    (farkas : Array FarkasRow11) (survivors : List CensusState11)
    (hcheck : classifyOne row key farkas survivors = true) :
    survivorMem row survivors = true ∨
      ∃ r, lookupFarkasByDistance farkas key = some r ∧
        checkFarkasForState r row = true := by
  unfold classifyOne at hcheck
  split at hcheck
  · exact Or.inl hcheck
  · rename_i r hlookup
    rcases Bool.and_eq_true_iff.mp hcheck with ⟨_, hr⟩
    exact Or.inr ⟨r, hlookup, hr⟩

theorem survivorMem_true_unpack11
    (row : CensusState11) (survivors : List CensusState11)
    (hcheck : survivorMem row survivors = true) :
    ∃ t ∈ survivors, faceStateEqual row t = true := by
  unfold survivorMem at hcheck
  exact List.any_eq_true.mp hcheck

theorem faceStateEqual_true_unpack11
    (row t : CensusState11) (hcheck : faceStateEqual row t = true) :
    row.boundaryCount = t.boundaryCount ∧
      row.interiorCount = t.interiorCount ∧ row.faces = t.faces := by
  unfold faceStateEqual at hcheck
  exact of_decide_eq_true hcheck

theorem checkFarkasForState_true_unpack11
    (r : FarkasRow11) (row : CensusState11)
    (hcheck : checkFarkasForState r row = true) :
    checkFarkasDimensions r = true ∧ checkFarkasArithmetic r = true := by
  unfold checkFarkasForState at hcheck
  have h := of_decide_eq_true hcheck
  exact ⟨h.2.1, h.2.2.1⟩

theorem compatible_progress_with_face11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    {fuel : ℕ} {s : MaskState}
    (hc : Compatible11 input (fuel + 1) s)
    (hfrontierNe : s.frontier ≠ 0) :
    ∃ f ∈ input.data.faces.toFinset, f ∉ selectedTargetFaces input s ∧
      ∃ j, j ∈ bitIndices (candidates s) 165 ∧ j = faceIndex f ∧
        Compatible11 input fuel (advance s j) := by
  obtain ⟨j, hj, f, hfQ, hfS, hjf, _⟩ :=
    candidates_progress_frontier11 input s rfl hc.frontier
      hc.frontier_lt hfrontierNe hc.selected_subset hc.available
  have hnext := compatible_advance11 input hc f hfQ hfS
  exact ⟨f, hfQ, hfS, j, hj, hjf, by simpa [hjf] using hnext⟩

theorem searchFuel_support11 {ρ : ℝ} {Goal : Prop}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (accept : ℕ → Bool) (fuel : ℕ)
    (terminal_sound : ∀ fuel s, Compatible11 input fuel s →
      selectedSupport11 input s →
      s.frontier = 0 → s.vertices = 2 ^ 11 - 1 →
      accept s.selected = true → Goal)
    (hcheck : searchFuel accept fuel
      (initialState input.data.boundaryCount) = true)
    (hfuel : fuel = if input.data.boundaryCount = 9 then 11 else 10) :
    Goal := by
  let C : ℕ → MaskState → Prop := fun n s =>
    Compatible11 input n s ∧ selectedSupport11 input s
  have hsound := searchFuel_sound_budget (Goal := Goal) accept C
    (fun fuel s hc hcut => by
      have hf := hc.1.frontier_bound
      have hv := hc.1.vertices_bound
      omega)
    (fun s hc hleaf => by
      have hcomp := hc.1
      by_cases hfrontier : s.frontier = 0
      · have hQsubset : input.data.faces.toFinset ⊆
            selectedTargetFaces input s := by
          have hcard :
              (input.data.faces.toFinset \ selectedTargetFaces input s).card = 0 := by
            have h := hcomp.remaining_bound
            omega
          exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
        have hfull := vertices_full_of_all_sites11 input s
          (selectedTargetFaces input s) hQsubset hcomp.vertex_cover hcomp.vertices_lt
        rcases hleaf with hne | hv
        · exact (hne hfrontier).elim
        · exact (hv hfull).elim
      · have hbits := bitIndices_nonempty_of_ne_zero_lt
            hfrontier hcomp.frontier_lt
        have hpop : 0 < popCount s.frontier 55 := by
          have hne : bitIndices s.frontier 55 ≠ [] := by
            intro hz
            rw [hz] at hbits
            simp at hbits
          unfold popCount
          exact List.length_pos_of_ne_nil hne
        have hbound := hcomp.frontier_bound
        omega)
    (fun fuel s hc hfrontier hvertices => by
      have hcomp := hc.1
      have hsel := selected_eq_of_frontier_zero11 input s hcomp.frontier
        hfrontier hcomp.selected_subset
      have hQsubset : input.data.faces.toFinset ⊆
          selectedTargetFaces input s := by rw [hsel]
      have hfull := vertices_full_of_all_sites11 input s
        (selectedTargetFaces input s) hQsubset hcomp.vertex_cover hcomp.vertices_lt
      exact (hvertices hfull).elim)
    (fun fuel s hc hfrontier hvertices haccept =>
      terminal_sound fuel s hc.1 hc.2 hfrontier hvertices haccept)
    (fun fuel s hc _ _ hfrontierNe => by
      obtain ⟨f, hfQ, hfS, j, hj, hjf, hnext⟩ :=
        compatible_progress_with_face11 input hc.1 hfrontierNe
      refine ⟨j, hj, hnext, ?_⟩
      simpa [hjf] using selectedSupport11_advance input hc.2 f hfQ)
  subst fuel
  exact hsound _ _
    ⟨initial_compatible11 input, selectedSupport11_initial input⟩ hcheck

theorem actual92_keepSlots11 (k : Fin 54)
    (hB : (Residual.ResidualGeometry.actualCases k).boundaryCount = 9)
    (hI : (Residual.ResidualGeometry.actualCases k).interiorCount = 2) :
    k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots := by
  fin_cases k <;> simp [Residual.ResidualGeometry.actualCases,
    DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots] at *

theorem actual101_keepSlots11 (k : Fin 54)
    (hB : (Residual.ResidualGeometry.actualCases k).boundaryCount = 10)
    (hI : (Residual.ResidualGeometry.actualCases k).interiorCount = 1) :
    k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots := by
  fin_cases k <;> simp [Residual.ResidualGeometry.actualCases,
    DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots] at *

theorem survivor92_unpack11 (row : CensusState11)
    (h : survivorMem row (actualSurvivors92 ++ [actualCandidateState]) = true) :
    (∃ k : Fin 54, k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots ∧
      faceStateEqual row (residualState (Residual.ResidualGeometry.actualCases k)) = true) ∨
    faceStateEqual row actualCandidateState = true := by
  obtain ⟨t, ht, hst⟩ := survivorMem_true_unpack11 row
    (actualSurvivors92 ++ [actualCandidateState]) h
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_map.mp ht with ⟨c, hc, htc⟩
    rcases List.mem_filter.mp hc with ⟨hcList, hpred⟩
    have hpred' : c.boundaryCount = 9 ∧ c.interiorCount = 2 := by
      simpa [Bool.and_eq_true] using hpred
    rcases List.mem_map.mp hcList with ⟨k, hk, hkc⟩
    subst c
    have hst' := hst
    rw [← htc] at hst'
    exact Or.inl ⟨k, actual92_keepSlots11 k hpred'.1 hpred'.2,
      hst'⟩
  · have htc : t = actualCandidateState := by simpa using ht
    exact Or.inr (by simpa [htc] using hst)

theorem survivor101_unpack11 (row : CensusState11)
    (h : survivorMem row actualSurvivors101 = true) :
    ∃ k : Fin 54, k ∈ DiskCovering.N11.Lower.Classification.WeakCensus11.keepSlots ∧
      faceStateEqual row (residualState (Residual.ResidualGeometry.actualCases k)) = true := by
  obtain ⟨t, ht, hst⟩ := survivorMem_true_unpack11 row actualSurvivors101 h
  rcases List.mem_map.mp ht with ⟨c, hc, htc⟩
  rcases List.mem_filter.mp hc with ⟨hcList, hpred⟩
  have hpred' : c.boundaryCount = 10 ∧ c.interiorCount = 1 := by
    simpa [Bool.and_eq_true] using hpred
  rcases List.mem_map.mp hcList with ⟨k, hk, hkc⟩
  subst c
  have hst' := hst
  rw [← htc] at hst'
  exact ⟨k, actual101_keepSlots11 k hpred'.1 hpred'.2,
    hst'⟩

end
end DiskCovering.N11.Lower.Classification.ProofTasks
