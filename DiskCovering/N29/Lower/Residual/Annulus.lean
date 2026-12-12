module

public import DiskCovering.N29.Lower.Residual.Routing
public import DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord
meta import DiskCovering.N29.Lower.Residual.Routing
meta import DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Geometry.FiniteComplex.FiniteAnnularWord
open scoped BigOperators
noncomputable section

abbrev Collar := OrderedWord 17 9

def stepSites (W : Collar) (t : Fin W.length) : Finset (Fin 29) :=
  {shell (W.inner t),shell (W.inner (finRotate W.length t)),
    ownerSlot (W.outer t),ownerSlot (W.outer (finRotate W.length t))}

theorem collar_start (W : Collar) (j : Fin 9) :
    shellStart W.fan j = W.fanPrefix j.val := by
  change (∑ k : Fin 9,if k.val < j.val then W.fanAt k.val else 0) = _
  calc
    _ = ∑ k ∈ Finset.range 9,if k < j.val then W.fanAt k else 0 := Fin.sum_univ_eq_sum_range _ 9
    _ = ∑ k ∈ Finset.range j.val,W.fanAt k := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter,Finset.mem_range]
      have hj := j.isLt
      omega

def coreNeighbors (j : Fin 9) : Finset (Fin 29) :=
  {shell (j-1),shell (j+1),deep (j.val/3)} ∪
    if j.val%3=0 then {deep (j.val/3+2)} else ∅

theorem core_card : ∀ j,(coreNeighbors j).card = if j.val%3=0 then 4 else 3 := by native_decide

/-- The exterior link is specified by its actual collar states, before
any run-length choices or receiver keys have been assigned. -/
structure PhysicalCollar {n : ℕ} (K : DiagramLabels n) (label : Fin 29 ↪ Fin n) where
  word : Collar
  steps : ∀ t,(stepSites word t).image label ∈ K.1
  rim : ∀ i,(label (ownerSlot i),label (ownerSlot (next i))) ∈ K.2
  central : centralTriangle.image label ∈ K.1
  ports : ∀ k,(portTriangle k).image label ∈ K.1
  fans : ∀ j,(fanTriangle j).image label ∈ K.1
  six : ∀ j,6 ≤ shellDegree K (label (shell j))
  neighbors : ∀ j u,u ≠ label (shell j) → ({label (shell j),u} : Finset (Fin n)) ∈ diskEdges K.1 →
    u ∈ (coreNeighbors j).image label ∨
      ∃ t,word.inner t=j ∧ u=label (ownerSlot (word.outer t))

def PhysicalCollar.toShellWord {n : ℕ} {K : DiagramLabels n} {label : Fin 29 ↪ Fin n}
    (C : PhysicalCollar K label) : MarkedShellWord K label := by
  classical
  let W := C.word
  refine ⟨W.fan,W.fan_sum,C.six,?_,C.rim,C.central,C.ports,C.fans,?_,?_⟩
  · intro j
    let I := (Finset.range (W.fan j+1)).image (fun k => label (outer (W.fanPrefix j.val + k)))
    let H := (coreNeighbors j).image label
    have hs : Finset.univ.filter (fun u => u ≠ label (shell j) ∧
        ({label (shell j),u} : Finset (Fin n)) ∈ diskEdges K.1) ⊆ H ∪ I := by
      intro u hu
      obtain ⟨_,hne,he⟩ := Finset.mem_filter.mp hu
      rcases C.neighbors j u hne he with h | ⟨t,hi,ht⟩
      · exact Finset.mem_union_left _ h
      · obtain ⟨k,l,hl,heq⟩ := W.runIndex_cover t
        subst t
        rw [W.inner_runIndex] at hi
        subst k
        rw [W.outer_runIndex] at ht
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨l,Finset.mem_range.mpr (by omega),ht.symm⟩)
    have hH : H.card ≤ (coreNeighbors j).card := Finset.card_image_le
    have hI : I.card ≤ W.fan j+1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have h := (Finset.card_le_card hs).trans (Finset.card_union_le H I)
    rw [core_card] at hH
    change (Finset.univ.filter _).card ≤ _
    omega
  · intro j
    have hs := C.steps (W.lastIndex j)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := W.bii_step j
    have hrot : ∀ j : Fin 9,finRotate 9 j=j+1 := by decide +kernel
    have he : stepSites W (W.lastIndex j) = supportTriangle W.fan j := by
      simp only [stepSites,h₂,h₁,h₃,h₄,hrot,supportTriangle,collar_start,W.fanPrefix_step,
        Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord.fan,Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord.outerIndex,outer,Finset.pair_eq_singleton]
    simpa only [← he] using hs
  · intro j k hk
    have hs := C.steps (W.runIndex j k hk.le)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := W.bbi_step j k hk
    have he : stepSites W (W.runIndex j k hk.le) = sideTriangle W.fan j k := by
      simp only [stepSites,h₁,h₂,h₃,h₄,sideTriangle,collar_start,Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord.outerIndex,outer,Finset.insert_idem]
    simpa only [← he] using hs

theorem PhysicalCollar.candidate {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} {label : Fin 29 ↪ Fin n} (C : PhysicalCollar K label)
    (freq : Recurs d mark r K) (hc : covers n d r) (hU : r≤(Root.cap : ℝ)) :
    Nonempty (CandidatePlacement d r) := candidate_of_shell_word freq hc hU C.toShellWord

end
end DiskCovering.N29.Lower.Residual.Receiver
