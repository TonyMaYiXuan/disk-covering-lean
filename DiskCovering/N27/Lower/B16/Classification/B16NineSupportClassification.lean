module

public import DiskCovering.N27.Lower.B16.Classification.B16NineSupportData
public import DiskCovering.N27.Lower.Classification.ActualBoundaryDiagram

@[expose] public section

/-! Every actual B16 nine-shell competitor with proved cyclic support
order enters the original complete 3522-word catalogue.  The finite
table never supplies the cyclic-order theorem.  The a=0 wrapper obtains
that theorem from the complete actual mixed boundary. -/
namespace DiskCovering.N27.Classification.B16NineSupportClassification
open Exact BoundaryDihedral OrderedSupportWords SupportAccounting
open Residual PhaseSupportDomain MixedSupportOrder
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

abbrev support (w : Fin 3522) : Fin 9 → Fin 16 :=
  B16NineSupportData.table.support (by decide) 4 w

private theorem extract_bounds {b k : ℕ} (hb : b=15 ∨ b=16) (hk : k≤17) (hk0 : 0<k)
    (u : Fin k → Fin b) (horder : CyclicOrdered u) (hused : 6≤(used u).card)
    (hspan : ∀ j,ShortPaths.cyclicSpan (u j) (u (finRotate k j))≤b-12)
    (htwo : ∀ j,ShortPaths.cyclicSpan (u j)
      (u (finRotate k (finRotate k j)))≤b-10) :
    ∃ w : Fin k → ℕ,(∀ j,w j≤b-12) ∧ (Finset.univ.sum w=b) ∧
      (∀ j,w j+w (finRotate k j)≤b-10) ∧
      ∃ r : BoundaryDihedral.Data b k,
        Relabels r (OrderedSupportWords.support (by omega : 0<b) w) u := by
  obtain ⟨w,hw,ht,r,hr⟩ := OrderedSupportWords.extract hb hk hk0 u horder hused hspan htwo
  have hmem := (BoundedCompositions.mem_words (b-12) k b w).mp hw
  exact ⟨w,hmem.1,hmem.2,ht,r,hr⟩

private theorem complete_bounds {b k m : ℕ} (t : OrderedSupportCatalogue.Table)
    (hb : 0<b) (hk : 0<k) (cap : ℕ) (valid : (Fin k → ℕ) → Bool)
    (hcheck : t.check (m:=m) hb hk cap valid=true)
    (w : Fin k → ℕ) (hcap : ∀ j,w j≤cap) (hsum : Finset.univ.sum w=b)
    (hv : valid w=true) :
    Relabels (t.entry (m:=m) hb hk cap w).2
      (t.support hb cap (t.entry (m:=m) hb hk cap w).1)
      (OrderedSupportWords.support hb w) :=
  t.complete hb hk cap valid hcheck w
    ((BoundedCompositions.mem_words cap k b w).mpr ⟨hcap,hsum⟩) hv

private theorem actual_relabel_of_table (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (horder : CyclicOrdered (BoundaryLabels.support C hB hk))
    (t : OrderedSupportCatalogue.Table)
    (ht : t.check (m:=3521) (by decide : 0<16) (by decide : 0<9) 4 B16NineSupportDomain.valid=true) :
    ∃ w : Fin 3522,∃ r : BoundaryDihedral.Data 16 9,
      Relabels r (t.support (by decide) 4 w) (BoundaryLabels.support C hB hk) := by
  let u := BoundaryLabels.support C hB hk
  have hused : 6≤(used u).card := by
    have hcounts : ((used u).card,(repeated u).card)∈[(7,2),(8,1),(9,0)] := by
      have hc := actual_counts C hB hk (by decide : (16,9)∈PhaseSupportDomain.parents)
      rwa [show allowedCounts 16 9=[(7,2),(8,1),(9,0)] by decide] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcounts
    omega
  obtain ⟨w,hcap,hsum,htwo,r,hr⟩ := extract_bounds (by omega : 16=15 ∨ 16=16)
    (by decide : 9≤17) (by decide : 0<9) u horder hused
    (BoundaryLabels.support_neighbor_span C hB hk)
    (BoundaryLabels.support_two_step_span C hB (by decide : 16≤16) hk)
  have hcap4 : ∀ j,w j≤4 := fun j => by have := hcap j; omega
  have hvalid : B16NineSupportDomain.valid w=true := by
    rw [B16NineSupportDomain.valid,decide_eq_true_eq]
    refine ⟨htwo,?_⟩
    rw [relabel_used (by decide : 16≤17) (by decide : 9≤17) r hr,
      relabel_repeated (by decide : 16≤17) (by decide : 9≤17) r hr]
    exact actual_counts C hB hk (by decide : (16,9)∈PhaseSupportDomain.parents)
  let answer := t.entry (m:=3521) (by decide : 0<16) (by decide : 0<9) 4 w
  have ha : Relabels answer.2 (t.support (by decide) 4 answer.1)
      (OrderedSupportWords.support (by decide) w) :=
    complete_bounds t (by decide) (by decide) 4 B16NineSupportDomain.valid ht w hcap4 hsum hvalid
  exact ⟨answer.1,BoundaryDihedral.compose r answer.2,
    relabels_compose (by decide : 16≤17) (by decide : 9≤17) r answer.2 hr ha⟩

theorem actual_relabel_of_order (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (horder : CyclicOrdered (BoundaryLabels.support C hB hk)) :
    ∃ w : Fin 3522,∃ r : BoundaryDihedral.Data 16 9,
      Relabels r (support w) (BoundaryLabels.support C hB hk) :=
  actual_relabel_of_table C hB hk horder B16NineSupportData.table B16NineSupportData.checked

theorem actual_diagram_of_order (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (horder : CyclicOrdered (BoundaryLabels.support C hB hk)) :
    ∃ w : Fin 3522,Nonempty (ActualBoundaryDiagram C (support w)) := by
  obtain ⟨w,r,hr⟩ := actual_relabel_of_order C hB hk horder
  exact ⟨w,⟨{
    owner_count:=hB,shell_count:=hk,
    relabel:=toBoundary (by decide) (by decide) (by decide) r,support_binding:=hr}⟩⟩

theorem actual_relabel (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 3522,∃ r : BoundaryDihedral.Data 16 9,
      Relabels r (support w) (BoundaryLabels.support C hB hk) :=
  actual_relabel_of_order C hB hk
    (phase_raw_cyclic_ordered C hB hk (by decide : (16,9)∈PhaseSupportDomain.parents) ha)

theorem actual_diagram (hB : C.owners.card=16) (hk : C.interfaceShell.card=9)
    (ha : C.outsideBlock.card=0) :
    ∃ w : Fin 3522,Nonempty (ActualBoundaryDiagram C (support w)) :=
  actual_diagram_of_order C hB hk
    (phase_raw_cyclic_ordered C hB hk (by decide : (16,9)∈PhaseSupportDomain.parents) ha)

end
end DiskCovering.N27.Classification.B16NineSupportClassification
