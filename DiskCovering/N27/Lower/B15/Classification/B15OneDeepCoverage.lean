module

public import DiskCovering.N27.Lower.B15.Classification.B15OneDeepFinite

@[expose] public section

/-! Exhaustive finite coverage of both complete B15 single-deep
grammars.  Whole-support clauses may close a word before outer states
are generated.  Every remaining row is matched to the literal complete
outer-state list and every actual-necessary complete central graph. -/

namespace DiskCovering.N27.Classification.B15OneDeepCoverage
open B15OneDeepFinite B15HighAnnulus B15OneDeepOuter OneDeepGraph
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure WordCover (k q : ℕ) where
  direct : List (Fin q)
  rows : List (State k×List (Fin q))

theorem graph_mono_empty {k : ℕ} (hk : k≤11)
    {F H : Finset (Finset ℕ)} (hFH : F⊆H) (G : Graph k) (a b : Fin 27)
    (h : graph hk F ∅ a b=true) : graph hk H G a b=true := by
  obtain ⟨hne,hF⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hne,Bool.or_eq_true_iff.mpr (Or.inl ?_)⟩
  have hmem : F.checkAny (fun f => decide (a.val∈f ∧ b.val∈f))=true := by
    have hempty : (∅ : Graph k).checkAny (fun p =>
        decide ((centralLabel hk p.1=a ∧ centralLabel hk p.2=b) ∨
          (centralLabel hk p.1=b ∧ centralLabel hk p.2=a))) = false := rfl
    simpa [hempty] using hF
  obtain ⟨f,hf,hab⟩ := (Finset.checkAny_eq_true _ _).mp hmem
  exact (Finset.checkAny_eq_true _ _).mpr ⟨f,hFH hf,hab⟩

theorem Clause.supported_mono {k : ℕ} (hk : k≤11) (c : Clause)
    {F H : Finset (Finset ℕ)} (hFH : F⊆H) (G : Graph k)
    (hc : c.supported (graph hk F ∅)=true) :
    c.supported (graph hk H G)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  exact graph_mono_empty hk hFH G p.1 p.2 (List.all_eq_true.mp hc p hp)

theorem support_subset {k : ℕ} (w : Word k) (s : State k) :
    supportFaces w⊆outerFaces w s := by
  intro f hf
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hf))

end DiskCovering.N27.Classification.B15OneDeepCoverage
