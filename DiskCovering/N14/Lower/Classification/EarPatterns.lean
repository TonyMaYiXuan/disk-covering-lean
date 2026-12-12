module

public import DiskCovering.N14.Lower.Classification.ModelInput
meta import DiskCovering.N14.Lower.Classification.ModelInput

@[expose] public section
/-! The three geometric ear exclusions reduce the eleven-owner circle to
nine semantic keys. The proof uses the six possible single-ear positions
and the two possible overlapping pairs, rather than enumerating subsets
of the owner circle. -/
namespace DiskCovering.N14.Lower.Classification.EarPatterns
open DiskCovering.N14.Lower.Classification.ModelInput

def next (i : Fin 11) : Fin 11 := ⟨(i.val+1)%11,by omega⟩
def previous (i : Fin 11) : Fin 11 := ⟨(i.val+10)%11,by omega⟩
def guards : Finset (Fin 11) := {0,3,7}
def owners (i : Fin 11) : Finset (Fin 11) := {previous i,i,next i}

theorem unique_guard_in_owners (v g h : Fin 11) (hg : g∈guards) (hh : h∈guards)
    (hgv : g∈owners v) (hhv : h∈owners v) : g=h := by
  have hv := v.isLt
  simp only [guards,owners,Finset.mem_insert,Finset.mem_singleton,
    Fin.ext_iff,previous,next] at hg hh hgv hhv ⊢
  omega

structure Admissible (ears : Finset (Fin 11)) : Prop where
  not_guard : ∀v∈ears,v∉guards
  has_guard : ∀v∈ears,∃g∈guards,g∈owners v
  nonadjacent : ∀v∈ears,∀w∈ears,v≠w→next v≠w
  overlap : ∀v∈ears,∀w∈ears,v≠w→(owners v∩owners w).Nonempty
  no_shared_guard : ∀v∈ears,∀w∈ears,v≠w→∀g∈guards,
    ¬(g∈owners v ∧ g∈owners w)

theorem single_options {ears : Finset (Fin 11)} (H : Admissible ears)
    (v : Fin 11) (hv : v∈ears) : v=1 ∨ v=2 ∨ v=4 ∨ v=6 ∨ v=8 ∨ v=10 := by
  have hn := H.not_guard v hv
  obtain ⟨g,hg,hgv⟩ := H.has_guard v hv
  have hvlt := v.isLt
  have hglt := g.isLt
  simp only [guards,owners,Finset.mem_insert,Finset.mem_singleton,not_or,
    Fin.ext_iff,previous,next] at hn hg hgv ⊢
  omega

private def PairConditions (v w : Fin 11) : Prop :=
    (v=1 ∨ v=2 ∨ v=4 ∨ v=6 ∨ v=8 ∨ v=10) →
    (w=1 ∨ w=2 ∨ w=4 ∨ w=6 ∨ w=8 ∨ w=10) →
    v≠w → next v≠w → next w≠v →
    (owners v∩owners w).Nonempty →
    (∀ g : Fin 11, g∈guards → ¬(g∈owners v ∧ g∈owners w)) →
    (v=4 ∧ w=6) ∨ (v=6 ∧ w=4) ∨ (v=8 ∧ w=10) ∨ (v=10 ∧ w=8)

private instance (v w : Fin 11) : Decidable (PairConditions v w) := by
  unfold PairConditions
  letI : Decidable ((owners v∩owners w).Nonempty) := by infer_instance
  letI : Decidable (∀ g : Fin 11, g∈guards → ¬(g∈owners v ∧ g∈owners w)) := by
    infer_instance
  infer_instance

private theorem finite_pair_options : ∀ v w : Fin 11, PairConditions v w := by
  decide +kernel

theorem pair_options {ears : Finset (Fin 11)} (H : Admissible ears)
    (v w : Fin 11) (hv : v∈ears) (hw : w∈ears) (hvw : v≠w) :
    (v=4 ∧ w=6) ∨ (v=6 ∧ w=4) ∨ (v=8 ∧ w=10) ∨ (v=10 ∧ w=8) :=
  finite_pair_options v w (single_options H v hv) (single_options H w hw) hvw
    (H.nonadjacent v hv w hw hvw) (H.nonadjacent w hw v hv hvw.symm)
    (H.overlap v hv w hw hvw) (H.no_shared_guard v hv w hw hvw)

theorem no_third {ears : Finset (Fin 11)} (H : Admissible ears)
    {v w x : Fin 11} (hv : v∈ears) (hw : w∈ears) (hx : x∈ears) (hvw : v≠w) :
    x=v ∨ x=w := by
  by_contra hn
  push Not at hn
  have hp := pair_options H v w hv hw hvw
  have hp' := pair_options H v x hv hx hn.1.symm
  simp only [Fin.ext_iff] at hp hp' hn ⊢
  omega

theorem set_options {ears : Finset (Fin 11)} (H : Admissible ears) :
    ears=∅ ∨ ears={1} ∨ ears={2} ∨ ears={4} ∨ ears={6} ∨ ears={4,6} ∨
      ears={8} ∨ ears={10} ∨ ears={8,10} := by
  classical
  by_cases he : ears=∅
  · exact Or.inl he
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
  by_cases hw : ∃w∈ears,w≠v
  · obtain ⟨w,hw,hwv⟩ := hw
    have hs : ears={v,w} := by
      ext x
      constructor
      · intro hx
        simpa only [Finset.mem_insert,Finset.mem_singleton] using no_third H hv hw hx hwv.symm
      · intro hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact hv
        · exact hw
    rcases pair_options H v w hv hw hwv.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · tauto
    · have hs' : ears={4,6} := by simpa only [Finset.pair_comm] using hs
      tauto
    · tauto
    · have hs' : ears={8,10} := by simpa only [Finset.pair_comm] using hs
      tauto
  · have hs : ears={v} := by
      ext x
      constructor
      · intro hx
        apply Finset.mem_singleton.mpr
        by_contra hne
        exact hw ⟨x,hx,hne⟩
      · intro hx
        simpa only [Finset.mem_singleton.mp hx] using hv
    rcases single_options H v hv with rfl|rfl|rfl|rfl|rfl|rfl
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · tauto

theorem semantic_key {ears : Finset (Fin 11)} (H : Admissible ears) :
    ∃key∈earKeys,∀v : Fin 11,v∈ears ↔ v.val∈key := by
  rcases set_options H with h|h|h|h|h|h|h|h|h
  · refine ⟨[],by native_decide,?_⟩
    intro v
    simp [h]
  · refine ⟨[1],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[2],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[4],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[6],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[4,6],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[8],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[10],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]
  · refine ⟨[8,10],by native_decide,?_⟩
    intro v
    simp [h,Fin.ext_iff]

end DiskCovering.N14.Lower.Classification.EarPatterns
