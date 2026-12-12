module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N20.Lower.Classification.NormalForms.Model
public import Mathlib.Data.Finset.Powerset
meta import DiskCovering.N20.Lower.Classification.NormalForms.Model

@[expose] public section

/-! Complete finite compatibility of two short actual outer-cap patches.
Every cap face, its original diagonal, and its BBI root face are retained.
The checker only visits pairs present in those faces. Incidence at most two,
and incidence at most one on the original outer boundary, force disjoint
original boundary-step sets whenever the two BBI root faces differ. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility

open DiskCovering.N20.Lower.Classification.CoreEnumeration

def root (B position : ℕ) (cap : Cap) (owner : ℕ) : Face :=
  triangle position ((position+cap.removed+1)%B) owner

def patch (B position : ℕ) (cap : Cap) (owner : ℕ) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  outerCap B position cap ∪ {root B position cap owner}

def steps (B position : ℕ) (cap : Cap) : Finset ℕ :=
  (Finset.range (cap.removed+1)).image (fun t => (position+t)%B)

def pairs (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Finset Face := F.biUnion (fun f => f.powersetCard 2)

def incidence (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (e : Face) : ℕ := (F.filter (fun f => e ⊆ f)).card

def OriginalBoundary (B : ℕ) (e : Face) : Prop :=
  ∃ i ∈ Finset.range B,e={i,(i+1)%B}

instance (B : ℕ) (e : Face) : Decidable (OriginalBoundary B e) := by
  unfold OriginalBoundary
  infer_instance

def IncidenceBounds (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Prop :=
  ∀ e ∈ pairs F,incidence F e ≤ 2 ∧ (OriginalBoundary B e → incidence F e ≤ 1)

instance (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Decidable (IncidenceBounds B F) := by
  unfold IncidenceBounds
  infer_instance

def compatibilityCheck (B : ℕ) : Bool := decide (
  ∀ p q : Fin B, ((capOptions (B-12)).checkAll fun cap =>
    (capOptions (B-12)).checkAll fun other => decide (∀ a b : Fin (20-B),
      Disjoint (steps B p.val cap) (steps B q.val other) ∨
      root B p.val cap (B+a.val)=root B q.val other (B+b.val) ∨
      ¬ IncidenceBounds B (patch B p.val cap (B+a.val) ∪ patch B q.val other (B+b.val)))) = true)

/-- All 155,236 position/cap/owner pairs. Empty caps and both complete
quadrilateral triangulations are included by capOptions. -/
theorem compatibilityCheck_true :
    compatibilityCheck 12=true ∧ compatibilityCheck 13=true ∧ compatibilityCheck 14=true := by
  native_decide

def patchCheck (B : ℕ) : Bool := decide (
  ∀ p : Fin B, ((capOptions (B-12)).checkAll fun cap => decide (∀ a : Fin (20-B),
    (steps B p.val cap).card=cap.removed+1 ∧
      (steps B p.val cap ⊆ Finset.range B) ∧
      ∀ i : Fin B,
        (i.val ∈ steps B p.val cap ↔
          ∃ f ∈ patch B p.val cap (B+a.val),{i.val,(i.val+1)%B} ⊆ f))) = true)

theorem patchCheck_true : patchCheck 12=true ∧ patchCheck 13=true ∧ patchCheck 14=true := by
  native_decide

theorem compatible_short_caps {B p q a b : ℕ} {cap other : Cap}
    (hB : 12 ≤ B ∧ B ≤ 14) (hp : p < B) (hq : q < B)
    (hcap : cap ∈ capOptions (B-12)) (hother : other ∈ capOptions (B-12))
    (ha : B ≤ a ∧ a < 20) (hb : B ≤ b ∧ b < 20)
    (hne : root B p cap a ≠ root B q other b)
    (hinc : IncidenceBounds B (patch B p cap a ∪ patch B q other b)) :
    Disjoint (steps B p cap) (steps B q other) := by
  have hc : compatibilityCheck B=true := by
    rcases hB with ⟨hl,hh⟩
    interval_cases B
    · exact compatibilityCheck_true.1
    · exact compatibilityCheck_true.2.1
    · exact compatibilityCheck_true.2.2
  let ai : Fin (20-B) := ⟨a-B,by omega⟩
  let bi : Fin (20-B) := ⟨b-B,by omega⟩
  have haeq : B+ai.val=a := by dsimp [ai]; omega
  have hbeq : B+bi.val=b := by dsimp [bi]; omega
  unfold compatibilityCheck at hc
  simp only [decide_eq_true_eq, Finset.checkAll_eq_true] at hc
  have h := hc (⟨p,hp⟩ : Fin B) ⟨q,hq⟩
    cap hcap other hother ai bi
  simp only [haeq,hbeq] at h
  rcases h with h | h | h
  · exact h
  · exact (hne h).elim
  · exact (h hinc).elim

theorem patch_facts {B p a : ℕ} {cap : Cap}
    (hB : 12 ≤ B ∧ B ≤ 14) (hp : p < B)
    (hcap : cap ∈ capOptions (B-12)) (ha : B ≤ a ∧ a < 20) :
    (steps B p cap).card=cap.removed+1 ∧
      steps B p cap ⊆ Finset.range B ∧
      ∀ i,i < B →
        (i ∈ steps B p cap ↔ ∃ f ∈ patch B p cap a,{i,(i+1)%B} ⊆ f) := by
  have hc : patchCheck B=true := by
    rcases hB with ⟨hl,hh⟩
    interval_cases B
    · exact patchCheck_true.1
    · exact patchCheck_true.2.1
    · exact patchCheck_true.2.2
  let ai : Fin (20-B) := ⟨a-B,by omega⟩
  have haeq : B+ai.val=a := by dsimp [ai]; omega
  unfold patchCheck at hc
  simp only [decide_eq_true_eq, Finset.checkAll_eq_true] at hc
  have h := hc (⟨p,hp⟩ : Fin B) cap hcap ai
  simp only [haeq] at h
  exact ⟨h.1,h.2.1,fun i hi => h.2.2 ⟨i,hi⟩⟩

theorem incidence_mono {F H : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} (hsub : F ⊆ H) (e : Face) :
    incidence F e ≤ incidence H e := by
  apply Finset.card_le_card
  intro f hf
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩

theorem pairs_mono {F H : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} (hsub : F ⊆ H) : pairs F ⊆ pairs H := by
  intro e he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨f,hsub hf,hef⟩

theorem incidenceBounds_mono {B : ℕ} {F H : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hsub : F ⊆ H) (hH : IncidenceBounds B H) : IncidenceBounds B F := by
  intro e he
  have h := hH e (pairs_mono hsub he)
  exact ⟨(incidence_mono hsub e).trans h.1,
    fun hb => (incidence_mono hsub e).trans (h.2 hb)⟩

/-- Bridge from the original actual model's pair-incidence theorems.
Only its real pair counts are used, and every cap patch remains a subset
of the same complete labelled face set. -/
theorem incidenceBounds_of_global {B : ℕ} {F H : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex}
    (hsub : F ⊆ H)
    (htwo : ∀ i j,i ≠ j → (H.filter (fun f => i ∈ f ∧ j ∈ f)).card ≤ 2)
    (hone : ∀ i,i < B → (H.filter (fun f => i ∈ f ∧ (i+1)%B ∈ f)).card ≤ 1) :
    IncidenceBounds B F := by
  intro e he
  obtain ⟨f,hf,hef⟩ := Finset.mem_biUnion.mp he
  have hcard : e.card=2 := (Finset.mem_powersetCard.mp hef).2
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard
  have hle := incidence_mono hsub ({i,j} : Face)
  have hcount : incidence H ({i,j} : Face)=(H.filter (fun f => i ∈ f ∧ j ∈ f)).card := by
    simp [incidence,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  constructor
  · rw [hcount] at hle
    exact hle.trans (htwo i j hij)
  · rintro ⟨k,hk,heq⟩
    rw [heq] at hle ⊢
    have hcount' : incidence H ({k,(k+1)%B} : Face)=
        (H.filter (fun f => k ∈ f ∧ (k+1)%B ∈ f)).card := by
      simp [incidence,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [hcount'] at hle
    exact hle.trans (hone k (Finset.mem_range.mp hk))

structure Record (B : ℕ) where
  position : Fin B
  owner : Fin 20
  owner_inner : B ≤ owner.val
  cap : Cap
  valid : cap ∈ capOptions (B-12)

def Record.root {B : ℕ} (r : Record B) : Face := CapCompatibility.root B r.position.val r.cap r.owner.val
def Record.patch {B : ℕ} (r : Record B) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex := CapCompatibility.patch B r.position.val r.cap r.owner.val
def Record.steps {B : ℕ} (r : Record B) : Finset ℕ := CapCompatibility.steps B r.position.val r.cap

theorem family_steps_disjoint {B : ℕ} {ι : Type*} (hB : 12 ≤ B ∧ B ≤ 14)
    (records : ι → Record B) (full : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (hinc : IncidenceBounds B full) (hpatch : ∀ i,(records i).patch ⊆ full)
    (hroots : Function.Injective (fun i => (records i).root)) :
    Pairwise (fun i j => Disjoint (records i).steps (records j).steps) := by
  intro i j hij
  apply compatible_short_caps hB (records i).position.isLt (records j).position.isLt
    (records i).valid (records j).valid
    ⟨(records i).owner_inner,(records i).owner.isLt⟩
    ⟨(records j).owner_inner,(records j).owner.isLt⟩ (hroots.ne hij)
  apply incidenceBounds_mono (H := full) ?_ hinc
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · exact hpatch i hf
  · exact hpatch j hf

theorem family_steps_cover_of_boundary_faces {B : ℕ} {ι : Type*} [Fintype ι]
    (hB : 12 ≤ B ∧ B ≤ 14) (records : ι → Record B)
    (hcover : ∀ i,i < B → ∃ j : ι,∃ f ∈ (records j).patch,{i,(i+1)%B} ⊆ f) :
    Finset.univ.biUnion (fun j : ι => (records j).steps)=Finset.range B := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,hij⟩ := Finset.mem_biUnion.mp hi
    exact (patch_facts hB (records j).position.isLt (records j).valid
      ⟨(records j).owner_inner,(records j).owner.isLt⟩).2.1 hij
  · intro hi
    obtain ⟨j,f,hf,he⟩ := hcover i (Finset.mem_range.mp hi)
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    exact ((patch_facts hB (records j).position.isLt (records j).valid
      ⟨(records j).owner_inner,(records j).owner.isLt⟩).2.2 i
      (Finset.mem_range.mp hi)).2 ⟨f,hf,he⟩

/-- When the actual maximal patches cover every original boundary edge,
their unshortened step counts sum to the full owner count. -/
theorem family_full_weight {B : ℕ} {ι : Type*} [Fintype ι]
    (hB : 12 ≤ B ∧ B ≤ 14) (records : ι → Record B) (full : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (hinc : IncidenceBounds B full) (hpatch : ∀ i,(records i).patch ⊆ full)
    (hroots : Function.Injective (fun i => (records i).root))
    (hcover : ∀ i,i < B → ∃ j : ι,∃ f ∈ (records j).patch,{i,(i+1)%B} ⊆ f) :
    (∑ j : ι,((records j).cap.removed+1))=B := by
  classical
  have hd : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun j => (records j).steps) := by
    intro i _ j _ hij
    exact family_steps_disjoint hB records full hinc hpatch hroots hij
  have hu := family_steps_cover_of_boundary_faces hB records hcover
  have hc (j : ι) : (records j).steps.card=(records j).cap.removed+1 :=
    (patch_facts hB (records j).position.isLt (records j).valid
      ⟨(records j).owner_inner,(records j).owner.isLt⟩).1
  have he : (Finset.univ.biUnion (fun j : ι => (records j).steps)).card=
      ∑ j : ι,(records j).steps.card := by
    calc
      _=(∑ v ∈ Finset.univ.biUnion (fun j : ι => (records j).steps),(1 : ℕ)) := by simp
      _=∑ j ∈ (Finset.univ : Finset ι),∑ v ∈ (records j).steps,(1 : ℕ) := Finset.sum_biUnion hd
      _=_ := by simp
  rw [hu,Finset.card_range] at he
  simpa only [hc] using he.symm

end DiskCovering.N20.Lower.Classification.NormalForms.CapCompatibility
