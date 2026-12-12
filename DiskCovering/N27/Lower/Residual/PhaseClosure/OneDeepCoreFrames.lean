module

public import DiskCovering.N27.Lower.Classification.OneDeepGrammar
public import DiskCovering.N27.Lower.Classification.SupportWordEncoding
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! The complete literal one-deep Catalan grammar in every canonical shell
frame. Binary search only proposes an ORIGINAL bounded index; acceptance
then checks every adjacency. The actual cover supplies full catalog
membership, its true neighbor set and the same original D. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open Classification.SupportWordEncoding
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Entry (k : ℕ) where
  neighbors : Finset (Fin k)
  chords : Classification.OneDeepGrammar.Chords k
  deriving DecidableEq

def Entry.adj {k : ℕ} (e : Entry k) : Fin (k+1) → Fin (k+1) → Bool :=
  Classification.OneDeepGrammar.adj e.neighbors e.chords

def relabel {k : ℕ} (shift : Fin k) (reverse : Bool) : Fin (k+1) → Fin (k+1) :=
  fun v => Fin.addCases (motive := fun _ => Fin (k+1))
    (fun a => (shellVertex shift reverse a).castAdd 1) (Fin.natAdd k) v

@[simp] theorem relabel_shell {k : ℕ} (shift a : Fin k) (reverse : Bool) :
    relabel shift reverse (a.castAdd 1) = (shellVertex shift reverse a).castAdd 1 := by
  simp only [relabel,Fin.addCases_left]

@[simp] theorem relabel_deep {k : ℕ} (shift : Fin k) (reverse : Bool) (d : Fin 1) :
    relabel shift reverse (Fin.natAdd k d) = Fin.natAdd k d := by
  simp only [relabel,Fin.addCases_right]

theorem relabel_injective {k : ℕ} (hk : k ≤ 12) (shift : Fin k) (reverse : Bool) :
    Function.Injective (relabel shift reverse) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell] at hv
      change (shellVertex shift reverse a).val = (shellVertex shift reverse b).val at hv
      exact congrArg (Fin.castAdd 1) (shellVertex_injective hk shift reverse (Fin.ext hv))
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell,relabel_deep] at hv
      change (shellVertex shift reverse a).val = k+b.val at hv
      have hlt := (shellVertex shift reverse a).isLt
      omega
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell,relabel_deep] at hv
      change k+a.val = (shellVertex shift reverse b).val at hv
      have hlt := (shellVertex shift reverse b).isLt
      omega
    · intro b _
      exact congrArg (Fin.natAdd k) (Subsingleton.elim a b)

def adjacencyCode {k : ℕ} (adj : Fin (k+1) → Fin (k+1) → Bool) : ℕ :=
  ∑ a : Fin (k+1), ∑ b : Fin (k+1),
    if a < b ∧ adj a b = true then 2^(a.val*(k+1)+b.val) else 0

structure Family (k m : ℕ) where
  entry : Fin m → Entry k
  code : Fin m → ℕ

def Family.index {k m : ℕ} (f : Family k m) : Array (Fin m) :=
  (List.finRange m).toArray.qsort (fun a b => decide (f.code a < f.code b))

def Family.rowCheckWith {k m : ℕ} (f : Family k m) (index : Array (Fin m))
    (S : Finset (Fin k)) (T : Classification.OneDeepGrammar.Chords k) (shift : Fin k) (reverse : Bool) : Bool :=
  let code := adjacencyCode (fun a b =>
    Classification.OneDeepGrammar.adj S T (relabel shift reverse a) (relabel shift reverse b))
  let chosen := DiskCovering.Exact.Certificate.FinsetMembershipIndex.search f.code index code (index.size+1) 0 index.size
  if h : chosen < index.size then
    decide (∀ a b : Fin (k+1), (f.entry index[chosen]).adj a b =
      Classification.OneDeepGrammar.adj S T (relabel shift reverse a) (relabel shift reverse b))
  else false

def Family.check {k m : ℕ} (f : Family k m) : Bool :=
  (List.finRange m).all (fun i => decide (f.code i = adjacencyCode (f.entry i).adj)) &&
    (let index := f.index;
      (Finset.univ : Finset (Fin k)).powerset.checkAll fun S =>
        if 4 ≤ S.card then
          (Classification.OneDeepGrammar.catalog S).checkAll fun T =>
            (List.finRange k).all (fun shift => [false,true].all
              (fun reverse => f.rowCheckWith index S T shift reverse))
        else true)

theorem Family.row_sound {k m : ℕ} (f : Family k m) (index : Array (Fin m))
    (S : Finset (Fin k)) (T : Classification.OneDeepGrammar.Chords k) (shift : Fin k) (reverse : Bool)
    (hc : f.rowCheckWith index S T shift reverse = true) :
    ∃ i : Fin m, ∀ a b : Fin (k+1), (f.entry i).adj a b =
      Classification.OneDeepGrammar.adj S T (relabel shift reverse a) (relabel shift reverse b) := by
  dsimp only [Family.rowCheckWith] at hc
  split_ifs at hc with hi
  exact ⟨index[_]'hi,of_decide_eq_true hc⟩

/-- Full original grammar, every shell frame, and no unproved invariance
of the cyclic structural predicates. The evaluated gate visits them all. -/
theorem Family.complete {k m : ℕ} (f : Family k m) (hc : f.check = true)
    (S : Finset (Fin k)) (T : Classification.OneDeepGrammar.Chords k)
    (hS : 4 ≤ S.card) (hT : T ∈ Classification.OneDeepGrammar.catalog S)
    (shift : Fin k) (reverse : Bool) :
    ∃ i : Fin m, ∀ a b : Fin (k+1), (f.entry i).adj a b =
      Classification.OneDeepGrammar.adj S T (relabel shift reverse a) (relabel shift reverse b) := by
  have hall := (Bool.and_eq_true_iff.mp hc).2
  have hSCheck := (Finset.checkAll_eq_true _ _).mp hall S
    (Finset.mem_powerset.mpr (Finset.subset_univ S))
  rw [ite_eq_left hS] at hSCheck
  have ht := (Finset.checkAll_eq_true _ _).mp hSCheck T hT
  have hr := List.all_eq_true.mp (List.all_eq_true.mp ht shift
    (List.mem_finRange shift)) reverse (by cases reverse <;> simp)
  exact f.row_sound f.index S T shift reverse hr

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def physical {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (shift : Fin D.size) (reverse : Bool) : Fin (k+1) → Fin C.siteCount :=
  Fin.addCases (fun a => D.vertex (shellVertex shift reverse (Fin.cast hk.symm a)))
    (fun _ : Fin 1 => C.originLabel)

@[simp] theorem physical_shell {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (shift : Fin D.size) (reverse : Bool) (a : Fin k) :
    physical C D hk shift reverse (a.castAdd 1) =
      D.vertex (shellVertex shift reverse (Fin.cast hk.symm a)) := by
  simp only [physical,Fin.addCases_left]

@[simp] theorem physical_deep {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (shift : Fin D.size) (reverse : Bool) (d : Fin 1) :
    physical C D hk shift reverse (Fin.natAdd k d) = C.originLabel := by
  simp only [physical,Fin.addCases_right]

theorem mapped_site (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (shift : Fin D.size) (reverse : Bool) (a : Fin (D.size+1)) :
    Classification.OneDeepGrammar.site C D (relabel shift reverse a) =
      physical C D rfl shift reverse a := by
  refine Fin.addCases ?_ ?_ a
  · intro a
    simp only [relabel_shell,Classification.OneDeepGrammar.site_shell,physical_shell,Fin.cast_eq_self]
  · intro d
    simp only [relabel_deep,Classification.OneDeepGrammar.site_root,physical_deep]

theorem physical_injective {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (shift : Fin D.size) (reverse : Bool) :
    Function.Injective (physical C D hk shift reverse) := by
  subst k
  have he : physical C D rfl shift reverse =
      Classification.OneDeepGrammar.site C D ∘ relabel shift reverse := by
    funext a
    exact (mapped_site C D shift reverse a).symm
  rw [he]
  exact (Classification.OneDeepGrammar.site_injective C D).comp
    (relabel_injective (Classification.ShellChordFilling.shell_size_le_twelve C D) shift reverse)

/-- Arbitrary real one-deep competitor -> an ORIGINAL bounded catalogue
index in the caller's support-word frame, with all actual adjacencies. -/
theorem Family.actual_entry_reframed {k m : ℕ} (f : Family k m) (hc : f.check=true)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (hk : D.size=k)
    (hd : C.blockDeep.card=1) (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (hn : k=9 ∨ k=10) (shift : Fin D.size) (reverse : Bool) :
    ∃ i : Fin m, ∀ a b : Fin (k+1), (f.entry i).adj a b = true ↔
      VoronoiAdjacent C.centers (physical C D hk shift reverse a)
        (physical C D hk shift reverse b) := by
  subst k
  obtain ⟨i,hi⟩ := f.complete hc (Classification.OneDeepShellOrder.Neighbors C D)
    (Classification.OneDeepGrammar.actualChords C D) (C.oneDeep_neighborIndices_card D hd)
    (Classification.OneDeepGrammar.actual_mem_catalog C D hd hdeep hn) shift reverse
  refine ⟨i,?_⟩
  intro a b
  rw [hi a b]
  have hh := Classification.OneDeepGrammar.actual_adj C D (relabel shift reverse a) (relabel shift reverse b)
  simpa only [mapped_site C D shift reverse] using hh





end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFrames
