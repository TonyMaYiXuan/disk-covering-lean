module

public import DiskCovering.N27.Lower.Classification.SupportWordEncoding
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore
public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

/-! The original central catalogues in the SAME shell frame as a canonical
support word. A finite row preserves the complete adjacency matrix. The
single deep flip is global and is composed with the original entrance's
deep ordering before any actual center or face is used. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Certificate.TwoDeepGraph
open Classification.SupportWordEncoding DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def deepFrame (flip : Bool) : Fin 2 ≃ Fin 2 :=
  if flip then Equiv.swap 0 1 else Equiv.refl _

@[simp] theorem deepFrame_compose (a b : Bool) (d : Fin 2) :
    deepFrame a (deepFrame b d) = deepFrame (Bool.xor a b) d := by
  cases a <;> cases b <;> fin_cases d <;> simp [deepFrame]

def relabel {k : ℕ} (shift : Fin k) (reverse flip : Bool) :
    Fin (k+2) → Fin (k+2) :=
  Fin.addCases (fun i => (shellVertex shift reverse i).castAdd 2)
    (fun d => Fin.natAdd k (deepFrame flip d))

@[simp] theorem relabel_shell {k : ℕ} (shift : Fin k) (reverse flip : Bool)
    (a : Fin k) :
    relabel shift reverse flip (a.castAdd 2) =
      (shellVertex shift reverse a).castAdd 2 := by
  simp only [relabel,Fin.addCases_left]

@[simp] theorem relabel_deep {k : ℕ} (shift : Fin k) (reverse flip : Bool)
    (d : Fin 2) :
    relabel shift reverse flip (Fin.natAdd k d) = Fin.natAdd k (deepFrame flip d) := by
  simp only [relabel,Fin.addCases_right]

theorem relabel_injective {k : ℕ} (hk : k ≤ 12)
    (shift : Fin k) (reverse flip : Bool) :
    Function.Injective (relabel shift reverse flip) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell] at hv
      change (shellVertex shift reverse a).val = (shellVertex shift reverse b).val at hv
      exact congrArg (Fin.castAdd 2) (shellVertex_injective hk shift reverse (Fin.ext hv))
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell,relabel_deep] at hv
      change (shellVertex shift reverse a).val = k+(deepFrame flip b).val at hv
      have hlt := (shellVertex shift reverse a).isLt
      omega
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_shell,relabel_deep] at hv
      change k+(deepFrame flip a).val = (shellVertex shift reverse b).val at hv
      have hlt := (shellVertex shift reverse b).isLt
      omega
    · intro b he
      have hv := congrArg Fin.val he
      simp only [relabel_deep] at hv
      change k+(deepFrame flip a).val = k+(deepFrame flip b).val at hv
      exact congrArg (Fin.natAdd k) ((deepFrame flip).injective (Fin.ext (by omega)))

@[simp] theorem labelPermutation_deep {k : ℕ} (flip : Bool) (d : Fin 2) :
    labelPermutation k flip (Fin.natAdd k d) = Fin.natAdd k (deepFrame flip d) := by
  cases flip <;> fin_cases d <;> simp [labelPermutation,deepPermutation,deepFrame]

theorem relabel_compose_deep {k : ℕ} (shift : Fin k) (reverse a b : Bool)
    (v : Fin (k+2)) :
    labelPermutation k a (relabel shift reverse b v) =
      relabel shift reverse (Bool.xor a b) v := by
  refine Fin.addCases ?_ ?_ v
  · intro v
    simp only [relabel_shell,labelPermutation_shell]
  · intro v
    simp only [relabel_deep,labelPermutation_deep,deepFrame_compose]

/-- Original sparse upper-triangle stride k+2, including its zero diagonal.
The separate mask binding gate checks EVERY ordered pair against the
original graph provider, so this representation cannot discard an edge. -/
def maskAdj {k : ℕ} (code : ℕ) (a b : Fin (k+2)) : Bool :=
  decide (a ≠ b ∧ (code / 2^(min a.val b.val*(k+2)+max a.val b.val))%2 = 1)

structure Family (k m : ℕ) where
  graph : Fin m → DiskCovering.Exact.Certificate.TwoDeepGraph.Data k
  masks : Array ℕ
  answers : Array ℕ

def Family.mask {k m : ℕ} (f : Family k m) (i : Fin m) : ℕ :=
  f.masks[i.val]?.getD 0

def key {k m : ℕ} (i : Fin m) (shift : Fin k) (reverse : Bool) : ℕ :=
  (i.val*k+shift.val)*2+if reverse then 1 else 0

def Family.answer {k m : ℕ} (f : Family k m)
    (i : Fin m) (shift : Fin k) (reverse : Bool) : ℕ :=
  f.answers[key i shift reverse]?.getD 0

def Family.maskCheck {k m : ℕ} (f : Family k m) (i : Fin m) : Bool :=
  decide (i.val < f.masks.size ∧
    ∀ a b : Fin (k+2),maskAdj (f.mask i) a b = (f.graph i).adj a b)

def Family.rowCheck {k m : ℕ} (f : Family k m)
    (i : Fin m) (shift : Fin k) (reverse : Bool) : Bool :=
  decide (key i shift reverse < f.answers.size) &&
    if hi : f.answer i shift reverse/2 < m then
      decide (∀ a b : Fin (k+2),
        maskAdj (f.mask ⟨f.answer i shift reverse/2,hi⟩) a b =
          maskAdj (f.mask i)
            (relabel shift reverse (decide (f.answer i shift reverse%2=1)) a)
            (relabel shift reverse (decide (f.answer i shift reverse%2=1)) b))
    else false

def Family.check {k m : ℕ} (f : Family k m) : Bool :=
  decide (f.masks.size=m ∧ f.answers.size=m*k*2) &&
    ((List.finRange m).all f.maskCheck &&
      (List.finRange m).all (fun i => (List.finRange k).all (fun shift =>
        [false,true].all (fun reverse => f.rowCheck i shift reverse))))

theorem Family.mask_sound {k m : ℕ} (f : Family k m) (hc : f.check = true)
    (i : Fin m) (a b : Fin (k+2)) :
    maskAdj (f.mask i) a b = (f.graph i).adj a b := by
  have hm := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).1
  have hi := List.all_eq_true.mp hm i (List.mem_finRange i)
  exact (of_decide_eq_true hi).2 a b

/-- The answer is a checked ORIGINAL bounded index and ONE global flip.
No default array read or out-of-range index can enter this conclusion. -/
theorem Family.complete {k m : ℕ} (f : Family k m) (hc : f.check = true)
    (i : Fin m) (shift : Fin k) (reverse : Bool) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target m, ∀ a b : Fin (k+2),
      (f.graph t.original).adj a b =
        (f.graph i).adj (relabel shift reverse t.flip a) (relabel shift reverse t.flip b) := by
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).2).2
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hh i (List.mem_finRange i)) shift (List.mem_finRange shift))
      reverse (by cases reverse <;> simp)
  unfold Family.rowCheck at hrow
  have he := (Bool.and_eq_true_iff.mp hrow).2
  by_cases hi : f.answer i shift reverse/2 < m
  · rw [dite_eq_left hi] at he
    let t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target m :=
      ⟨⟨f.answer i shift reverse/2,hi⟩,decide (f.answer i shift reverse%2=1)⟩
    refine ⟨t,?_⟩
    intro a b
    exact (f.mask_sound hc t.original a b).symm.trans
      (((of_decide_eq_true he) a b).trans
        (f.mask_sound hc i (relabel shift reverse t.flip a) (relabel shift reverse t.flip b)))
  · simp only [dite_eq_right hi,Bool.false_eq_true] at he

theorem shellVertex_cast {k n : ℕ} (h : k=n) (shift a : Fin k) (reverse : Bool) :
    Fin.cast h (shellVertex shift reverse a) =
      shellVertex (Fin.cast h shift) reverse (Fin.cast h a) := by
  subst n
  rfl

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- This is the final physical map. It uses the caller's original D;
owners are handled by the same canonical OII frame outside this block. -/
def physical {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) : Fin (k+2) → Fin C.siteCount :=
  Fin.addCases (fun a => D.vertex (shellVertex shift reverse (Fin.cast hk.symm a)))
    (fun d => Classification.CentralBlockLabels.deep C (Fin.cast hd.symm (deepFrame flip d)))

@[simp] theorem physical_shell {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) (a : Fin k) :
    physical C D hk hd shift reverse flip (a.castAdd 2) =
      D.vertex (shellVertex shift reverse (Fin.cast hk.symm a)) := by
  simp only [physical,Fin.addCases_left]

@[simp] theorem physical_deep {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) (d : Fin 2) :
    physical C D hk hd shift reverse flip (Fin.natAdd k d) =
      Classification.CentralBlockLabels.deep C (Fin.cast hd.symm (deepFrame flip d)) := by
  simp only [physical,Fin.addCases_right]

theorem actual_deep_base {k : ℕ} (E : ActualTwoDeepGraph C k) (d : Fin 2) :
    E.deep d = Classification.CentralBlockLabels.deep C
      (Fin.cast E.deep_count.symm (deepFrame E.deepFlip d)) := rfl

/-- Both the old catalogue swap and the ordering swap are absorbed into
one final bit, while the shell uses exactly the support word vertex map. -/
theorem ordered_physical {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) :
    let E : ActualTwoDeepGraph C k := ⟨D,hk,hd,false⟩
    ∀ a : Fin (k+2),
      E.ordered.site (relabel (Fin.cast hk shift) reverse flip a) =
        physical C D hk hd shift reverse (Bool.xor E.ordered.deepFlip flip) a := by
  intro E a
  refine Fin.addCases ?_ ?_ a
  · intro a
    simp only [relabel_shell,Classification.ActualTwoDeepGraph.site,Fin.addCases_left,
      Classification.ActualTwoDeepGraph.ordered_shell,physical_shell]
    change D.vertex (Fin.cast hk.symm (shellVertex (Fin.cast hk shift) reverse a)) = _
    congr 1
    have hshift : Fin.cast hk.symm (Fin.cast hk shift) = shift := Fin.ext rfl
    simpa only [hshift] using shellVertex_cast hk.symm (Fin.cast hk shift) a reverse
  · intro d
    simp only [relabel_deep,Classification.ActualTwoDeepGraph.site,Fin.addCases_right,
      physical_deep,actual_deep_base,deepFrame_compose]

theorem physical_injective {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) :
    Function.Injective (physical C D hk hd shift reverse flip) := by
  have hs : Function.Injective
      (fun a : Fin k => D.vertex (shellVertex shift reverse (Fin.cast hk.symm a))) :=
    D.vertex.injective.comp ((shellVertex_injective
      (Classification.ShellChordFilling.shell_size_le_twelve C D) shift reverse).comp
        (finCongr hk.symm).injective)
  have hd' : Function.Injective (fun d : Fin 2 =>
      Classification.CentralBlockLabels.deep C (Fin.cast hd.symm (deepFrame flip d))) :=
    (Classification.CentralBlockLabels.deep_injective C).comp
      ((finCongr hd.symm).injective.comp (deepFrame flip).injective)
  have hsep (a : Fin k) (d : Fin 2) :
      D.vertex (shellVertex shift reverse (Fin.cast hk.symm a)) ≠
        Classification.CentralBlockLabels.deep C (Fin.cast hd.symm (deepFrame flip d)) := by
    intro he
    exact (Finset.mem_sdiff.mp (Classification.CentralBlockLabels.deep_mem C _)).2
      (he ▸ (Finset.mem_inter.mp (D.vertex_mem _)).2)
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact congrArg (Fin.castAdd 2) (hs (by simpa only [physical_shell] using he))
    · intro b he
      exact (hsep a b (by simpa only [physical_shell,physical_deep] using he)).elim
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact (hsep b a (by simpa only [physical_shell,physical_deep] using he.symm)).elim
    · intro b he
      exact congrArg (Fin.natAdd k) (hd' (by simpa only [physical_deep] using he))

/-- Every clique keeps its single original face and original face witness. -/
theorem original_face {k : ℕ} (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)
    (hk : D.size=k) (hd : C.blockDeep.card=2)
    (shift : Fin D.size) (reverse flip : Bool) {a b c : Fin (k+2)}
    (hab : VoronoiAdjacent C.centers (physical C D hk hd shift reverse flip a)
      (physical C D hk hd shift reverse flip b))
    (hbc : VoronoiAdjacent C.centers (physical C D hk hd shift reverse flip b)
      (physical C D hk hd shift reverse flip c))
    (hca : VoronoiAdjacent C.centers (physical C D hk hd shift reverse flip c)
      (physical C D hk hd shift reverse flip a)) :
    ∃ F : C.Face,
      F.val = {physical C D hk hd shift reverse flip a,
        physical C D hk hd shift reverse flip b,physical C D hk hd shift reverse flip c} ∧
      ∀ v ∈ F.val,sqDist (C.faceWitness F) (C.centers v) ≤ C.coveringRadius^2 := by
  let F := C.cliqueFace hab hbc hca
  exact ⟨F,C.cliqueFace_labels hab hbc hca,fun v hv => C.faceWitness_rods F hv⟩






end
end DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreFrames
