module

public import DiskCovering.N27.Lower.B16.K8.LayerData
meta import DiskCovering.N27.Lower.B16.K8.LayerData
public import DiskCovering.N27.Lower.Exact.ThreeLabelIncidence
meta import DiskCovering.N27.Lower.Exact.ThreeLabelIncidence

@[expose] public section


/-!
The complete small central classification from local edge incidences.

There is no supplied planar grammar. Once the actual shell has no chord,
the eight shell-edge faces are fixed by their three physical deep labels.
At a shell vertex the three remaining possible faces are indexed by the
three deep pairs. The exact incidence 0 or 2 of every shell-deep edge
allows precisely a direct connection or a path through the third deep
label. Only three shell vertices change color. All sixteen remaining
choices (three route bits and the deep triangle bit) are checked below.
The actual three-clique theorem is essential: incidence equations alone
also allow a nonplanar all-three-detours complex. Whenever all three deep
edges occur, their common actual face is required here and excludes it.

-/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.Classification.ShortPaths
open scoped BigOperators Matrix

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def shell (j : Fin 8) : Fin 11 := j.castAdd 3
def deep (j : Fin 3) : Fin 11 := Fin.natAdd 8 j
def pairs : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
def triangle (a b c : Fin 11) : Finset (Fin 11) := {a,b,c}
def bit (b : Bool) : ℕ := if b then 1 else 0

def innerFace (s : Fin 8) (j : Fin 8) : Finset (Fin 11) :=
  triangle (shell j) (shell (next j)) (deep (colors s j))

def bridgeFace (j : Fin 8) (p : Fin 3) : Finset (Fin 11) :=
  triangle (shell j) (deep (pairs p).1) (deep (pairs p).2)

def faces (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool) (central : Bool) :
    Finset (Finset (Fin 11)) :=
  Finset.univ.image (innerFace s) ∪
    (Finset.univ.filter (fun jp : Fin 8 × Fin 3 => bridge jp.1 jp.2=true)).image
      (fun jp => bridgeFace jp.1 jp.2) ∪
    if central then {triangle (deep 0) (deep 1) (deep 2)} else ∅

def incidence (F : Finset (Finset (Fin 11))) (a b : Fin 11) : ℕ :=
  (F.filter (fun f => a∈f ∧ b∈f)).card

abbrev localCount := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.localCount
abbrev LocalValid := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.LocalValid
abbrev pattern := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.pattern
abbrev checkLocal := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.checkLocal
theorem local_checked : checkLocal=true := DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.local_checked
theorem local_complete (a b : Fin 3) (row : Fin 3 → Bool)
    (h : LocalValid a b row) : ∃ via : Bool,row=pattern a b via :=
  DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.local_complete a b row h

def switchIndex (s : Fin 8) (j : Fin 8) : Fin 3 :=
  if switches s 0=j then 0 else if switches s 1=j then 1 else 2

theorem switchIndex_switch (s : Fin 8) (t : Fin 3) :
    switchIndex s (switches s t)=t := by
  have h : ∀ s : Fin 8, ∀ t : Fin 3, switchIndex s (switches s t)=t := by
    native_decide
  exact h s t

def bridgePattern (s : Fin 8) (flags : Fin 3 → Bool) (j : Fin 8) : Fin 3 → Bool :=
  pattern (colors s (prev j)) (colors s j) (flags (switchIndex s j))

/-- Local completeness retains one common choice at each of the three
actual color transitions; it does not rename deep labels per face. -/
theorem bridge_complete (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool)
    (h : ∀ j, LocalValid (colors s (prev j)) (colors s j) (bridge j)) :
    ∃ flags : Fin 3 → Bool, bridge=bridgePattern s flags := by
  classical
  have hex (j : Fin 8) := local_complete _ _ (bridge j) (h j)
  let choice : Fin 8 → Bool := fun j => Classical.choose (hex j)
  have hchoice (j : Fin 8) : bridge j=pattern (colors s (prev j)) (colors s j) (choice j) :=
    Classical.choose_spec (hex j)
  let flags : Fin 3 → Bool := fun t => choice (switches s t)
  refine ⟨flags,?_⟩
  funext j p
  rw [hchoice j]
  by_cases hc : colors s (prev j)=colors s j
  · simp only [bridgePattern,pattern,DiskCovering.N27.Lower.Exact.ThreeLabelIncidence.pattern,hc,ite_true]
  · obtain ⟨t,ht⟩ := (switch_complete s j).mp hc
    subst j
    simp only [bridgePattern,switchIndex_switch,flags]

def coreFaceSet (c : Fin 32) : Finset (Finset (Fin 11)) :=
  Finset.univ.image (fun f : Fin 12 => Finset.univ.image (coreFaces c f))

def DeepValid (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool) (central : Bool) : Prop :=
  (∀ p : Fin 3,
    incidence (faces s bridge central) (deep (pairs p).1) (deep (pairs p).2)=0 ∨
    incidence (faces s bridge central) (deep (pairs p).1) (deep (pairs p).2)=2) ∧
  ((∀ p : Fin 3, 0 < incidence (faces s bridge central)
    (deep (pairs p).1) (deep (pairs p).2)) → central=true)

instance (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool) (central : Bool) :
    Decidable (DeepValid s bridge central) := by
  unfold DeepValid
  infer_instance

def CentralComplete : Prop := ∀ s : Fin 8, ∀ flags : Fin 3 → Bool, ∀ central : Bool,
  DeepValid s (bridgePattern s flags) central →
    ∃ k : Fin 4, faces s (bridgePattern s flags) central=coreFaceSet (coreChoice s k)

opaque CentralComplete.decision : Decidable CentralComplete := by
  unfold CentralComplete
  infer_instance

def checkCentral : Bool := @decide CentralComplete CentralComplete.decision

theorem central_checked : checkCentral=true := by native_decide

private theorem central_decided : CentralComplete :=
  @of_decide_eq_true CentralComplete CentralComplete.decision central_checked

/-- Every central patch satisfying the actual edge incidences belongs to
one of the four complete twelve-face patches for its same color state. -/
theorem central_complete (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool) (central : Bool)
    (hl : ∀ j, LocalValid (colors s (prev j)) (colors s j) (bridge j))
    (hd : DeepValid s bridge central) :
    ∃ k : Fin 4, faces s bridge central=coreFaceSet (coreChoice s k) := by
  obtain ⟨flags,rfl⟩ := bridge_complete s bridge hl
  exact central_decided s flags central hd

private theorem shell_mem_bridge (j k : Fin 8) (p : Fin 3) :
    shell j∈bridgeFace k p ↔ j=k := by
  have h : ∀ j k : Fin 8, ∀ p : Fin 3, shell j∈bridgeFace k p ↔ j=k := by
    native_decide
  exact h j k p

private theorem shell_not_central (j : Fin 8) :
    shell j∉triangle (deep 0) (deep 1) (deep 2) := by
  have h : ∀ j : Fin 8, shell j∉triangle (deep 0) (deep 1) (deep 2) := by
    native_decide
  exact h j

/-- Closed shell-deep incidence includes both incident shell-edge faces. -/
theorem local_incidence (s : Fin 8) (bridge : Fin 8 → Fin 3 → Bool) (central : Bool)
    (j : Fin 8) (d : Fin 3) :
    incidence (faces s bridge central) (shell j) (deep d)=
      localCount (colors s (prev j)) (colors s j) (bridge j) d := by
  have h : ∀ s : Fin 8, ∀ j : Fin 8, ∀ row : Fin 3 → Bool, ∀ d : Fin 3,
      incidence (faces s (fun k => if k=j then row else fun _ => false) false)
        (shell j) (deep d)=localCount (colors s (prev j)) (colors s j) row d := by
    native_decide
  have he : (faces s bridge central).filter (fun f => shell j∈f ∧ deep d∈f)=
      (faces s (fun k => if k=j then bridge j else fun _ => false) false).filter
        (fun f => shell j∈f ∧ deep d∈f) := by
    ext f
    simp only [faces,Finset.mem_filter,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro ⟨(hbase | hbridge) | hcentral,hj,hd⟩
      · exact ⟨Or.inl (Or.inl hbase),hj,hd⟩
      · obtain ⟨⟨k,p⟩,hk,rfl⟩ := hbridge
        have hkj : k=j := ((shell_mem_bridge j k p).mp hj).symm
        subst k
        exact ⟨Or.inl (Or.inr ⟨(j,p),by simpa using hk,rfl⟩),hj,hd⟩
      · cases central
        · simp at hcentral
        · have hf : f=triangle (deep 0) (deep 1) (deep 2) := by simpa using hcentral
          subst f
          exact False.elim (shell_not_central j hj)
    · rintro ⟨(hbase | hbridge) | hcentral,hj,hd⟩
      · exact ⟨Or.inl (Or.inl hbase),hj,hd⟩
      · obtain ⟨⟨k,p⟩,hk,rfl⟩ := hbridge
        have hkj : k=j := ((shell_mem_bridge j k p).mp hj).symm
        subst k
        exact ⟨Or.inl (Or.inr ⟨(j,p),by simpa using hk,rfl⟩),hj,hd⟩
      · simp at hcentral
  exact (congrArg Finset.card he).trans (h s j (bridge j) d)

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar
