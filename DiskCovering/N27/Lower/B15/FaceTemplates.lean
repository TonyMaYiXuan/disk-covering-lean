module

public import DiskCovering.N27.Lower.B15.SourceFaces
meta import DiskCovering.N27.Lower.B15.SourceFaces
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section


/-! Small finite shape calculations after actual chord exclusion.  The
finite vertices retain all fifteen owner, nine shell, and three deep
labels.  Only numerical labels and cardinalities occur in these checks. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates
open DiskCovering.N27.Lower.B15.Classification.B15LayerData DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar DiskCovering.N27.Lower.Residual
set_option maxHeartbeats 400000
set_option maxRecDepth 65536

def owner (i : Fin 15) : Fin 27 := i.castAdd 12
def shell (j : Fin 9) : Fin 27 := ⟨15+j.val,by omega⟩
def deep (d : Fin 3) : Fin 27 := ⟨24+d.val,by omega⟩
def block (a : Fin 12) : Fin 27 := ⟨15+a.val,by omega⟩
def tri (a b c : Fin 27) : Finset (Fin 27) := {a,b,c}
def outer (s : Fin 20) (j : Fin 9) : Finset (Fin 27) :=
  tri (shell j) (shell (next j)) (owner (Elimination.Residual.B15SupportTargets.support (stateWord s) j))
def inner (s : Fin 20) (j : Fin 9) : Finset (Fin 27) :=
  tri (shell j) (shell (next j)) (deep (colors s j))
def fan (i : Fin 15) (j : Fin 9) : Finset (Fin 27) := tri (owner i) (owner (ownerNext i)) (shell j)
def bridge (j : Fin 9) (p : Fin 3) : Finset (Fin 27) :=
  tri (shell j) (deep (pairs p).1) (deep (pairs p).2)
def central : Finset (Fin 27) := tri (deep 0) (deep 1) (deep 2)
def known (s : Fin 20) : Finset (Finset (Fin 27)) :=
  Finset.univ.image (outer s) ∪ Finset.univ.image (inner s)
def coreCandidates (s : Fin 20) : Finset (Finset (Fin 27)) :=
  Finset.univ.image (inner s) ∪ Finset.univ.image (fun jp : Fin 9 × Fin 3 => bridge jp.1 jp.2) ∪ {central}
def templates (s : Fin 20) : Finset (Finset (Fin 27)) :=
  known s ∪ Finset.univ.image (fun ij : Fin 15 × Fin 9 => fan ij.1 ij.2) ∪
    Finset.univ.image (fun jp : Fin 9 × Fin 3 => bridge jp.1 jp.2) ∪ {central}

def edge (a b : Fin 27) : Bool := decide (a≠b ∧
  if a.val<15 then
    if b.val<15 then ((a.val+1)%15=b.val ∨ (b.val+1)%15=a.val) else b.val<24
  else if b.val<15 then a.val<24
  else if a.val<24 ∧ b.val<24 then
    ((a.val-15+1)%9=b.val-15 ∨ (b.val-15+1)%9=a.val-15)
  else True)

theorem edge_owner_owner (i j : Fin 15) :
    edge (owner i) (owner j)=true ↔ ownerNext i=j ∨ ownerNext j=i := by
  have h : ∀ i j : Fin 15,
    edge (owner i) (owner j)=true ↔ ownerNext i=j ∨ ownerNext j=i := by native_decide
  exact h i j

theorem edge_owner_shell (i : Fin 15) (j : Fin 9) : edge (owner i) (shell j)=true := by
  have h : ∀ i : Fin 15, ∀ j : Fin 9, edge (owner i) (shell j)=true := by native_decide
  exact h i j

theorem edge_shell_shell (i j : Fin 9) :
    edge (shell i) (shell j)=true ↔ next i=j ∨ next j=i := by
  have h : ∀ i j : Fin 9,
    edge (shell i) (shell j)=true ↔ next i=j ∨ next j=i := by native_decide
  exact h i j

theorem edge_shell_deep (i : Fin 9) (j : Fin 3) : edge (shell i) (deep j)=true := by
  have h : ∀ i : Fin 9, ∀ j : Fin 3, edge (shell i) (deep j)=true := by native_decide
  exact h i j

theorem edge_deep_deep (i j : Fin 3) (hij : i≠j) : edge (deep i) (deep j)=true := by
  have h : ∀ i j : Fin 3, i≠j → edge (deep i) (deep j)=true := by native_decide
  exact h i j hij

theorem edge_comm (a b : Fin 27) : edge a b=edge b a := by
  have h : ∀ a b : Fin 27, edge a b=edge b a := by native_decide
  exact h a b

def ShellPairs (s : Fin 20) (f : Finset (Fin 27)) : Prop :=
  ∀ j : Fin 9, shell j∈f → shell (next j)∈f → f=outer s j ∨ f=inner s j

instance (s : Fin 20) (f : Finset (Fin 27)) : Decidable (ShellPairs s f) := by
  unfold ShellPairs
  infer_instance

def ClassificationPass : Prop :=
  ∀ s : Fin 20, ∀ a b c : Fin 27,
  edge a b=true → edge b c=true → edge c a=true →
  ShellPairs s (tri a b c) → tri a b c∈templates s

opaque classificationDecision : Decidable ClassificationPass := by
  unfold ClassificationPass
  infer_instance

def classifyCheck : Bool := @decide ClassificationPass classificationDecision

theorem classify_checked : classifyCheck=true := by native_decide

theorem classify_triangle (s : Fin 20) (a b c : Fin 27)
    (hab : edge a b=true) (hbc : edge b c=true) (hca : edge c a=true)
    (hp : ShellPairs s (tri a b c)) : tri a b c∈templates s :=
  (@of_decide_eq_true ClassificationPass classificationDecision classify_checked) s a b c hab hbc hca hp

def touch (a b : Fin 27) (f : Finset (Fin 27)) : Prop := a∈f ∧ b∈f

instance (a b : Fin 27) (f : Finset (Fin 27)) : Decidable (touch a b f) :=
  inferInstanceAs (Decidable (a∈f ∧ b∈f))

theorem fan_touch (s : Fin 20) (i : Fin 15) (j : Fin 9) :
    (templates s).filter (touch (owner i) (shell j))=
      (known s).filter (touch (owner i) (shell j)) ∪ {fan (ownerPrev i) j,fan i j} := by
  have h : ∀ s : Fin 20, ∀ i : Fin 15, ∀ j : Fin 9,
    (templates s).filter (touch (owner i) (shell j))=
      (known s).filter (touch (owner i) (shell j)) ∪ {fan (ownerPrev i) j,fan i j} := by
    native_decide
  exact h s i j

def fanLocal (s : Fin 20) (i : Fin 15) (j : Fin 9) (before after : Bool) :
    Finset (Finset (Fin 27)) :=
  (known s).filter (touch (owner i) (shell j)) ∪
    (if before then {fan (ownerPrev i) j} else ∅) ∪
    (if after then {fan i j} else ∅)

theorem fanLocal_card (s : Fin 20) (i : Fin 15) (j : Fin 9) (before after : Bool) :
    (fanLocal s i j before after).card=bit before+bit after+
      (if Elimination.Residual.B15SupportTargets.support (stateWord s) (prev j)=i then 1 else 0)+
      (if Elimination.Residual.B15SupportTargets.support (stateWord s) j=i then 1 else 0) := by
  have h : ∀ s : Fin 20, ∀ i : Fin 15, ∀ j : Fin 9, ∀ before after : Bool,
    (fanLocal s i j before after).card=bit before+bit after+
      (if Elimination.Residual.B15SupportTargets.support (stateWord s) (prev j)=i then 1 else 0)+
      (if Elimination.Residual.B15SupportTargets.support (stateWord s) j=i then 1 else 0) := by native_decide
  exact h s i j before after

def inBlock (f : Finset (Fin 27)) : Prop := ∀ a∈f, 15≤a.val

instance (f : Finset (Fin 27)) : Decidable (inBlock f) :=
  Finset.decidableDforallFinset (s := f) (p := fun a _ => 15 ≤ a.val)

theorem block_filter (s : Fin 20) : (templates s).filter inBlock=coreCandidates s := by
  have h : ∀ s : Fin 20, (templates s).filter inBlock=coreCandidates s := by native_decide
  exact h s

theorem deep_face_inBlock (s : Fin 20) (d : Fin 3) (f : Finset (Fin 27))
    (hf : f∈templates s) (hd : deep d∈f) : inBlock f := by
  have h : ∀ s : Fin 20, ∀ d : Fin 3,
      (templates s).checkAll (fun f => decide (deep d∈f → inBlock f))=true := by
    native_decide
  have gate : decide (deep d ∈ f → inBlock f) = true :=
    (Finset.checkAll_eq_true (templates s) (fun g => decide (deep d ∈ g → inBlock g))).mp
      (h s d) f hf
  exact (of_decide_eq_true gate) hd

def embed (f : Finset (Fin 12)) : Finset (Fin 27) := f.image block

theorem block_injective : Function.Injective block := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 15+a.val=15+b.val at hh
  omega

@[simp] theorem mem_embed (a : Fin 12) (f : Finset (Fin 12)) : block a∈embed f ↔ a∈f :=
  by
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp h
      exact block_injective hba ▸ hb
    · intro h
      exact Finset.mem_image.mpr ⟨a,h,rfl⟩

theorem embed_injective : Function.Injective embed := by
  intro f g h
  ext a
  rw [← mem_embed,← mem_embed,h]

@[simp] theorem block_shell (j : Fin 9) : block (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.shell j)=shell j := rfl
@[simp] theorem block_deep (d : Fin 3) : block (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.deep d)=deep d := by
  apply Fin.ext
  change 15+(9+d.val)=24+d.val
  omega

theorem embed_inner (s : Fin 20) (j : Fin 9) :
    embed (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.innerFace s j)=inner s j := by
  simp [embed,DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.innerFace,DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.triangle,inner,tri]

theorem embed_bridge (j : Fin 9) (p : Fin 3) :
    embed (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.bridgeFace j p)=bridge j p := by
  simp [embed,DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.bridgeFace,DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.triangle,bridge,tri]

theorem embed_central :
    embed (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.triangle (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.deep 0)
      (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.deep 1) (DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.deep 2))=central := by
  simp [embed,DiskCovering.N27.Lower.B15.Classification.B15CentralGrammar.triangle,central,tri]



end DiskCovering.N27.Lower.B15.Classification.B15FaceTemplates
