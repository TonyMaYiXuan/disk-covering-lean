module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.B16.K8.CentralGrammar

@[expose] public section

/-! Finite templates and tests on actual member lists for the eight-shell diagram. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar DiskCovering.N27.Lower.Residual

def owner (i : Fin 16) : Fin 27 := i.castAdd 11
def shell (j : Fin 8) : Fin 27 := ⟨16+j.val,by omega⟩
def deep (d : Fin 3) : Fin 27 := ⟨24+d.val,by omega⟩
def block (a : Fin 11) : Fin 27 := ⟨16+a.val,by omega⟩
def tri (a b c : Fin 27) : Finset (Fin 27) := {a,b,c}
def outer (_s : Fin 8) (j : Fin 8) : Finset (Fin 27) :=
  tri (shell j) (shell (next j)) (owner (DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j))
def inner (s : Fin 8) (j : Fin 8) : Finset (Fin 27) :=
  tri (shell j) (shell (next j)) (deep (colors s j))
def fan (i : Fin 16) (j : Fin 8) : Finset (Fin 27) := tri (owner i) (owner (ownerNext i)) (shell j)
def bridge (j : Fin 8) (p : Fin 3) : Finset (Fin 27) :=
  tri (shell j) (deep (pairs p).1) (deep (pairs p).2)
def central : Finset (Fin 27) := tri (deep 0) (deep 1) (deep 2)
def known (s : Fin 8) : Finset (Finset (Fin 27)) :=
  Finset.univ.image (outer s) ∪ Finset.univ.image (inner s)
def coreCandidates (s : Fin 8) : Finset (Finset (Fin 27)) :=
  Finset.univ.image (inner s) ∪ Finset.univ.image (fun jp : Fin 8 × Fin 3 => bridge jp.1 jp.2) ∪ {central}
def templates (s : Fin 8) : Finset (Finset (Fin 27)) :=
  known s ∪ Finset.univ.image (fun ij : Fin 16 × Fin 8 => fan ij.1 ij.2) ∪
    Finset.univ.image (fun jp : Fin 8 × Fin 3 => bridge jp.1 jp.2) ∪ {central}

def edge (a b : Fin 27) : Bool := decide (a≠b ∧
  if a.val<16 then
    if b.val<16 then ((a.val+1)%16=b.val ∨ (b.val+1)%16=a.val) else b.val<24
  else if b.val<16 then a.val<24
  else if a.val<24 ∧ b.val<24 then
    ((a.val-16+1)%8=b.val-16 ∨ (b.val-16+1)%8=a.val-16)
  else True)

def ShellPairs (s : Fin 8) (f : Finset (Fin 27)) : Prop :=
  ∀ j : Fin 8, shell j∈f → shell (next j)∈f → f=outer s j ∨ f=inner s j

def checkShellPairs (s : Fin 8) (f : Finset (Fin 27)) : Bool :=
  (Finset.univ : Finset (Fin 8)).checkAll (fun j =>
    decide (shell j ∈ f → shell (next j) ∈ f → f = outer s j ∨ f = inner s j))

instance (s : Fin 8) (f : Finset (Fin 27)) : Decidable (ShellPairs s f) :=
  decidable_of_iff (checkShellPairs s f = true)
    (by simp only [ShellPairs, checkShellPairs, Finset.checkAll_eq_true,
      Finset.mem_univ, true_implies, decide_eq_true_eq])

@[noinline] def classifyAt (s : Fin 8) (allowed : Finset (Finset (Fin 27))) : Bool :=
  (Finset.univ : Finset (Fin 27)).checkAll (fun a =>
    (Finset.univ : Finset (Fin 27)).checkAll (fun b =>
      (Finset.univ : Finset (Fin 27)).checkAll (fun c =>
        decide (edge a b = true → edge b c = true → edge c a = true →
          ShellPairs s (tri a b c) → tri a b c ∈ allowed))))

def classifyCheck : Bool :=
  (Finset.univ : Finset (Fin 8)).checkAll (fun s => classifyAt s (templates s))

def touch (a b : Fin 27) (f : Finset (Fin 27)) : Prop := a∈f ∧ b∈f

instance (a b : Fin 27) (f : Finset (Fin 27)) : Decidable (touch a b f) :=
  inferInstanceAs (Decidable (a ∈ f ∧ b ∈ f))

def fanLocal (s : Fin 8) (i : Fin 16) (j : Fin 8) (before after : Bool) :
    Finset (Finset (Fin 27)) :=
  (known s).filter (touch (owner i) (shell j)) ∪
    (if before then {fan (ownerPrev i) j} else ∅) ∪
    (if after then {fan i j} else ∅)

def inBlock (f : Finset (Fin 27)) : Prop := ∀ a∈f, 16≤a.val

instance (f : Finset (Fin 27)) : Decidable (inBlock f) :=
  decidable_of_iff (f.checkAll (fun a => decide (16 ≤ a.val)) = true) (by simp [inBlock])

def embed (f : Finset (Fin 11)) : Finset (Fin 27) := f.image block

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
