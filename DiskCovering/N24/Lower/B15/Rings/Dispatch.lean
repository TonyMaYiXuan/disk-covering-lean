module

public import DiskCovering.N24.Lower.B15.Rings.Targets
meta import DiskCovering.N24.Lower.B15.Rings.Targets

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Targets
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open Exact.Certificate.CompactStream

def planOK (fs : List ℕ) : List (Cap 80) → List ℕ → Bool
  | [],[] => true
  | c::cs,i::ids => (fillings[i]?).any (fun f=>f.check fs c) && planOK fs cs ids
  | _,_ => false

theorem plan_sound {fs : List ℕ} {cs : List (Cap 80)} {ids : List ℕ} (h : planOK fs cs ids=true) :
    ∀ c∈cs,∃ f : Fill,f.check fs c=true := by
  induction cs generalizing ids with
  | nil => simp
  | cons c cs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨hit,tail⟩:=Bool.and_eq_true_iff.mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · cases eq:fillings[i]? with
        | none => simp [eq] at hit
        | some v => exact ⟨v,by simpa [eq] using hit⟩
      · exact ih tail _ hm

def accepted (g : Graph) : Bool :=
  match g.kind with
  | 0 => if h : g.index<970 then signedOK g ⟨_,h⟩ && planOK g.faces (signed ⟨_,h⟩).caps g.fills else false
  | 1 => if h : g.index<10 then sharpOK g ⟨_,h⟩ else false
  | 2 => decide (g.index<36)
  | 3 => decide (g.index<54)
  | _ => false

set_option maxRecDepth 6144 in
theorem all_valid : rows.all accepted=true := by native_decide

def index (j : Fin 2463) := rows.get (j.cast count.symm)
theorem valid (j : Fin 2463) : accepted (index j)=true :=
  List.all_eq_true.mp all_valid _ (List.get_mem rows _)

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}

/-- All signed prices and both sharp placements discharge the strict cover.
Every surviving table has a finite phase label on this very 31-face disk. -/
theorem residual (j : Fin 2463) (P : Placed D hb (index j).faces)
    (hu : D.rho≤comparisonRadius) (below : D.rho<radius)
    (origin : sqNorm (D.center (P.site 23))≤D.rho^2) :
    ((index j).kind=2 ∧ (index j).index<36) ∨ ((index j).kind=3 ∧ (index j).index<54) := by
  let g:=index j
  have ok:=valid j
  change accepted g=true at ok
  change _ ∨ _
  cases h : g.kind with
  | zero =>
    simp only [accepted,h] at ok
    split at ok
    · rename_i lt
      let i : Fin 970:=⟨_,lt⟩
      obtain ⟨shape,plans⟩:=Bool.and_eq_true_iff.mp ok
      have named : pinsOK (signed i) g.faces=true := by
        have v:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).1
        exact (Bool.and_eq_true_iff.mp v.1).2
      exact False.elim (signed_refute P i hu shape origin (DiskCovering.N24.Lower.B15.Rings.Windows.placed_axes P i hu named) (by
        intro c cm hc
        obtain ⟨f,good⟩:=plan_sound plans c cm
        exact fill_bound P i hu c f good hc))
    · contradiction
  | succ n =>
    cases n with
    | zero =>
      simp only [accepted,h] at ok
      split at ok
      · exact False.elim ((not_lt_of_ge (DiskCovering.N24.Lower.B15.Rings.Placed.sharp g _ P ok)) below)
      · contradiction
    | succ n =>
      cases n with
      | zero => exact Or.inl ⟨rfl,of_decide_eq_true (by simpa [accepted,h] using ok)⟩
      | succ n =>
        cases n with
        | zero => exact Or.inr ⟨rfl,of_decide_eq_true (by simpa [accepted,h] using ok)⟩
        | succ n => simp [accepted,h] at ok

end
end DiskCovering.N24.Lower.B15.Rings.Targets
