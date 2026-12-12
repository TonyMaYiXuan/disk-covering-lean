module

public import DiskCovering.N25.Lower.B15.K9.Exterior.SparseFaces
public import DiskCovering.N25.Lower.B15.K9.Core.Actual
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification

/-- All terminal labels are attached to the very same patch as the OSS faces.
The central index change also covers reflected and shifted copies of a core. -/
structure CoreLabels {ρ : ℝ} {C : Prepared25 ρ} {w : Word} (T : SparseOriginal C w) where
  params : Core.NineCore.Actual.Parameters C
  index : Fin 10 → Fin 10
  binding : ∀ j, T.site (inner j) = Core.NineCore.Actual.label C T.boundary params (index j)

def CoreLabels.pull {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) (f : Finset Nat) : Finset Nat :=
  (Finset.univ.filter (fun j : Fin 10 => (K.index j).val ∈ f)).image Fin.val

noncomputable def CoreLabels.faces {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) : Finset (Finset Nat) :=
  (Core.NineCore.Actual.actualFaces C T.boundary K.params).image K.pull

theorem CoreLabels.faces_eq_cliques {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) :
    K.faces = (Core.NineCore.cliqueFaces (Core.NineCore.Actual.chords C T.boundary K.params)
      (Core.NineCore.Actual.neighbors C T.boundary K.params)).image K.pull := by
  rw [CoreLabels.faces,Core.NineCore.Actual.actualFaces_eq_cliques]

theorem CoreLabels.mem_pull {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) (j : Fin 10) (f : Finset Nat) :
    j.val ∈ K.pull f ↔ (K.index j).val ∈ f := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    have eqn : v = j := Fin.ext he
    simpa only [eqn] using (Finset.mem_filter.mp hv).2
  · intro h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

def fits (faces : Finset (Finset Nat)) : Kind → Bool
  | .physical _ _ _ => false
  | .central a b c => faces.checkAny (fun f => decide (a.val∈f ∧ b.val∈f ∧ c.val∈f))
  | _ => true

theorem CoreLabels.available {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (K : CoreLabels T) (k : Kind) (fit : fits K.faces k = true) : T.Available k := by
  cases k with
  | isolated _ => trivial
  | adjacentOwners _ => trivial
  | outside _ => trivial
  | unitStep _ => trivial
  | physical a b c => cases fit
  | central a b c =>
    obtain ⟨row,hrow,hr⟩ := (Finset.checkAny_eq_true _ _).mp fit
    obtain ⟨ha,hb,hc⟩ := of_decide_eq_true hr
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hrow
    let P := Core.NineCore.Actual.coreParameters C K.params
    have member (j : Fin 10) (hj : j.val ∈ K.pull f) :
        T.site (inner j) ∈ Classification.GeneralCentralCoreActual.transport C T.boundary P f := by
      rw [K.binding]
      exact (Classification.GeneralCentralCoreActual.mem_transport C T.boundary P _ _).mpr ((K.mem_pull j f).mp hj)
    apply (Common.central C T.boundary P hf).of_subset
    intro v hv
    rcases Finset.mem_insert.mp hv with h | hv
    · simpa only [h] using member a ha
    rcases Finset.mem_insert.mp hv with h | hv
    · simpa only [h] using member b hb
    · simpa only [Finset.mem_singleton.mp hv] using member c hc

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
