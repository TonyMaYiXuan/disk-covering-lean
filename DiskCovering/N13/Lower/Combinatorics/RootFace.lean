module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.Orbit.RootFace

variable {V : Type*} [DecidableEq V]

/-- Face families throughout use the original vertex labels. -/
abbrev Complex (V : Type*) := Finset (Finset V)

def cofaces (t : Complex V) (e : Finset V) : Complex V :=
  t.filter (fun f => e ⊆ f)

theorem erase_cofaces (t : Complex V) (f e : Finset V) :
    cofaces (t.erase f) e = (cofaces t e).erase f := by
  ext a
  simp only [cofaces, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem peel_touch (t : Complex V) {f e : Finset V} (hf : f ∈ t) (he : e ⊆ f) :
    (cofaces (t.erase f) e).card + 1 = (cofaces t e).card := by
  rw [erase_cofaces]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hf,he⟩)

theorem peel_away (t : Complex V) {f e : Finset V} (he : ¬ e ⊆ f) :
    cofaces (t.erase f) e = cofaces t e := by
  rw [erase_cofaces]
  ext a
  constructor
  · intro hm
    exact (Finset.mem_erase.mp hm).2
  · intro hm
    exact Finset.mem_erase.mpr ⟨fun heq => he (heq ▸ (Finset.mem_filter.mp hm).2), hm⟩

/-- Exposing an interior third vertex removes the root edge and exposes
both sides of the root triangle. All other edge incidences persist. -/
theorem expose (t : Complex V) {a b v : V}
    (hf : ({a,b,v} : Finset V) ∈ t)
    (hab : (cofaces t {a,b}).card = 1)
    (hav : (cofaces t {a,v}).card = 2)
    (hbv : (cofaces t {b,v}).card = 2) :
    let next := t.erase {a,b,v}
    (cofaces next {a,b}).card = 0 ∧
      (cofaces next {a,v}).card = 1 ∧ (cofaces next {b,v}).card = 1 := by
  dsimp only
  have h₁ := peel_touch t hf (e := {a,b}) (by simp)
  have h₂ := peel_touch t hf (e := {a,v}) (by simp)
  have h₃ := peel_touch t hf (e := {b,v}) (by simp)
  omega

/-- Adding back the exposed root face recovers the labelled complex
literally. This is the injectivity part of the interior-root peeling. -/
theorem peel_injective {x y : Complex V} {f : Finset V} (hx : f ∈ x) (hy : f ∈ y)
    (h : x.erase f = y.erase f) : x = y := by
  calc
    x = insert f (x.erase f) := (Finset.insert_erase hx).symm
    _ = insert f (y.erase f) := congrArg (insert f) h
    _ = y := Finset.insert_erase hy

end DiskCovering.N13.Lower.Combinatorics.Orbit.RootFace
