module

public import DiskCovering.N12.Lower.Classification.OrbitAction

@[expose] public section

/-! The representative is checked as a complete legal disk once.  The
same full site action as `orbitCodes` is checked independently, and the
generic finite-complex transport supplies a legal disk of each original
image code.  This replaces repeated connectivity searches on millions of
group images, without changing orbit codes, stabilizers, disjointness, or
the rooted-count equality. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N12.Lower.Energy.Metric

def orbitLegalCheck (B I : ℕ) (fs : List Face) : Bool :=
  legalCheck B I fs && orbitActionCheck B I

theorem orbitLegalCheck_sound {B I z : ℕ} {fs : List Face}
    (hc : orbitLegalCheck B I fs = true) (hz : z ∈ orbitCodes B I fs) :
    ∃ gs, LegalDisk B I gs ∧ stateCode B I gs = z := by
  have hp := Bool.and_eq_true_iff.mp hc
  exact orbitActionCheck_sound hp.2 (legalCheck_sound hp.1) hz

/-- A table uses its already checked representative gate and one shared
action gate.  Assembly therefore need not evaluate either finite gate
again and never unfolds the complete orbit lists. -/
theorem orbitLegalCheck_all_of_legal {B I : ℕ} {es : List CatalogEntry}
    (hc : es.all (fun e => legalCheck B I e.faces) = true)
    (ha : orbitActionCheck B I = true) :
    es.all (fun e => orbitLegalCheck B I e.faces) = true := by
  apply List.all_eq_true.mpr
  intro e he
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp hc e he,ha⟩

theorem allOrbitCodes_legal {B I : ℕ} {es : List CatalogEntry}
    (hc : es.all (fun e => orbitLegalCheck B I e.faces) = true)
    {z : ℕ} (hz : z ∈ allOrbitCodes B I es) :
    ∃ gs, LegalDisk B I gs ∧ stateCode B I gs = z := by
  obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp hz
  exact orbitLegalCheck_sound ((List.all_eq_true.mp hc) e he) hz

theorem allOrbitCodes_length (B I : ℕ) (es : List CatalogEntry) :
    (allOrbitCodes B I es).length = orbitTotal B I es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simpa only [allOrbitCodes,orbitTotal,List.flatMap_cons,List.length_append,
        List.map_cons,List.sum_cons] using congrArg ((orbitCodes B I e.faces).length + ·) ih

end DiskCovering.N12.Lower.Classification
