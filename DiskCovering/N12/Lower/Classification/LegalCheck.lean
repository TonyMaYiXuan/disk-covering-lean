module

public import DiskCovering.N12.Lower.Classification.LegalDisk

@[expose] public section

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N12.Lower.Energy.Metric

namespace FiniteConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def flood (a : V) : ℕ → Finset V
  | 0 => {a}
  | n+1 =>
      let reached := flood a n
      reached ∪ Finset.univ.filter (fun v => ∃ u ∈ reached, G.Adj u v)

theorem flood_reachable (a : V) (n : ℕ) {v : V}
    (hv : v ∈ flood G a n) : G.Reachable a v := by
  induction n generalizing v with
  | zero =>
    have hv' : v = a := by simpa [flood] using hv
    subst v
    exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    rw [flood, Finset.mem_union] at hv
    rcases hv with hv | hv
    · exact ih hv
    · obtain ⟨u, hu, huv⟩ := (Finset.mem_filter.mp hv).2
      exact (ih hu).trans huv.reachable

def check : Bool := decide (∃ a : V, flood G a (Fintype.card V) = Finset.univ)

theorem check_sound (hc : check G = true) : G.Connected := by
  obtain ⟨a, ha⟩ := of_decide_eq_true hc
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).2
  exact ⟨a, fun v => flood_reachable G a _ (by rw [ha]; exact Finset.mem_univ v)⟩

end FiniteConnectivity

def legalArithmetic (B I : ℕ) (fs : List Face) : Prop :=
  3 ≤ B ∧
  (∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I) ∧
  fs.Nodup ∧
  (∀ v : Fin (B+I), ∃ k : Fin fs.length, containsVertex fs k v.val) ∧
  (∀ u v : Fin (B+I), u ≠ v →
    pairFaceCount fs u.val v.val =
      if boundaryPair B u.val v.val then 1
      else if siteAdj (B+I) fs u v then 2 else 0) ∧
  fs.length + B + 2 = 2*(B+I)

instance (B I : ℕ) (fs : List Face) : Decidable (legalArithmetic B I fs) := by
  unfold legalArithmetic
  infer_instance

def legalCheck (B I : ℕ) (fs : List Face) : Bool :=
  decide (legalArithmetic B I fs) &&
  FiniteConnectivity.check (faceGraph fs) &&
  decide (∀ v : Fin (B+I), FiniteConnectivity.check (linkGraph (B+I) fs v) = true)

theorem legalCheck_sound {B I : ℕ} {fs : List Face}
    (hc : legalCheck B I fs = true) : LegalDisk B I fs := by
  have h : (legalArithmetic B I fs ∧
      FiniteConnectivity.check (faceGraph fs) = true) ∧
      (∀ v : Fin (B+I), FiniteConnectivity.check (linkGraph (B+I) fs v) = true) := by
    simpa only [legalCheck, Bool.and_eq_true, decide_eq_true_eq] using hc
  obtain ⟨hB, hsorted, hnodup, hvertices, hinc, hEuler⟩ := h.1.1
  exact ⟨hB,hsorted,hnodup,hvertices,hinc,
    FiniteConnectivity.check_sound _ h.1.2,
    fun v => FiniteConnectivity.check_sound _ (h.2 v),hEuler⟩

end DiskCovering.N12.Lower.Classification
