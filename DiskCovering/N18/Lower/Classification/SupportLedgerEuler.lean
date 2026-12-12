module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-!
The Euler count from actual F₂ filling and independence.

This is the converse direction of `FiniteCycleFilling.exists_cycle_filling`:
when the real III boundaries already fill every closed II chain, their span
is the whole cycle kernel. Independence therefore identifies the number of
III faces with the dimension E-V+1. No topological Euler characteristic is
introduced as an additional hypothesis.
-/

namespace DiskCovering.N18.Lower.Classification.InnerChainEuler

open scoped BigOperators
open Geometry.FiniteComplex.FiniteCycleFilling

variable {V E F : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E] [Fintype F]

omit [DecidableEq E] in
theorem euler_of_cycle_filling (src dst : E → V)
    (hne : ∀ e, src e≠dst e) (hconn : LabelConnected src dst)
    (faceBoundary : F → E → ZMod 2)
    (hindep : LinearIndependent (ZMod 2) faceBoundary)
    (hclosed : ∀ f, (incidence src dst).mulVecLin (faceBoundary f)=0)
    (hfill : ∀ c : E → ZMod 2, (incidence src dst).mulVecLin c=0 →
      ∃ coeff : F → ZMod 2, (∑ f, coeff f • faceBoundary f)=c) :
    Fintype.card V+Fintype.card F=Fintype.card E+1 := by
  classical
  let S := Submodule.span (ZMod 2) (Set.range faceBoundary)
  have hle : S≤LinearMap.ker (incidence src dst).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact LinearMap.mem_ker.mpr (hclosed f)
  have hge : LinearMap.ker (incidence src dst).mulVecLin≤S := by
    intro c hc
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mpr
      (hfill c (LinearMap.mem_ker.mp hc))
  have heq : S=LinearMap.ker (incidence src dst).mulVecLin := le_antisymm hle hge
  have hdim : Module.finrank (ZMod 2) S=Fintype.card F := finrank_span_eq_card hindep
  have hEuler := incidence_cycle_finrank src dst hne hconn
  rw [← heq,hdim] at hEuler
  omega

omit [DecidableEq E] in
theorem euler_of_unique_cycle_filling (src dst : E → V)
    (hne : ∀ e, src e≠dst e) (hconn : LabelConnected src dst)
    (faceBoundary : F → E → ZMod 2)
    (hindep : LinearIndependent (ZMod 2) faceBoundary)
    (hclosed : ∀ f, (incidence src dst).mulVecLin (faceBoundary f)=0)
    (hfill : ∀ c : E → ZMod 2, (incidence src dst).mulVecLin c=0 →
      ∃! coeff : F → ZMod 2, (∑ f, coeff f • faceBoundary f)=c) :
    Fintype.card V+Fintype.card F=Fintype.card E+1 :=
  euler_of_cycle_filling src dst hne hconn faceBoundary hindep hclosed
    (fun c hc => (hfill c hc).exists)

/-- Pure finite double counting of actual triangle-edge incidences. A
boundary edge contributes once; every other actual inner edge contributes
twice. This is stated without truncated natural subtraction. -/
theorem triangular_incidence_count
    (incident : F → E → Prop) [∀ (f : F) (e : E), Decidable (incident f e)]
    (boundary : Finset E)
    (hface : ∀ f, (Finset.univ.filter (incident f)).card=3)
    (hedge : ∀ e, (Finset.univ.filter (fun f => incident f e)).card=
      if e∈boundary then 1 else 2) :
    3*Fintype.card F+boundary.card=2*Fintype.card E := by
  classical
  have hrow (f : F) : (∑ e : E, if incident f e then (1 : ℕ) else 0)=3 := by
    rw [← Finset.sum_filter]
    simpa using hface f
  have hcol (e : E) : (∑ f : F, if incident f e then (1 : ℕ) else 0)=
      if e∈boundary then 1 else 2 := by
    rw [← Finset.sum_filter]
    simpa using hedge e
  have hinc : (∑ e : E, if e∈boundary then (1 : ℕ) else 2)=3*Fintype.card F := by
    calc
      _ = ∑ e : E, ∑ f : F, if incident f e then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        exact (hcol e).symm
      _ = ∑ f : F, ∑ e : E, if incident f e then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ _f : F, (3 : ℕ) := Finset.sum_congr rfl (fun f _ => hrow f)
      _ = _ := by simp [Nat.mul_comm]
  have hb : (∑ e : E, if e∈boundary then (1 : ℕ) else 0)=boundary.card := by
    rw [← Finset.sum_filter]
    simp
  have htotal : (∑ e : E, if e∈boundary then (1 : ℕ) else 2)+boundary.card=
      2*Fintype.card E := by
    rw [← hb,← Finset.sum_add_distrib]
    calc
      _ = ∑ _e : E, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e∈boundary <;> simp [he]
      _ = _ := by simp [Nat.mul_comm]
  rwa [hinc] at htotal

theorem triangular_disk_equation {vertices edges faces boundary : ℕ}
    (hEuler : vertices+faces=edges+1)
    (hincidence : 3*faces+boundary=2*edges) :
    faces+boundary+2=2*vertices := by omega

theorem triangular_disk_faces {vertices edges faces boundary : ℕ}
    (hEuler : vertices+faces=edges+1)
    (hincidence : 3*faces+boundary=2*edges) :
    faces=2*vertices-boundary-2 := by omega

theorem faces_of_filling_and_incidence (src dst : E → V)
    (hne : ∀ e, src e≠dst e) (hconn : LabelConnected src dst)
    (faceBoundary : F → E → ZMod 2)
    (hindep : LinearIndependent (ZMod 2) faceBoundary)
    (hclosed : ∀ f, (incidence src dst).mulVecLin (faceBoundary f)=0)
    (hfill : ∀ c : E → ZMod 2, (incidence src dst).mulVecLin c=0 →
      ∃ coeff : F → ZMod 2, (∑ f, coeff f • faceBoundary f)=c)
    (incident : F → E → Prop) [∀ (f : F) (e : E), Decidable (incident f e)]
    (boundary : Finset E)
    (hface : ∀ f, (Finset.univ.filter (incident f)).card=3)
    (hedge : ∀ e, (Finset.univ.filter (fun f => incident f e)).card=
      if e∈boundary then 1 else 2) :
    Fintype.card F+boundary.card+2=2*Fintype.card V ∧
      Fintype.card F=2*Fintype.card V-boundary.card-2 := by
  have hEuler := euler_of_cycle_filling src dst hne hconn faceBoundary hindep hclosed hfill
  have hinc := triangular_incidence_count incident boundary hface hedge
  exact ⟨triangular_disk_equation hEuler hinc,triangular_disk_faces hEuler hinc⟩

end DiskCovering.N18.Lower.Classification.InnerChainEuler
