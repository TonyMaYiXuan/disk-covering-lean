module

public import DiskCovering.N22.Lower.Classification.D3Annulus
public import DiskCovering.N22.Lower.Residual.ActualBoundaryEar
meta import DiskCovering.N22.Lower.Classification.D3Annulus
meta import DiskCovering.N22.Lower.Residual.ActualBoundaryEar

@[expose] public section

/-!
The actual D3 core owner circle.  With no ear it is the original fourteen
owners.  With the unique actual ear, it is the thirteen original owners
listed from just after that ear, skipping its unused middle owner once.
The finite rotation checks only verify this explicit cyclic relabeling.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

structure OwnerCoreCycle (D : StrictVoronoiCover) where
  count : ℕ
  count_cases : count=13 ∨ count=14
  owner : Fin count → Fin D.B
  owner_injective : Function.Injective owner
  ear : Option (Fin D.B)
  count_ear : count+(if ear.isSome then 1 else 0)=D.B
  ear_iff : ∀ o,ear=some o ↔ D.OuterEar o
  owner_range : ∀ o,(∃ u,owner u=o) ↔ ear≠some o
  owner_successor : ∀ u,owner (finRotate count u)=
    if ear=some (D.boundary.next (owner u))
    then D.boundary.next (D.boundary.next (owner u))
    else D.boundary.next (owner u)

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

theorem fourteen_owner_core_exists (hB : D.B=14) (hk : C.cycle.length=7) :
    Nonempty (OwnerCoreCycle D) := by
  rcases C.fourteen_outerEar_alternative hB hk with hnone | ⟨e,he,hunique⟩
  · exact ⟨{
      count := D.B
      count_cases := Or.inr hB
      owner := id
      owner_injective := Function.injective_id
      ear := none
      count_ear := by simp
      ear_iff := by intro o; simp [hnone o]
      owner_range := by intro o; simp
      owner_successor := by intro u; simpa using (D.boundary_next_eq_rotate u).symm }⟩
  · let owner : Fin 13 → Fin D.B := fun u => D.ownerAdvance (D.boundary.next e) u.val
    have hrange (o : Fin D.B) : (∃ u:Fin 13,owner u=o) ↔ e≠o := by
      have h : ∀ n:ℕ,n=14 → ∀ e o:Fin n,
          (∃ u:Fin 13,(finRotate n)^[u.val] (finRotate n e)=o) ↔ e≠o := by
        intro n hn
        subst n
        native_decide
      simpa only [owner,DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ownerAdvance,D.boundary_next_eq_rotate]
        using h D.B hB e o
    have hnext (u:Fin 13) : owner (finRotate 13 u)=
        if e=D.boundary.next (owner u)
        then D.boundary.next (D.boundary.next (owner u))
        else D.boundary.next (owner u) := by
      have h : ∀ n:ℕ,n=14 → ∀ e:Fin n,∀ u:Fin 13,
          (finRotate n)^[(finRotate 13 u).val] (finRotate n e)=
            if e=finRotate n ((finRotate n)^[u.val] (finRotate n e))
            then finRotate n (finRotate n ((finRotate n)^[u.val] (finRotate n e)))
            else finRotate n ((finRotate n)^[u.val] (finRotate n e)) := by
        intro n hn
        subst n
        native_decide
      simpa only [owner,DiskCovering.N22.Lower.Classification.StrictVoronoiCover.ownerAdvance,D.boundary_next_eq_rotate]
        using h D.B hB e u
    exact ⟨{
      count := 13
      count_cases := Or.inl rfl
      owner := owner
      owner_injective := D.ownerAdvance_injective_before (Or.inr hB)
        (D.boundary.next e) (by omega)
      ear := some e
      count_ear := by simp; omega
      ear_iff := by
        intro o
        constructor
        · intro h
          have h' : e=o := Option.some.inj h
          simpa only [← h'] using he
        · intro ho
          exact congrArg some (hunique o ho).symm
      owner_range := by
        intro o
        simp only [ne_eq,Option.some.injEq]
        exact hrange o
      owner_successor := by intro u; simpa only [Option.some.injEq] using hnext u }⟩

end StrictVoronoiCover.ActualAngularCycle

namespace OwnerCoreCycle

variable {D : StrictVoronoiCover} (O : OwnerCoreCycle D)

theorem count_pos : 0<O.count := by rcases O.count_cases with h | h <;> omega

def advance (a : Fin O.count) (n : ℕ) : Fin O.count := (finRotate O.count)^[n] a

def steps (a b : Fin O.count) : Fin O.count :=
  ⟨(b.val+O.count-a.val)%O.count,Nat.mod_lt _ O.count_pos⟩

@[simp] theorem advance_zero (a : Fin O.count) : O.advance a 0=a := rfl

theorem advance_succ (a : Fin O.count) (n : ℕ) :
    O.advance a (n+1)=finRotate O.count (O.advance a n) :=
  Function.iterate_succ_apply' (finRotate O.count) n a

theorem advance_injective_before (a : Fin O.count) {n : ℕ} (hn : n≤O.count) :
    Function.Injective (fun t:Fin n => O.advance a t.val) := by
  have h : ∀ b:ℕ,b=13 ∨ b=14 → ∀ a:Fin b,
      Function.Injective (fun t:Fin b => (finRotate b)^[t.val] a) := by
    intro b hb
    rcases hb with rfl | rfl <;> native_decide
  intro t u htu
  have he : (⟨t.val,lt_of_lt_of_le t.isLt hn⟩ : Fin O.count)=
      ⟨u.val,lt_of_lt_of_le u.isLt hn⟩ := h O.count O.count_cases a htu
  exact Fin.ext (congrArg (fun k : Fin O.count => k.val) he)

theorem advance_steps (a b : Fin O.count) : O.advance a (O.steps a b).val=b := by
  have h : ∀ n:ℕ,n=13 ∨ n=14 → ∀ a b:Fin n,
      (finRotate n)^[(b.val+n-a.val)%n] a=b := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  exact h O.count O.count_cases a b

theorem steps_zero_iff (a b : Fin O.count) : (O.steps a b).val=0 ↔ a=b := by
  constructor
  · intro h
    have hs := O.advance_steps a b
    rw [h,O.advance_zero] at hs
    exact hs
  · rintro rfl
    have hnum : a.val+O.count-a.val=O.count := by omega
    simp only [steps,hnum,Nat.mod_self]

theorem advance_ne_before_steps (a b : Fin O.count) {t : ℕ}
    (ht : t<(O.steps a b).val) : O.advance a t≠b := by
  intro h
  let u : Fin O.count := ⟨t,lt_trans ht (O.steps a b).isLt⟩
  have he : u=O.steps a b := O.advance_injective_before a (le_refl O.count)
    (h.trans (O.advance_steps a b).symm)
  have hv := congrArg Fin.val he
  change t=(O.steps a b).val at hv
  omega

theorem steps_lift (a b : Fin O.count) :
    (O.steps a b).val+a.val=b.val+O.count*(if b.val<a.val then 1 else 0) := by
  have h : ∀ n:ℕ,n=13 ∨ n=14 → ∀ a b:Fin n,
      (b.val+n-a.val)%n+a.val=b.val+n*(if b.val<a.val then 1 else 0) := by
    intro n hn
    rcases hn with rfl | rfl <;> native_decide
  exact h O.count O.count_cases a b

variable (C : D.ActualAngularCycle)

theorem support_owner_present (i : Fin C.cycle.length) :
    ∃ u:Fin O.count,O.owner u=C.nextOwner i := by
  apply (O.owner_range _).mpr
  intro he
  have hEar := (O.ear_iff _).mp he
  exact C.outerEar_tip_not_support _ hEar ((C.mem_supportOwners _).mpr ⟨i,rfl⟩)

def supportIndex (i : Fin C.cycle.length) : Fin O.count :=
  Classical.choose (O.support_owner_present C i)

theorem support_owner (i : Fin C.cycle.length) : O.owner (O.supportIndex C i)=C.nextOwner i :=
  Classical.choose_spec (O.support_owner_present C i)

theorem supportIndex_injective (hcount : C.cycle.length=C.K) :
    Function.Injective (O.supportIndex C) := by
  intro i j h
  apply C.owners_injective_of_equal_count hcount
  exact (O.support_owner C i).symm.trans
    ((congrArg O.owner h).trans (O.support_owner C j))

theorem positive_cross_face_step (hB : D.B=14) (hk : C.cycle.length=7)
    (i : Fin C.cycle.length) (u : Fin O.count) (hstop : u≠O.supportIndex C i)
    (f : D.Face) (hpos : (C.cycle.vertex i,D.boundary.owner (O.owner u))∈f.positiveEdges) :
    f.val={C.cycle.vertex i,D.boundary.owner (O.owner u),
      D.boundary.owner (O.owner (finRotate O.count u))} := by
  have hstop' : O.owner u≠C.nextOwner i := by
    intro h
    exact hstop (O.owner_injective (h.trans (O.support_owner C i).symm))
  rcases (Residual.Classification.StrictVoronoiCover.ActualAngularCycle.fourteen_positive_cross_face_step C) hB hk
    (C.fourteen_seven_origin_off hB hk) (C.fourteen_seven_complete_count hB hk).2.2
    i (O.owner u) hstop' f hpos with h | ⟨g,h,hg⟩
  · have hnot : O.ear≠some (D.boundary.next (O.owner u)) := by
      intro he
      have hEar := (O.ear_iff _).mp he
      have hadj : VoronoiAdjacent D.center
          (D.boundary.owner (D.boundary.next (O.owner u))) (C.cycle.vertex i) := by
        refine ⟨?_,D.witness f,D.witness_nearest f ?_,D.witness_nearest f ?_⟩
        · intro heq
          exact C.vertex_is_interior i (heq ▸ D.owner_mem_boundaryOwners _)
        · rw [h]; simp
        · rw [h]; simp
      rcases D.outerEar_tip_neighbor _ hEar _ hadj with heq | heq
      · exact C.vertex_is_interior i (heq.symm ▸ D.owner_mem_boundaryOwners _)
      · exact C.vertex_is_interior i (heq.symm ▸ D.owner_mem_boundaryOwners _)
    rw [O.owner_successor,ite_eq_right hnot]
    exact h
  · have hEar : D.OuterEar (D.boundary.next (O.owner u)) := by
      refine ⟨g,?_⟩
      simpa only [D.owner_previous_next] using hg
    have he := (O.ear_iff _).mpr hEar
    rw [O.owner_successor,ite_eq_left he]
    exact h

end OwnerCoreCycle
end
end DiskCovering.N22.Lower.Classification
