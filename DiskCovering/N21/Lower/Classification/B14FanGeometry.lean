module

public import DiskCovering.N21.Lower.Classification.MixedAnnulusActual
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusActual
public import DiskCovering.N21.Lower.Classification.B14OuterResources
meta import DiskCovering.N21.Lower.Classification.B14OuterResources
public import DiskCovering.N21.Lower.Classification.B13FanCaps
meta import DiskCovering.N21.Lower.Classification.B13FanCaps

@[expose] public section

/-!
The actual six-vertex B14 wheel has only one-, two-, and three-step
fans.  A nonordinary cap is an entire two-step fan.  Hence every
three- or four-step fan contains every original unit BBI face; the
four-step case is excluded by its actual five-owner footprint and the
once-counted scalar resource theorem.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles Fin.NatCast
open scoped BigOperators
noncomputable section

namespace FanPath

variable {α β : Type*}

theorem pair_map {xs : List α} {a b : α} (hab : (a,b)∈xs.zip xs.tail)
    (f : α→β) : (f a,f b)∈(xs.map f).zip (xs.map f).tail := by
  induction xs with
  | nil => simp at hab
  | cons x xs ih =>
    cases xs with
    | nil => simp at hab
    | cons y ys =>
      change (a,b)∈(x,y)::((y::ys).zip (y::ys).tail) at hab
      rcases List.mem_cons.mp hab with he | he
      · obtain ⟨ha, hb⟩ := Prod.mk.inj he
        simp only [List.map_cons,List.tail_cons,List.zip_cons_cons,List.mem_cons]
        exact Or.inl (by rw [ha,hb])
      · exact List.mem_cons_of_mem _ (ih he)

/-- Every unit interval between the two ends occurs as a genuine
consecutive pair in a path whose consecutive integer increments are one. -/
theorem unit_pairs (xs : List ℕ) {a n t : ℕ}
    (hfirst : xs.head?=some a) (hlast : xs.getLast?=some n)
    (hstep : ∀ x y,(x,y)∈xs.zip xs.tail→y=x+1)
    (hat : a≤t) (htn : t<n) : (t,t+1)∈xs.zip xs.tail := by
  induction xs generalizing a n t with
  | nil => simp at hfirst
  | cons x xs ih =>
    have hxa : x=a := by simpa using hfirst
    subst x
    cases xs with
    | nil =>
        have han : a=n := by simpa using hlast
        omega
    | cons y ys =>
        have hxy : y=a+1 := hstep a y (by simp)
        by_cases hta : t=a
        · subst t
          simp only [List.tail_cons,List.zip_cons_cons,List.mem_cons]
          exact Or.inl (by rw [hxy])
        · have hyt : y≤t := by omega
          have hh := ih (show (y::ys).head?=some y by simp) hlast
            (fun u v huv=>hstep u v (List.mem_cons_of_mem _ huv)) hyt htn
          exact List.mem_cons_of_mem _ hh

/-- A two-point physical fan fixes the full original integer step from
its first and last offsets. -/
theorem two_offsets_of_length {xs : List ℕ} {s a b : ℕ}
    (hlength : xs.length=2) (hfirst : xs.head?=some 0)
    (hlast : xs.getLast?=some s) (hab : (a,b)∈xs.zip xs.tail) : a=0 ∧ b=s := by
  cases xs with
  | nil => simp at hlength
  | cons u xs =>
    cases xs with
    | nil => simp at hlength
    | cons v xs =>
      have hnil : xs=[] := by
        have hh : xs.length=0 := by simpa using hlength
        simpa using hh
      subst xs
      have hu : u=0 := by simpa using hfirst
      have hv : v=s := by simpa using hlast
      have hp : a=u ∧ b=v := by simpa using hab
      exact ⟨hp.1.trans hu,hp.2.trans hv⟩

end FanPath

namespace StrictVoronoiCover

variable {R : ℝ} {D : StrictVoronoiCover R}

namespace AnnulusRoot

variable {v : Fin D.m} {r : Bool} {a b : Fin D.B} (F : D.AnnulusRoot v r a b)

theorem step_bounds : 1≤F.step ∧ F.step≤3 := by
  unfold step
  split_ifs <;> exact DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step_bounds _

end AnnulusRoot

namespace ActualAngularCycle

variable (C : D.ActualAngularCycle)

/-- A root's complete original cap is either an ordinary edge or a
three-owner cap whose two original endpoints are both support owners.
The actual four-owner triangulation is excluded in every role. -/
theorem b14_root_cap_support (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6)
    {a b : Fin D.B} (E : D.RootCap a b) (f : D.Face)
    (ha : D.boundary.owner a∈f.val) (hb : D.boundary.owner b∈f.val) :
    E.step≤2 ∧ (2≤E.step→a∈C.supportOwners ∧ b∈C.supportOwners) := by
  have hshort : (D.outerBlock a b).card≤8 := by
    rw [E.block_card (Or.inr hB)]
    have hs := E.step_bounds
    omega
  have harc := (D.short_outer_block_bound hR f ha hb hshort).1
  cases E with
  | edge he =>
      refine ⟨by norm_num [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step],?_⟩
      intro h
      norm_num [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step] at h
  | triangle q hq he =>
      let cap : C.ThreeOwnerCap := {
        first:=a,face:=q,
        face_eq:=by simpa [capSite,capIndex] using hq,
        arc_bound:=by simpa [he,capIndex] using harc }
      have hs := C.b14_three_cap_endpoints_supported hR hB hk cap
      refine ⟨by norm_num [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.RootCap.step],fun _=>⟨hs.1,?_⟩⟩
      simpa [cap,he,capIndex] using hs.2
  | quadrilateral q t hdiag he =>
      let cap : C.FourOwnerCap := {
        first:=a,left:=q,right:=t,triangulation:=hdiag,
        arc_bound:=by simpa only [he] using harc }
      exact False.elim (C.b14_four_cap_impossible hR hB hk cap)

namespace MixedAnnulusNormalForm

variable {C} {hR : R≤(upperRadius : ℝ)}
    {hBs : D.B=12 ∨ D.B=13 ∨ D.B=14}
    (N : C.MixedAnnulusNormalForm hR hBs)

theorem physical_offset_pair (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(N.offsets i).zip (N.offsets i).tail) :
    (N.fanOwner i a,N.fanOwner i b)∈C.fanEdges hR hBs i := by
  apply (C.mem_fanEdges hR hBs i _ _).mpr
  rw [N.fan_eq]
  exact DiskCovering.N21.Lower.Classification.FanPath.pair_map hab (N.fanOwner i)

private theorem annulus_root_cap_support (hradius : R ≤ (upperRadius : ℝ))
    (hB : D.B = 14) (hk : C.cycle.length = 6)
    {v : Fin D.m} {reversed : Bool} {a b : Fin D.B}
    (F : D.AnnulusRoot v reversed a b)
    (ha : D.boundary.owner a ∈ F.face.val) (hb : D.boundary.owner b ∈ F.face.val) :
    F.step ≤ 2 ∧ (2 ≤ F.step → a ∈ C.supportOwners ∧ b ∈ C.supportOwners) := by
  cases reversed with
  | false => exact C.b14_root_cap_support hradius hB hk F.cap F.face ha hb
  | true =>
      have h := C.b14_root_cap_support hradius hB hk F.cap F.face hb ha
      exact ⟨h.1, fun hstep => (h.2 hstep).symm⟩

theorem b14_root_support (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(N.offsets i).zip (N.offsets i).tail) :
    (N.root i a b hab).step≤2 ∧
      (2≤(N.root i a b hab).step→
        N.fanOwner i a∈C.supportOwners ∧ N.fanOwner i b∈C.supportOwners) := by
  let F := N.root i a b hab
  have hf := N.actual_root_face i a b hab
  have ha : D.boundary.owner (N.fanOwner i a)∈F.face.val := by rw [hf];simp
  have hb : D.boundary.owner (N.fanOwner i b)∈F.face.val := by rw [hf];simp
  exact annulus_root_cap_support (C := C) hR hB hk F ha hb

/-- If a true cap occurs, both supported endpoints make it the whole
physical fan, and its total original step is exactly two. -/
theorem b14_nonunit_root_step_two (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(N.offsets i).zip (N.offsets i).tail)
    (hs : 2≤(N.root i a b hab).step) : N.step i=2 := by
  have hh := N.b14_root_support hB hk i a b hab
  have hsup := hh.2 hs
  have hK : C.K=C.cycle.length := (C.b14_six_owner_count hR hB hk).trans hk.symm
  have hwhole := C.supported_fan_edge_is_whole hR hBs hK i
    (N.physical_offset_pair i a b hab) hsup.1 hsup.2
  have hlength : (N.offsets i).length=2 := by
    have hl := congrArg List.length hwhole
    rw [N.fan_eq,List.length_map] at hl
    exact hl
  have habs := DiskCovering.N21.Lower.Classification.FanPath.two_offsets_of_length hlength
    (N.offsets_first i) (N.offsets_last i) hab
  have he := N.root_step i a b hab
  omega

/-- Every longer fan consists of original unit edges. -/
theorem b14_long_fan_unit (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (hi : 3≤N.step i) :
    ∀ a b,(a,b)∈(N.offsets i).zip (N.offsets i).tail→b=a+1 := by
  intro a b hab
  have hs := (N.root i a b hab).step_bounds
  have hn : ¬2≤(N.root i a b hab).step := by
    intro h
    have hh := N.b14_nonunit_root_step_two hB hk i a b hab h
    omega
  have hstep := N.root_step i a b hab
  omega

/-- All original unit BBI witnesses required by a three-step residual
fan are genuine faces in this same prepared cover. -/
theorem b14_three_fan_faces (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (hs : N.step i=3) (t : Fin 3) :
    ∃ f : D.Face,f.val={C.cycle.vertex i,
      D.boundary.owner (N.fanOwner i t.val),
      D.boundary.owner (N.fanOwner i (t.val+1))} := by
  have hp := DiskCovering.N21.Lower.Classification.FanPath.unit_pairs (N.offsets i) (N.offsets_first i) (N.offsets_last i)
    (N.b14_long_fan_unit hB hk i (by omega)) (Nat.zero_le t.val) (by omega : t.val<N.step i)
  exact ⟨(N.root i t.val (t.val+1) hp).face,N.actual_root_face i t.val (t.val+1) hp⟩

theorem fanOwner_shift (i : Fin C.cycle.length) (t : ℕ) :
    N.fanOwner i t=(C.support (C.fanPrev i)).owner+
      (if N.reversed then -(t : Fin D.B) else (t : Fin D.B)) := by
  change D.annulusOwner N.frame N.reversed (N.mark (C.fanPrev i)+t)=_
  rw [D.annulusOwner_add]
  change N.guard (C.fanPrev i)+_=_
  rw [←N.support_owner]

theorem b14_four_offsets_mem (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (hs : N.step i=4) (t : Fin 5) :
    t.val∈N.offsets i := by
  by_cases ht : t.val=0
  · rw [ht]
    have hf := N.offsets_first i
    cases he : N.offsets i with
    | nil => simp [he] at hf
    | cons a xs =>
        have ha : a=0 := by simpa [he] using hf
        simp [ha]
  · have hp := DiskCovering.N21.Lower.Classification.FanPath.unit_pairs (N.offsets i) (N.offsets_first i) (N.offsets_last i)
      (N.b14_long_fan_unit hB hk i (by omega)) (Nat.zero_le (t.val-1))
      (by have := t.isLt;omega : t.val-1<N.step i)
    have he : t.val-1+1=t.val := by omega
    rw [he] at hp
    exact (DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.endpoints_mem
      ((DiskCovering.N21.Lower.Classification.AnnulusPathBoundary.mem_edges _ _ _).mpr hp)).2

end MixedAnnulusNormalForm

private def fourOwnerBlockProp (n : ℕ) [NeZero n] : Prop :=
    ∀ (a : Fin n) (r : Bool),
      (if r then DiskCovering.N21.Lower.Classification.OuterCapGeometry.block (a+(if r then -(4 : Fin n) else 4)) a
        else DiskCovering.N21.Lower.Classification.OuterCapGeometry.block a (a+(if r then -(4 : Fin n) else 4)))=
      Finset.univ.image (fun t : Fin 5=>a+
        (if r then -(t.val : Fin n) else (t.val : Fin n)))

private theorem four_owner_block_actual : fourOwnerBlockProp 14 := by
  unfold fourOwnerBlockProp
  native_decide

private theorem four_owner_block_gate {n : ℕ} [NeZero n] (hn : n=14) :
    fourOwnerBlockProp n := by
  subst n
  exact four_owner_block_actual

/-- The actual normal form's four-step fan would have exactly its two
guard supports in the whole five-owner footprint. The literal scalar
gate then rules it out, leaving the three-step upper bound. -/
theorem b14_actual_step_le_three (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) (i : Fin C.cycle.length) :
    (C.actual_mixed_annulus hR (Or.inr (Or.inr hB))).step i≤3 := by
  let hBs : D.B=12 ∨ D.B=13 ∨ D.B=14 := Or.inr (Or.inr hB)
  let N := C.actual_mixed_annulus hR hBs
  let A := C.annulusDirection hR hBs
  have hbound : N.step i≤4 := N.b14_step_le hB i
  change N.step i≤3
  by_contra hn
  have hs : N.step i=4 := by omega
  have hsA : A.step i=4 := hs
  let a := (C.support (C.fanPrev i)).owner
  let b := (C.support i).owner
  let E := A.originalFan i
  have hguard : b=a+(if A.reversed then -(4 : Fin D.B) else 4) := by
    have hh := A.guard_step i
    rw [hsA] at hh
    exact hh
  have himage : E=Finset.univ.image (fun t : Fin 5=>a+
      (if A.reversed then -(t.val : Fin D.B) else (t.val : Fin D.B))) := by
    change D.fanBlock A.reversed a b=_
    rw [hguard]
    exact four_owner_block_gate hB a A.reversed
  have hK : C.K=C.cycle.length := (C.b14_six_owner_count hR hB hk).trans hk.symm
  have hsub : E∩C.supportOwners⊆({a,b} : Finset (Fin D.B)) := by
    intro o ho
    have hm := (Finset.mem_inter.mp ho).1
    rw [himage] at hm
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hm
    have htmem := N.b14_four_offsets_mem hB hk i hs t
    have hpoint : N.fanOwner i t.val=o := by
      rw [N.fanOwner_shift]
      exact ht
    have hreal : o∈(C.actualOuterFan hR hBs i).owners := by
      rw [N.fan_eq]
      exact List.mem_map.mpr ⟨t.val,htmem,hpoint⟩
    rcases C.support_on_fan_endpoint hR hBs hK i hreal
      (Finset.mem_inter.mp ho).2 with he | he
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl he
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr he
  have haE : a∈E := by
    change a∈D.fanBlock A.reversed a b
    cases A.reversed
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.left_mem a b
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem b a
  have hbE : b∈E := by
    change b∈D.fanBlock A.reversed a b
    cases A.reversed
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem a b
    · exact DiskCovering.N21.Lower.Classification.OuterCapGeometry.left_mem b a
  have haS : a∈C.supportOwners := (C.mem_supportOwners a).mpr ⟨C.fanPrev i,rfl⟩
  have hbS : b∈C.supportOwners := (C.mem_supportOwners b).mpr ⟨i,rfl⟩
  have heq : E∩C.supportOwners={a,b} := by
    apply Finset.Subset.antisymm hsub
    intro o ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haE,haS⟩
    · exact Finset.mem_inter.mpr ⟨hbE,hbS⟩
  have hab : a≠b := by
    intro he
    have hd := A.step_eq_cyclic_distance i
    change A.step i=if A.reversed then DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep b a
      else DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep a b at hd
    rw [he,DiskCovering.N21.Lower.Classification.OuterCapGeometry.cyclicStep_zero,ite_self] at hd
    omega
  have hselected : (E∩C.supportOwners).card=2 := by rw [heq];simp [hab]
  have hE : E.card=5 := by
    change (A.originalFan i).card=5
    rw [A.originalFan_card,hsA]
  exact C.b14_four_step_fan_impossible hR hB hk E hE
    (A.original_fan_footprint i).le hselected

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
