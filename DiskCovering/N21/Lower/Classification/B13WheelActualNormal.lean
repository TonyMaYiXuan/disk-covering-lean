module

public import DiskCovering.N21.Lower.Classification.B13FanCaps
meta import DiskCovering.N21.Lower.Classification.B13FanCaps
public import DiskCovering.N21.Lower.Classification.AnnulusSupportedLabels
meta import DiskCovering.N21.Lower.Classification.AnnulusSupportedLabels
public import DiskCovering.N21.Lower.Classification.B13WheelDispatch
meta import DiskCovering.N21.Lower.Classification.B13WheelDispatch
public import DiskCovering.N21.Lower.Classification.MixedAnnulusActual
meta import DiskCovering.N21.Lower.Classification.MixedAnnulusActual

@[expose] public section

/-!
Actual complete-wheel normal forms, including every physical fan.

The actual annulus supplies increasing original-owner offsets with total
13 and individual bound 3.  This file eliminates every skipped-offset
pattern except the one true two-step ear.  The remaining literal lists
then produce the exact ordinary or ear face triples consumed by the
396/3/sharp dispatch.  No local fan alternative is a caller premise.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace B13OffsetLists

theorem member_le_last (xs : List ℕ) (hinc : xs.Pairwise (· < ·))
    {s : ℕ} (hlast : xs.getLast?=some s) {a : ℕ} (ha : a∈xs) : a≤s := by
  induction xs generalizing a s with
  | nil => simp at ha
  | cons x ys ih =>
    cases ys with
    | nil =>
      have hxa : a=x := by simpa using ha
      have hxs : x=s := by simpa using hlast
      omega
    | cons y ys =>
      have hp := List.pairwise_cons.mp hinc
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        have hxy : x<y := hp.1 y (by simp)
        have hys : y≤s := ih hp.2 hlast (by simp)
        omega
      · exact ih hp.2 hlast ha

/-- All increasing offset lists in the actual three-step domain.  The
initial zero and final step belong to the same literal list. -/
theorem eight_shapes (xs : List ℕ) (hinc : xs.Pairwise (· < ·))
    (hfirst : xs.head?=some 0) {s : ℕ} (hlast : xs.getLast?=some s) (hs : s≤3) :
    xs=[0] ∨ xs=[0,1] ∨ xs=[0,2] ∨ xs=[0,3] ∨
      xs=[0,1,2] ∨ xs=[0,1,3] ∨ xs=[0,2,3] ∨ xs=[0,1,2,3] := by
  have hbound : ∀ a∈xs,a≤3 := fun a ha=>(member_le_last xs hinc hlast ha).trans hs
  cases xs with
  | nil => simp at hfirst
  | cons z zs =>
    have hz : z=0 := by simpa using hfirst
    subst z
    cases zs with
    | nil => exact Or.inl rfl
    | cons a as =>
      have h0a : 0<a := (List.pairwise_cons.mp hinc).1 a (by simp)
      have ha3 : a≤3 := hbound a (by simp)
      have haInc := (List.pairwise_cons.mp hinc).2
      cases as with
      | nil => interval_cases a <;> simp_all
      | cons b bs =>
        have hab : a<b := (List.pairwise_cons.mp haInc).1 b (by simp)
        have hb3 : b≤3 := hbound b (by simp)
        have hbInc := (List.pairwise_cons.mp haInc).2
        cases bs with
        | nil => interval_cases a <;> interval_cases b <;> simp_all
        | cons c cs =>
          have hbc : b<c := (List.pairwise_cons.mp hbInc).1 c (by simp)
          have hc3 : c≤3 := hbound c (by simp)
          have ha : a=1 := by omega
          have hb : b=2 := by omega
          have hc : c=3 := by omega
          cases cs with
          | nil => simp [ha,hb,hc]
          | cons d ds =>
            have hcd : c<d := (List.pairwise_cons.mp (List.pairwise_cons.mp hbInc).2).1 d (by simp)
            have hd3 : d≤3 := hbound d (by simp)
            omega

def ownerAtOffset (frame base : Fin 13) (rev : Bool) (a : ℕ) : Fin 13 :=
  DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex frame rev (base+Fin.ofNat 13 a)

def check : Bool := decide (∀ (frame base : Fin 13) (rev : Bool),
  (∀ (a b : Fin 4),a.val+2≤b.val→
    finRotate 13 (ownerAtOffset frame base rev a.val)≠ownerAtOffset frame base rev b.val ∧
    finRotate 13 (ownerAtOffset frame base rev b.val)≠ownerAtOffset frame base rev a.val) ∧
  (finRotate 13 (finRotate 13 (ownerAtOffset frame base rev 0))≠ownerAtOffset frame base rev 3 ∧
    finRotate 13 (finRotate 13 (ownerAtOffset frame base rev 3))≠ownerAtOffset frame base rev 0) ∧
  (∀ first : Fin 13,
    ((first=ownerAtOffset frame base rev 0 ∧
        finRotate 13 (finRotate 13 first)=ownerAtOffset frame base rev 2) ∨
      (first=ownerAtOffset frame base rev 2 ∧
        finRotate 13 (finRotate 13 first)=ownerAtOffset frame base rev 0))→
    ({first,finRotate 13 first,finRotate 13 (finRotate 13 first)} : Finset (Fin 13))=
      {ownerAtOffset frame base rev 0,ownerAtOffset frame base rev 1,ownerAtOffset frame base rev 2}))

theorem actual_check : check=true := by native_decide

end B13OffsetLists

namespace StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm

variable {R : ℝ} {D : StrictVoronoiCover R} {C : D.ActualAngularCycle}
    {hR : R≤(upperRadius : ℝ)} {hBs : D.B=12 ∨ D.B=13 ∨ D.B=14}
    (N : C.MixedAnnulusNormalForm hR hBs) (hB : D.B=13)

def b13Base (i : Fin C.cycle.length) : Fin 13 :=
  ⟨N.mark (C.fanPrev i)%13,Nat.mod_lt _ (by decide)⟩

theorem b13_fanOwner_cast (i : Fin C.cycle.length) (a : ℕ) :
    Fin.cast hB (N.fanOwner i a)=
      DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset (Fin.cast hB N.frame) (N.b13Base i) N.reversed a := by
  rw [fanOwner,owner,N.cast_annulusOwner hB]
  unfold DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset
  congr 1
  apply Fin.ext
  change (N.mark (C.fanPrev i)+a)%13=
    ((N.mark (C.fanPrev i)%13)+(a%13))%13
  exact Nat.add_mod _ _ _

theorem b13_cast_next (o : Fin D.B) :
    Fin.cast hB (D.boundary.next o)=finRotate 13 (Fin.cast hB o) := by
  apply Fin.ext
  simp only [D.next_eq_rotate,Fin.val_cast,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,hB]

include hB in
theorem b13_skipped_pair_nonlocal (i : Fin C.cycle.length)
    (a b : Fin 4) (hab : a.val+2≤b.val) :
    D.boundary.next (N.fanOwner i a.val)≠N.fanOwner i b.val ∧
      D.boundary.next (N.fanOwner i b.val)≠N.fanOwner i a.val := by
  have hh := ((of_decide_eq_true DiskCovering.N21.Lower.Classification.B13OffsetLists.actual_check)
    (Fin.cast hB N.frame) (N.b13Base i) N.reversed).1 a b hab
  constructor
  · intro he
    apply hh.1
    simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB] using congrArg (Fin.cast hB) he
  · intro he
    apply hh.2
    simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB] using congrArg (Fin.cast hB) he

/-- A consecutive actual offset pair gives its original physical owner
pair in the same complete fan list. -/
theorem offset_pair_mem_fan (i : Fin C.cycle.length) (a b : ℕ)
    (hab : (a,b)∈(N.offsets i).zip (N.offsets i).tail) :
    (N.fanOwner i a,N.fanOwner i b)∈C.fanEdges hR hBs i := by
  apply (C.mem_fanEdges hR hBs i _ _).mpr
  rw [N.fan_eq i]
  change (N.fanOwner i a,N.fanOwner i b)∈
    ((N.offsets i).map (N.fanOwner i)).zip ((N.offsets i).map (N.fanOwner i)).tail
  have hmap : ∀ xs : List ℕ,
      (xs.map (N.fanOwner i)).zip (xs.map (N.fanOwner i)).tail=
        (xs.zip xs.tail).map (fun ab=>(N.fanOwner i ab.1,N.fanOwner i ab.2)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simpa using congrArg (List.cons (N.fanOwner i x,N.fanOwner i y)) ih
  rw [hmap]
  exact List.mem_map.mpr ⟨(a,b),hab,rfl⟩

include hB in
/-- The only actual complete-wheel offset lists are the full consecutive
list or one genuine two-step root.  In particular a cap cannot be hidden
inside a three-step fan, and a three-step root cannot cross a B13 cap. -/
theorem b13_offsets_alternative (W : C.CompleteWheel)
    (hk : C.cycle.length=7) (i : Fin C.cycle.length) :
    N.offsets i=List.range (N.step i+1) ∨ N.offsets i=[0,2] := by
  have hshape := DiskCovering.N21.Lower.Classification.B13OffsetLists.eight_shapes (N.offsets i)
    (N.offsets_increasing i) (N.offsets_first i) (N.offsets_last i) (N.b13_step_le hB i)
  have short (xs : List ℕ) (s : ℕ) (hx : N.offsets i=xs)
      (hl : xs.getLast?=some s) (hr : xs=List.range (s+1)) :
      N.offsets i=List.range (N.step i+1) := by
    have hs : N.step i=s := by
      have hh := N.offsets_last i
      rw [hx,hl] at hh
      exact (Option.some.inj hh).symm
    simpa only [hs] using hx.trans hr
  have no_mixed (a b : Fin 4) (hab : a.val+2≤b.val)
      (hp : (a.val,b.val)∈(N.offsets i).zip (N.offsets i).tail)
      (hlen : (N.offsets i).length=3) : False := by
    have hnonlocal := N.b13_skipped_pair_nonlocal hB i a b hab
    have hwhole := W.b13_nonlocal_fan_is_single_edge hR hB hk i
      (N.offset_pair_mem_fan i a.val b.val hp) hnonlocal.1 hnonlocal.2
    have hh := congrArg List.length hwhole
    rw [N.fan_eq i,List.length_map,hlen] at hh
    norm_num at hh
  rcases hshape with h0 | h01 | h02 | h03 | h012 | h013 | h023 | h0123
  · exact Or.inl (short [0] 0 h0 rfl rfl)
  · exact Or.inl (short [0,1] 1 h01 rfl rfl)
  · exact Or.inr h02
  · have hp : (0,3)∈(N.offsets i).zip (N.offsets i).tail := by rw [h03];simp
    have hn := N.b13_skipped_pair_nonlocal hB i 0 3 (by decide)
    let f := (N.root i 0 3 hp).face
    have hf := N.actual_root_face i 0 3 hp
    have hpair := N.offset_pair_mem_fan i 0 3 hp
    obtain ⟨E,hE⟩ := C.b13_cap_of_pair_with_endpoints hR hB f
      (C.fan_edge_ne hR hBs i hpair) hn.1 hn.2
      (by rw [hf];simp) (by rw [hf];simp)
    have H := ((of_decide_eq_true DiskCovering.N21.Lower.Classification.B13OffsetLists.actual_check)
      (Fin.cast hB N.frame) (N.b13Base i) N.reversed).2.1
    rcases hE with ⟨h0,h3⟩ | ⟨h3,h0⟩
    · have hh : D.boundary.next (D.boundary.next (N.fanOwner i 0))=N.fanOwner i 3 := by
        simpa only [h0] using h3
      exact (H.1 (by simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB]
        using congrArg (Fin.cast hB) hh)).elim
    · have hh : D.boundary.next (D.boundary.next (N.fanOwner i 3))=N.fanOwner i 0 := by
        simpa only [h3] using h0
      exact (H.2 (by simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB]
        using congrArg (Fin.cast hB) hh)).elim
  · exact Or.inl (short [0,1,2] 2 h012 rfl rfl)
  · exact (no_mixed 1 3 (by decide) (by rw [h013];simp)
      (by rw [h013];rfl)).elim
  · exact (no_mixed 0 2 (by decide) (by rw [h023];simp)
      (by rw [h023];rfl)).elim
  · exact Or.inl (short [0,1,2,3] 3 h0123 rfl rfl)

theorem b13_two_step (i : Fin C.cycle.length) (hoff : N.offsets i=[0,2]) :
    N.step i=2 := by
  have hh := N.offsets_last i
  simpa [hoff] using hh.symm

include hB in
/-- The root and its cap use exactly the same three original positions
0,1,2 in the one common physical frame, including the reflected case. -/
theorem b13_two_step_faces (i : Fin C.cycle.length) (hoff : N.offsets i=[0,2]) :
    (∃ f : D.Face,f.val={C.cycle.vertex i,D.boundary.owner (N.fanOwner i 0),
      D.boundary.owner (N.fanOwner i 2)}) ∧
    (∃ f : D.Face,f.val={D.boundary.owner (N.fanOwner i 0),
      D.boundary.owner (N.fanOwner i 1),D.boundary.owner (N.fanOwner i 2)}) := by
  have hp : (0,2)∈(N.offsets i).zip (N.offsets i).tail := by rw [hoff];simp
  let f := (N.root i 0 2 hp).face
  have hf := N.actual_root_face i 0 2 hp
  have hpair := N.offset_pair_mem_fan i 0 2 hp
  have hn := N.b13_skipped_pair_nonlocal hB i 0 2 (by decide)
  obtain ⟨E,hE⟩ := C.b13_cap_of_pair_with_endpoints hR hB f
    (C.fan_edge_ne hR hBs i hpair) hn.1 hn.2
    (by rw [hf];simp) (by rw [hf];simp)
  have hcast :
      ((Fin.cast hB E.first=DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset (Fin.cast hB N.frame) (N.b13Base i) N.reversed 0 ∧
        finRotate 13 (finRotate 13 (Fin.cast hB E.first))=
          DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset (Fin.cast hB N.frame) (N.b13Base i) N.reversed 2) ∨
      (Fin.cast hB E.first=DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset (Fin.cast hB N.frame) (N.b13Base i) N.reversed 2 ∧
        finRotate 13 (finRotate 13 (Fin.cast hB E.first))=
          DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset (Fin.cast hB N.frame) (N.b13Base i) N.reversed 0)) := by
    rcases hE with ⟨h0,h2⟩ | ⟨h2,h0⟩
    · exact Or.inl ⟨by simpa only [h0] using N.b13_fanOwner_cast hB i 0,
        by simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB]
          using congrArg (Fin.cast hB) h2⟩
    · exact Or.inr ⟨by simpa only [h2] using N.b13_fanOwner_cast hB i 2,
        by simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB]
          using congrArg (Fin.cast hB) h0⟩
  have H := ((of_decide_eq_true DiskCovering.N21.Lower.Classification.B13OffsetLists.actual_check)
    (Fin.cast hB N.frame) (N.b13Base i) N.reversed).2.2 (Fin.cast hB E.first) hcast
  have hlabels :
      ({Fin.cast hB E.first,Fin.cast hB (D.boundary.next E.first),
        Fin.cast hB (D.boundary.next (D.boundary.next E.first))} : Finset (Fin 13))=
      {Fin.cast hB (N.fanOwner i 0),Fin.cast hB (N.fanOwner i 1),Fin.cast hB (N.fanOwner i 2)} := by
    simpa only [b13_cast_next hB,N.b13_fanOwner_cast hB] using H
  have hraw : ({E.first,D.boundary.next E.first,
      D.boundary.next (D.boundary.next E.first)} : Finset (Fin D.B))=
      {N.fanOwner i 0,N.fanOwner i 1,N.fanOwner i 2} := by
    have hh := congrArg (Finset.image (Fin.cast hB.symm)) hlabels
    simpa using hh
  have hphysical := congrArg (Finset.image D.boundary.owner) hraw
  refine ⟨⟨f,hf⟩,E.face,?_⟩
  rw [E.face_eq]
  simpa using hphysical

def b13Word (hk : C.cycle.length=7) : DiskCovering.N21.Lower.Classification.B13WheelClassification.Word := fun i=>
  ⟨N.wordAt hk i,by have hh := N.word_bound hk hB i;omega⟩

def b13Ring (_N : C.MixedAnnulusNormalForm hR hBs) (hk : C.cycle.length=7) (i : Fin 7) : Fin D.m :=
  C.cycle.vertex ((finCongr hk).symm i)

theorem b13_admissible (hk : C.cycle.length=7) :
    DiskCovering.N21.Lower.Classification.B13WheelClassification.Admissible (N.b13Word hB hk) := by
  constructor
  · exact N.word_sum hk hB
  · have hc : DiskCovering.N21.Lower.Classification.B13WheelClassification.positiveCount (N.b13Word hB hk)=C.K :=
      N.word_count hk
    rw [hc]
    exact C.six_le_support_count hR hBs

theorem b13_cycle_prev (hk : C.cycle.length=7) (i : Fin 7) :
    C.fanPrev ((finCongr hk).symm i)=(finCongr hk).symm (i-1) := by
  apply (finRotate C.cycle.length).injective
  rw [C.next_fanPrev,←cast_cycle_next hk (i-1)]
  simp

theorem b13_base_is_mark (hk : C.cycle.length=7) (i : Fin 7) :
    N.b13Base ((finCongr hk).symm i)=
      DiskCovering.N21.Lower.Classification.B13WheelFaces.mark (DiskCovering.N21.Lower.Classification.B13WheelRotation.values (N.b13Word hB hk)) (i-1) := by
  apply Fin.ext
  change N.mark (C.fanPrev ((finCongr hk).symm i))%13=_
  rw [b13_cycle_prev hk i,N.prefix_cast hk (i-1)]
  rfl

/-- The physical owner at each ordinary offset is the same original
owner named by the residual's one whole-wheel frame. -/
theorem b13_fan_site (hk : C.cycle.length=7) (i : Fin 7) (a : ℕ) :
    D.boundary.owner (N.fanOwner ((finCongr hk).symm i) a)=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB (Fin.cast hB N.frame) N.reversed
        (DiskCovering.N21.Lower.Classification.B13WheelFaces.mark (DiskCovering.N21.Lower.Classification.B13WheelRotation.values (N.b13Word hB hk)) (i-1)+Fin.ofNat 13 a) := by
  have hh := N.b13_fanOwner_cast hB ((finCongr hk).symm i) a
  rw [N.b13_base_is_mark hB hk i] at hh
  unfold DiskCovering.N21.Lower.Classification.CyclicBoundary.owner
  apply congrArg D.boundary.owner
  apply Fin.ext
  simpa only [Fin.val_cast,DiskCovering.N21.Lower.Classification.B13OffsetLists.ownerAtOffset,DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,
    DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex] using congrArg Fin.val hh

theorem b13_guard_site (hk : C.cycle.length=7) (i : Fin 7) :
    D.boundary.owner (C.support ((finCongr hk).symm i)).owner=
      DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB (Fin.cast hB N.frame) N.reversed
        (DiskCovering.N21.Lower.Classification.B13WheelFaces.mark (DiskCovering.N21.Lower.Classification.B13WheelRotation.values (N.b13Word hB hk)) i) := by
  have hh := N.cast_support_owner hk hB i
  unfold DiskCovering.N21.Lower.Classification.CyclicBoundary.owner
  apply congrArg D.boundary.owner
  apply Fin.ext
  simpa only [Fin.val_cast,DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark,DiskCovering.N21.Lower.Classification.B13WheelFaces.mark,
    Residual.PhysicalGraphs.mark,DiskCovering.N21.Lower.Classification.B13WheelRotation.values,b13Word,
    DiskCovering.N21.Lower.Classification.GuardWordReindex.ownerIndex,DiskCovering.N21.Lower.Classification.CyclicBoundary.ownerIndex] using congrArg Fin.val hh

theorem b13_actual_stars (W : C.CompleteWheel) (hk : C.cycle.length=7) :
    ∀ i : Fin 7,∃ f : D.Face,f.val=
      {W.deep,N.b13Ring hk i,N.b13Ring hk (i+1)} := by
  intro i
  refine ⟨(C.support ((finCongr hk).symm i)).inside,?_⟩
  rw [W.inside_eq,←cast_cycle_next hk i]
  ext v
  simp only [b13Ring,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem b13_actual_supports (hk : C.cycle.length=7) :
    ∀ i : Fin 7,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB (Fin.cast hB N.frame) N.reversed
        (DiskCovering.N21.Lower.Classification.B13WheelFaces.mark (DiskCovering.N21.Lower.Classification.B13WheelRotation.values (N.b13Word hB hk)) i),
        N.b13Ring hk i,N.b13Ring hk (i+1)} := by
  intro i
  refine ⟨(C.support ((finCongr hk).symm i)).outside,?_⟩
  rw [(C.support ((finCongr hk).symm i)).outside_eq,
    N.b13_guard_site hB hk i,←cast_cycle_next hk i]
  ext v
  simp only [b13Ring,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem b13_ordinary_faces (hk : C.cycle.length=7) (i : Fin 7)
    (hoff : N.offsets ((finCongr hk).symm i)=
      List.range (N.step ((finCongr hk).symm i)+1)) :
    DiskCovering.N21.Lower.Classification.B13WheelDispatch.OrdinaryFan D hB (Fin.cast hB N.frame) N.reversed
      (N.b13Word hB hk) (N.b13Ring hk) i := by
  intro t ht
  let j := (finCongr hk).symm i
  have ht' : t.val<N.step j := ht
  have hp : (t.val,t.val+1)∈(N.offsets j).zip (N.offsets j).tail := by
    have hoff' : N.offsets j=List.range (N.step j+1) := hoff
    rw [hoff']
    have hh := Geometry.FiniteComplex.FinitePathInner.consecutive_pair_at_index
      (List.range (N.step j+1)) t.val (by simp;omega)
    simpa using hh
  have hcast : Fin.ofNat 13 t.val=⟨t.val,by omega⟩ := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := t.isLt;omega)
  have hsucc : Fin.ofNat 13 (t.val+1)=Fin.ofNat 13 t.val+1 :=
    (Fin.ofNat_add t.val (1 : Fin 13)).symm
  refine ⟨(N.root j t.val (t.val+1) hp).face,?_⟩
  have hf := N.actual_root_face j t.val (t.val+1) hp
  simpa only [j,b13Ring,N.b13_fan_site hB hk i,
    hsucc,hcast,add_assoc] using hf

theorem b13_ear_faces (hk : C.cycle.length=7) (i : Fin 7)
    (hoff : N.offsets ((finCongr hk).symm i)=[0,2]) :
    ((N.b13Word hB hk) i).val=2 ∧
      DiskCovering.N21.Lower.Classification.B13WheelDispatch.EarFan D hB (Fin.cast hB N.frame) N.reversed
        (N.b13Word hB hk) (N.b13Ring hk) i := by
  have hs := N.b13_two_step ((finCongr hk).symm i) hoff
  have hf := N.b13_two_step_faces hB ((finCongr hk).symm i) hoff
  refine ⟨hs,?_⟩
  simpa only [DiskCovering.N21.Lower.Classification.B13WheelDispatch.EarFan,b13Ring,N.b13_fan_site hB hk i,
    (show Fin.ofNat 13 0=(0 : Fin 13) from rfl),
    (show Fin.ofNat 13 1=(1 : Fin 13) from rfl),
    (show Fin.ofNat 13 2=(2 : Fin 13) from rfl),add_zero] using hf

include N hB in
/-- Every local classification and every original label needed by all
three source branches has now been proved from the actual complete wheel
and the actual normal form.  No fan, cap-role or certificate premise
remains in this lower-bound theorem. -/
theorem b13_wheel_radius_le (W : C.CompleteWheel) (hk : C.cycle.length=7) :
    radius≤D.rho := by
  apply DiskCovering.N21.Lower.Classification.B13WheelDispatch.lower_bound D hB (Fin.cast hB N.frame) N.reversed hR
    (N.b13Word hB hk) (N.b13_admissible hB hk) (N.b13Ring hk) W.deep
    (N.b13_actual_stars W hk) (N.b13_actual_supports hB hk)
  intro i
  rcases N.b13_offsets_alternative hB W hk ((finCongr hk).symm i) with hordinary | hear
  · exact Or.inl (N.b13_ordinary_faces hB hk i hordinary)
  · exact Or.inr (N.b13_ear_faces hB hk i hear)

end StrictVoronoiCover.ActualAngularCycle.MixedAnnulusNormalForm

namespace StrictVoronoiCover.ActualAngularCycle.CompleteWheel

variable {R : ℝ} {D : StrictVoronoiCover R} {C : D.ActualAngularCycle}
    (W : C.CompleteWheel)

include W in
/-- Final actual B13 complete-wheel lower bound.  The mixed annulus,
finite classification, all physical rod transports and all continuous
exclusions are constructed internally from the same strict covering. -/
theorem b13_radius_le (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (hk : C.cycle.length=7) : radius≤D.rho := by
  let N := C.actual_mixed_annulus hR (Or.inr (Or.inl hB))
  exact N.b13_wheel_radius_le hB W hk

end StrictVoronoiCover.ActualAngularCycle.CompleteWheel

end
end DiskCovering.N21.Lower.Classification
