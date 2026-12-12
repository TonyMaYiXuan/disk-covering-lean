module

public import DiskCovering.N24.Lower.B14.AnnularChart

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachment
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.Footprint DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.N24.Lower.B14.PlacedStress
open scoped Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

/-- The integer marker is zero precisely when there is no original ear.
Its nonzero value records the middle physical owner in the chosen frame. -/
def marker (P : Placement D C) : ℕ :=
  if h : ∃ i,Ear D i then (P.O.symm (D.boundary.next (Classical.choose h))).val+1 else 0

theorem marker_eq (P : Placement D C) (hR : R≤comparisonRadius) (hb : D.B=14) (b : Fin 14) :
    marker P=b.val+1 ↔ ∃ i,Ear D i ∧ D.boundary.next i=P.O b := by
  by_cases h : ∃ i,Ear D i
  · rw [marker,dite_eq_left h]
    constructor
    · intro e
      have eq : P.O.symm (D.boundary.next (Classical.choose h))=b := Fin.ext (by omega)
      exact ⟨_,Classical.choose_spec h,(P.O.apply_symm_apply _).symm.trans (congrArg P.O eq)⟩
    · rintro ⟨i,ear,e⟩
      have same := unique_ear D hR hb (Classical.choose_spec h) ear
      rw [same,e,P.O.symm_apply_apply]
  · rw [marker,dite_eq_right h]
    constructor
    · intro impossible; omega
    · rintro ⟨i,hi,_⟩; exact False.elim (h ⟨i,hi⟩)

def beginning (rev : Bool) (s : Fin C.rim.size) :=
  if rev then guard D C s else guard D C (previous C.rim s)

private theorem begin_eq (rev : Bool) (s : Fin C.rim.size) :
    beginning (D:=D) (C:=C) rev s=vertex D C s (orient rev (span D C s) 0) := by
  cases rev <;> simp [beginning,orient,vertex_span,vertex_zero]

private theorem index_next (t : Ticket) (s h : ℕ) :
    indexAt t s (h+1)=finRotate 14 (indexAt t s h) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (startAt t s+(h+1))%14=((startAt t s+h)%14+1)%14
  rw [Nat.mod_add_mod,Nat.add_assoc]

private theorem owner_linear {t : Ticket} (P : Placement D C) (s : Fin C.rim.size)
    (w : width t s.val=span D C (P.S s))
    (start : P.O (indexAt t s.val 0)=beginning (D:=D) (C:=C) P.rev (P.S s)) :
    ∀ h,h≤width t s.val → P.O (indexAt t s.val h)=vertex D C (P.S s) (orient P.rev (width t s.val) h) := by
  intro h
  induction h with
  | zero => intro _; rw [w]; exact start.trans (begin_eq _ _)
  | succ h ih =>
    intro ht
    have old := ih (by omega)
    have step := P.owner_next (indexAt t s.val h)
    rw [←index_next] at step
    cases hr : P.rev
    · simp only [hr,Bool.false_eq_true,ite_false,orient] at old step ⊢
      rw [←step,old,vertex_next]
    · simp only [hr,ite_true,orient] at old step ⊢
      apply D.boundary.next_injective
      rw [step,old,←vertex_next]
      congr 1
      omega

theorem prefix_cons (xs : List ℕ) (s : ℕ) (h : s<xs.length) :
    (xs.take (s+1)).sum=(xs.take s).sum+xs.getD s 0 := by
  induction xs generalizing s with
  | nil => simp at h
  | cons x xs ih =>
    cases s with
    | zero => simp
    | succ s =>
      have tail := ih s (by simpa using h)
      simpa [List.getD,List.take_succ_cons,List.sum_cons,Nat.add_assoc] using congrArg (x+·) tail

private theorem next_start (P : Placement D C) (s : Fin C.rim.size) :
    vertex D C (P.S s) (orient P.rev (span D C (P.S s)) (span D C (P.S s)))=
      beginning (D:=D) (C:=C) P.rev (P.S (finRotate C.rim.size s)) := by
  have step := P.shell_next s
  cases hr : P.rev
  · simp only [hr,Bool.false_eq_true,ite_false,orient,beginning,vertex_span] at step ⊢
    have e : previous C.rim (P.S (finRotate C.rim.size s))=P.S s :=
      (finRotate C.rim.size).injective ((next_previous _ _).trans step.symm)
    rw [e]
  · simp only [hr,ite_true,orient,beginning,Nat.sub_self,vertex_zero] at step ⊢
    have e : previous C.rim (P.S s)=P.S (finRotate C.rim.size s) :=
      (finRotate C.rim.size).injective ((next_previous _ _).trans step.symm)
    rw [e]

private theorem start_positions {t : Ticket} (P : Placement D C) (hs : t.size=C.rim.size)
    (w : ∀ s : Fin C.rim.size,width t s.val=span D C (P.S s))
    (origin : ∀ s : Fin C.rim.size,s.val=0 → P.O 0=beginning (D:=D) (C:=C) P.rev (P.S s)) :
    ∀ s : Fin C.rim.size,P.O (indexAt t s.val 0)=beginning (D:=D) (C:=C) P.rev (P.S s) := by
  have moves : ∀ j : ℕ,∀ hj : j<C.rim.size,P.O (indexAt t j 0)=
      beginning (D:=D) (C:=C) P.rev (P.S ⟨j,hj⟩) := by
    intro j
    induction j with
    | zero => intro hj; exact origin ⟨0,hj⟩ rfl
    | succ j ih =>
      intro hj
      let s : Fin C.rim.size := ⟨j,by omega⟩
      let q : Fin C.rim.size := ⟨j+1,hj⟩
      have nxt : finRotate C.rim.size s=q := by
        apply Fin.ext; rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        exact Nat.mod_eq_of_lt hj
      have len : j<t.word.length := by
        rw [AnnularPacket.Ticket.word,List.length_ofFn,hs]
        exact s.isLt
      have add := prefix_cons t.word j len
      have i : indexAt t (j+1) 0=indexAt t j (width t j) := by
        apply Fin.ext
        simpa only [indexAt,ownerIndex,startAt,width,Nat.add_zero] using congrArg (·%14) add
      have v := owner_linear P s (w s) (ih s.isLt) (width t j) (le_refl _)
      have n := next_start P s
      rw [nxt] at n
      rw [i,v,show width t j=span D C (P.S s) from w s]
      exact n
  exact fun s=>moves s.val s.isLt

def makePlacement (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (hb : D.B=14)
    (s : Fin C.rim.size) (rev : Bool) : Placement D C :=
  placement D C hb ((beginning (D:=D) (C:=C) rev s).cast hb) s rev

theorem make_origin (hb : D.B=14) (s : Fin C.rim.size) (rev : Bool) :
    ∀ x : Fin C.rim.size,x.val=0 →
      (makePlacement D C hb s rev).O 0=beginning (D:=D) (C:=C) (makePlacement D C hb s rev).rev
        ((makePlacement D C hb s rev).S x) := by
  intro x hx
  let _ := s.neZero
  have e : x=0 := Fin.ext (by simpa using hx)
  subst x
  cases rev <;> simp [makePlacement,placement,DiskCovering.N24.Lower.B14.PlacedStress.cyclic]

/-- The only comparison with a published ticket is now equality of its
two integers (a base-four advance word and a physical ear index) and
the shell size. Cyclic relabelling can start at any original shell. -/
theorem chart_from_numbers {t : Ticket} (hb : D.B=14) (hR : R≤comparisonRadius)
    (s : Fin C.rim.size) (rev : Bool) (hs : t.size=C.rim.size)
    (words : ∀ x : Fin C.rim.size,width t x.val=span D C ((makePlacement D C hb s rev).S x))
    (ear : t.ear=marker (makePlacement D C hb s rev)) : Chart t (makePlacement D C hb s rev) := by
  let P := makePlacement D C hb s rev
  refine ⟨hs,words,?_,?_⟩
  · intro x
    exact owner_linear P x (words x) (start_positions P hs words (make_origin hb s rev) x)
  · intro b; rw [ear]; exact marker_eq P hR hb b

def MatchesNumbers (i : Fin 2795) (hb : D.B=14) (s : Fin C.rim.size) (rev : Bool) : Prop :=
  let t := DiskCovering.N24.Lower.B14.Annular.ticket i
  let P := makePlacement D C hb s rev
  t.size=C.rim.size ∧ (∀ x : Fin C.rim.size,width t x.val=span D C (P.S x)) ∧ t.ear=marker P

theorem absent_from_table (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (s : Fin C.rim.size) (rev : Bool) (i : Fin 2795) :
    ¬MatchesNumbers (C:=C) i hb s rev := by
  rintro ⟨hs,w,e⟩
  let P := makePlacement D C hb s rev
  let L := labels D C hb hm ha P.O P.S
  exact annular_terminal i P (chart_from_numbers hb hR s rev hs w e) L hb hm ha hR

/-- The reduction splits physical 14-owner covers into the distinct
one-attachment case and a no-attachment case whose cyclic guard data
avoid every one of the 2,795 geometrically refuted decorations. -/
theorem remaining_layers (hR : R≤comparisonRadius) (hb : D.B=14) :
    ∃ C : CentralGeometry D,D.m=24 ∧ (
      (C.rim.size=8 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=1 ∧ (outerNonowners C).card=1) ∨
      (((C.rim.size=8 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=2) ∨
        (C.rim.size=9 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center).card=1)) ∧
        (outerNonowners C).card=0 ∧
        ∀ (s : Fin C.rim.size) (rev : Bool) (i : Fin 2795),¬MatchesNumbers (C:=C) i hb s rev)) := by
  obtain ⟨C,hm,leaf|⟨k,d,a⟩|⟨k,d,a⟩⟩ := actual_layers D hR hb
  · exact ⟨C,hm,Or.inl leaf⟩
  · exact ⟨C,hm,Or.inr ⟨Or.inl ⟨k,d⟩,a,absent_from_table hR hb hm a⟩⟩
  · exact ⟨C,hm,Or.inr ⟨Or.inr ⟨k,d⟩,a,absent_from_table hR hb hm a⟩⟩

end
end DiskCovering.N24.Lower.B14.NoAttachment
