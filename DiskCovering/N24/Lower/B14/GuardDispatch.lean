module

public import DiskCovering.N24.Lower.B14.GuardDispatchData
meta import DiskCovering.N24.Lower.B14.GuardDispatchData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardDispatch
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.CanonicalGuard DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.Exact.Root.BoundedCompositions
open scoped BigOperators

def proposed {n : ℕ} (w : Fin n → ℕ) : Option (Fin n × Bool × Fin canonical.size) :=
  let tag := ((if n=8 then cuts8 else cuts9)[entryWord w]?).getD 0
  let a := ((tag-1)%32)/2
  let j := (tag-1)/32
  if h : 0<tag ∧ a<n ∧ j<canonical.size then
    some (⟨a,h.2.1⟩,(tag-1)%2==1,⟨j,h.2.2⟩)
  else none

def checkWord {n : ℕ} (w : Fin n → ℕ) :=
  if legal w then
    match proposed w with
    | none => false
    | some (s,rev,j) => decide (canonical[j].size=n ∧ canonical[j].digits=entryWord (cutDigit w s rev))
  else true

-- Each raw width word reads exactly one common cut.
set_option maxRecDepth 8192 in
theorem check_eight : checkAllWords 3 8 14 checkWord=true := by native_decide
set_option maxRecDepth 8192 in
theorem check_nine : checkAllWords 3 9 14 checkWord=true := by native_decide

inductive Outlet where
  | standard (i : Fin 2795)
  | tightened (i : Fin 43)
  | central (i : Fin 39)

def outlet (r : Necklace) (ear : ℕ) : Option Outlet :=
  let t := (r.outlets[ear]?).getD 0
  if h : 0<t ∧ t≤2795 then some (.standard ⟨t-1,by omega⟩)
  else if h : 2795<t ∧ t≤2838 then some (.tightened ⟨t-2796,by omega⟩)
  else if h : 2838<t ∧ t≤2877 then some (.central ⟨t-2839,by omega⟩)
  else none

def same (r : Necklace) (e : ℕ) (t : Ticket) : Bool :=
  decide (t.size=r.size ∧ t.digits=r.digits ∧ t.ear=e)

def bound (r : Necklace) (e : ℕ) : Bool :=
  if allows r e then
    match outlet r e with
    | some (.standard i) => same r e (DiskCovering.N24.Lower.B14.Annular.ticket i)
    | some (.tightened i) => same r e (DiskCovering.N24.Lower.B14.GuardTickets.ticket i)
    | some (.central i) => decide (e=0 ∧ residual[i.val]?=some (r.size,r.digits))
    | none => false
  else true

theorem bound_rows : canonical.toList.all (fun r => (List.range 15).all (bound r))=true := by native_decide

noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

def raw (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) := DiskCovering.N24.Lower.B14.OwnerFan.span D C

private theorem cut_eq (hb : D.B=14) (c : Cut C) :
    digits hb c=List.ofFn (cutDigit (raw D C) c.1 c.2) := by
  obtain ⟨s,b⟩ := c
  cases b <;> rfl

theorem physical_legal (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (hk : C.rim.size=8 ∨ C.rim.size=9) : legal (raw D C)=true := by
  let : NeZero C.rim.size := ⟨by have := C.rim.size_ge_three; omega⟩
  let c : Cut C := (0,false)
  have origin : (frame hb c).S = Equiv.refl _ := by
    apply Equiv.ext
    intro j
    change cyclic c.1 c.2 j = j
    change (0 : Fin C.rim.size) + j = j
    exact zero_add j
  have w : digits hb c=List.ofFn (raw D C) := by simp [digits,origin,raw]
  let t : Ticket := ⟨C.rim.size,entryWord (raw D C),marker (frame hb c),0⟩
  have ch : Chart t (frame hb c) :=
    chart_at hR hb ha c rfl (by simp [t,address,entryWord,w]) rfl
  obtain ⟨a,b,d,e⟩ := restrictions hR hb ha ch
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · have supp := support_count D hR hb C
    have pos := positive_spans D hR hb C hk
    apply decide_eq_true
    rcases hk with h|h
    · rw [ite_eq_left h]; exact (supp.1 h).trans pos
    · rw [ite_eq_right (by omega)]; exact (supp.2 h).trans pos
  · apply (Finset.checkAll_eq_true _ _).mpr
    intro i _
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (a i),(Finset.checkAll_eq_true _ _).mpr ?_⟩
    intro j _
    exact decide_eq_true ⟨b i j,d i j,e i j⟩

/-- Every physical attachment-free annulus chooses one of the frozen 391 words,
with a rotation/reflection attached to the actual original shell. -/
theorem normalize (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (hk : C.rim.size=8 ∨ C.rim.size=9) :
    ∃ (c : Cut C) (j : Fin canonical.size),
      canonical[j].size=C.rim.size ∧ canonical[j].digits=address hb c := by
  let w := raw D C
  have good := physical_legal hR hb ha hk
  have mem : w∈words 3 C.rim.size 14 := (mem_words ..).mpr
    ⟨span_le D hR hb C ha,span_sum D hR hb C hk ha⟩
  have covers : checkAllWords 3 C.rim.size 14 checkWord=true := by
    rcases hk with x|x <;> rw [x]
    · exact check_eight
    · exact check_nine
  have ok := (checkAllWords_eq _ _ _ _).mp covers w mem
  change legal w=true at good
  simp only [checkWord,good,ite_true] at ok
  cases eq : proposed w with
  | none => simp [eq] at ok
  | some proposal =>
    obtain ⟨s,rev,j⟩ := proposal
    simp only [eq,decide_eq_true_eq] at ok
    exact ⟨(s,rev),j,ok.1,by rw [address,cut_eq]; exact ok.2⟩

/-- The two outer banks and 39 residual names partition every admitted marker
of each canonical word. All checks here select the actual price row. -/
theorem hard_of_allows (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (c : Cut C) (j : Fin canonical.size)
    (hs : canonical[j].size=C.rim.size) (hw : canonical[j].digits=address hb c)
    (allow : allows canonical[j] (marker (frame hb c))=true) :
    ∃ i : Fin 39,marker (frame hb c)=0 ∧ residual[i.val]?=some (C.rim.size,address hb c) := by
  let e := marker (frame hb c)
  have lt : e<15 := by
    by_cases h : ∃ i,Ear D i
    · have hi := ((frame hb c).O.symm (D.boundary.next (Classical.choose h))).isLt
      simp only [e,marker,dite_eq_left h]
      omega
    · simp [e,marker,h]
  have hr := List.all_eq_true.mp bound_rows canonical[j] (Array.getElem_mem_toList (xs:=canonical) j.isLt)
  have q := List.all_eq_true.mp hr e (List.mem_range.mpr lt)
  change allows canonical[j] e=true at allow
  simp only [bound,allow,ite_true] at q
  cases which : outlet canonical[j] e with
  | none => rw [which] at q; contradiction
  | some o =>
    cases o with
    | central i =>
      simp only [which,decide_eq_true_eq] at q
      exact ⟨i,q.1,q.2.trans (congrArg some (Prod.ext hs hw))⟩
    | standard i =>
      simp only [which,same,decide_eq_true_eq] at q
      let P := frame hb c
      let L := labels D C hb hm ha P.O P.S
      exact False.elim (annular_terminal i P
        (chart_at hR hb ha c (q.1.trans hs) (q.2.1.trans hw) q.2.2) L hb hm ha hR)
    | tightened i =>
      simp only [which,same,decide_eq_true_eq] at q
      let P := frame hb c
      have ch := chart_at hR hb ha c (t:=DiskCovering.N24.Lower.B14.GuardTickets.ticket i) (q.1.trans hs) (q.2.1.trans hw) q.2.2
      exact False.elim ((DiskCovering.N24.Lower.B14.GuardTickets.absent hR hb hm ha c.1 c.2 i) ⟨ch.size_eq,ch.width_eq,q.2.2⟩)

end
end DiskCovering.N24.Lower.B14.GuardDispatch
