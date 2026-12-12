module

public import DiskCovering.N24.Lower.B14.GuardDispatch

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardDispatch
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.OwnerFan DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.CanonicalGuard DiskCovering.N24.Lower.B14.AnnularPacket DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

private theorem locate (w : List ℕ) (x : ℕ) (hx : x<w.sum) :
    ∃ s : ℕ,s<w.length ∧ ∃ h : ℕ,h<w.getD s 0 ∧ (w.take s).sum+h=x := by
  induction w generalizing x with
  | nil => simp at hx
  | cons d w ih =>
    by_cases lt : x<d
    · exact ⟨0,by simp,x,by simpa [List.getD] using lt,by simp⟩
    · have tail : x-d<w.sum := by simp only [List.sum_cons] at hx; omega
      obtain ⟨s,hs,h,hh,at_x⟩ := ih (x-d) tail
      refine ⟨s+1,by simpa using hs,h,by simpa [List.getD] using hh,?_⟩
      simp only [List.take_succ_cons,List.sum_cons]
      omega

/-- The midpoint of an original ear lies strictly inside one fan. If the
physical cut reverses that fan, its first vertex cannot be the ear midpoint. -/
theorem marked_step (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    {P : Placement D C} {t : Ticket} (ch : Chart t P) (s : Fin C.rim.size)
    (h : ℕ) (lt : h<width t s.val) (mid : t.ear=(indexAt t s.val (h+1)).val+1) :
    h+2≤width t s.val := by
  obtain ⟨i,ear,e⟩ := (ch.mark_eq _).mp mid
  rw [ch.vertex_eq s (h+1) (by omega)] at e
  let v := P.S s
  have w := ch.width_eq s
  cases direction : P.rev
  · simp only [direction,DiskCovering.N24.Lower.B14.NoAttachment.orient,Bool.false_eq_true,ite_false] at e
    rw [vertex_next] at e
    have hi := D.boundary.next_injective e
    rw [hi] at ear
    exact ((exact_faces D C hR hb ha v (w ▸ lt)).1 ear).1.trans_eq w.symm
  · by_contra bad
    have endpt : width t s.val-(h+1)=0 := by omega
    simp only [direction,DiskCovering.N24.Lower.B14.NoAttachment.orient,ite_true,endpt] at e
    have pos : 0<DiskCovering.N24.Lower.B14.OwnerFan.span D C v := by change 0<DiskCovering.N24.Lower.B14.OwnerFan.span D C (P.S s); omega
    rcases all_edges D C hR hb ha v pos with single|skip|back
    · obtain ⟨f,F⟩ := single
      apply forbidden D hb (C.rim.vertex v) (vertex_internal C.root C.rim v) i ear f (by rw [F]; simp)
      right
      have ends : D.boundary.next (D.boundary.next i)=vertex D C v (0+1) := by rw [vertex_next,←e]
      rw [F,ends,e]
      simp [v]
    · have same := unique_ear D hR hb ear skip.2.2
      exact (D.boundary.next_ne_self (by change 2≤D.B; omega) i) (e.trans same.symm)
    · omega

theorem actual_allows (hR : R≤comparisonRadius) (hb : D.B=14) (ha : (outerNonowners C).card=0)
    (hk : C.rim.size=8 ∨ C.rim.size=9) (c : Cut C) (r : Necklace)
    (hs : r.size=C.rim.size) (hw : r.digits=address hb c) : allows r (marker (frame hb c))=true := by
  let P := frame hb c
  let e := marker P
  let t : Ticket := ⟨r.size,r.digits,e,0⟩
  have ch : Chart t P := chart_at hR hb ha c hs hw rfl
  by_cases zero : e=0
  · change allows r e=true
    simp [allows,zero]
  have limit : e≤14 := by
    by_cases a : ∃ i,Ear D i
    · have hi := (P.O.symm (D.boundary.next (Classical.choose a))).isLt
      simp only [e,marker,dite_eq_left a]; omega
    · simp [e,marker,a]
  have sum : t.word.sum=14 := by
    rw [word_at hR hb ha c hs hw,digits,List.sum_ofFn]
    exact (P.S.sum_comp (DiskCovering.N24.Lower.B14.OwnerFan.span D C)).trans (span_sum D hR hb C hk ha)
  let x := (e+12)%14
  have xx : x<t.word.sum := by rw [sum]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s,ss,h,h_lt,hit⟩ := locate t.word x xx
  have is_lt : s<r.size := by simpa [AnnularPacket.Ticket.word,t] using ss
  let s' : Fin C.rim.size := ⟨s,hs ▸ is_lt⟩
  have mid : t.ear=(indexAt t s (h+1)).val+1 := by
    change e=((t.word.take s).sum+(h+1))%14+1
    rw [←Nat.add_assoc,hit]
    dsimp [x]
    omega
  have fin := marked_step hR hb ha ch s' h h_lt mid
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.any_eq_true.mpr
  refine ⟨s,List.mem_range.mpr is_lt,List.any_eq_true.mpr ⟨h,List.mem_range.mpr ?_,?_⟩⟩
  · change h<width t s-1
    change h+2≤width t s at fin
    omega
  · apply decide_eq_true
    simpa [t,indexAt,ownerIndex,startAt,Nat.add_assoc] using mid

/-- The 39 remaining physical representatives have no ear. The same actual
shell and owner frame is returned for inserting its central faces. -/
theorem remaining (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (hk : C.rim.size=8 ∨ C.rim.size=9) :
    ∃ (c : Cut C) (i : Fin 39),marker (frame hb c)=0 ∧
      residual[i.val]?=some (C.rim.size,address hb c) := by
  obtain ⟨c,j,hs,hw⟩ := normalize hR hb ha hk
  exact ⟨c,hard_of_allows hR hb hm ha c j hs hw (actual_allows hR hb ha hk c _ hs hw)⟩

end
end DiskCovering.N24.Lower.B14.GuardDispatch
