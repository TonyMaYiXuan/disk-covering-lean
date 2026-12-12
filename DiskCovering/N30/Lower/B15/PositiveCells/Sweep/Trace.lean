module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Transitions

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] (D : Drawing ι)

def Drawing.between (lower upper : ℝ) (a b : ℕ) : Prop :=
  ∃ e : ι,D.lo e=a ∧ D.hi e=b ∧ lower≤D.slope e ∧ D.slope e≤upper

def Drawing.orderedBetween (lower upper : ℝ) (x y : ℕ×ℝ) : Prop :=
  ∃ e : ι,D.lo e=x.1 ∧ D.hi e=y.1 ∧ D.slope e=y.2 ∧
    x.2≤y.2 ∧ lower≤y.2 ∧ y.2≤upper

/-- The entire finite height sweep extracts a walk of actual whole rods.
Repeated selections of one rod in different height slabs contribute only
one edge to the relation. The two slope bounds come from specified incident
rods at the two endpoint vertices. -/
theorem ordered_walk (H : Embedded D) (a N : ℕ) (first last : ι)
    (flo : D.lo first=a) (lhi : D.hi last=a+N+1)
    (present : ∀ k,a≤k → k<a+N+1 → ∃ e,D.spans k e)
    (vertices : ∀ k,a<k → k<a+N+1 → Free D k ∨ Left D k)
    (start_exposed : ∀ e,D.spans a e → D.atHeight e (D.y a)≤D.x a)
    (end_exposed : ∀ e,D.spans (a+N) e → D.atHeight e (D.y (a+N+1))≤D.x (a+N+1)) :
    ∃ b : ℝ,Relation.ReflTransGen (D.orderedBetween (D.slope first) (D.slope last))
      (a,D.slope first) (a+N+1,b) := by
  classical
  have has (k : Fin (N+1)) : ∃ e,Visible D (a+k.val) e :=
    visible_exists D H _ (present _ (by omega) (by omega))
  let E (k : Fin (N+1)):=(has k).choose
  have seen (k : Fin (N+1)) : Visible D (a+k.val) (E k):=(has k).choose_spec
  have left : Visible D a (E 0) := by simpa using seen 0
  have right : Visible D (a+N) (E (Fin.last N)) := by simpa using seen (Fin.last N)
  have la : D.lo (E 0)=a := by
    by_contra h
    have span:=left.active
    have fspan : D.spans a first := ⟨flo.le,by have h':=D.ordered first; omega⟩
    have l:=left.lower first fspan
    rw [←flo,D.at_lo,flo] at l
    exact H.no_vertex (E 0) a (by have := span.1;omega) span.2
      (le_antisymm (start_exposed _ span) l)
  have rb : D.hi (E (Fin.last N))=a+N+1 := by
    by_contra h
    have span:=right.active
    have fspan : D.spans (a+N) last := ⟨by have h':=D.ordered last; omega,by omega⟩
    have l:=right.upper last fspan
    rw [←lhi,D.at_hi,lhi] at l
    exact H.no_vertex _ (a+N+1) (by have := span.1;omega) (by have := span.2;omega)
      (le_antisymm (end_exposed _ span) l)
  have side (k : Fin N) : E k.castSucc=E k.succ ∨ (D.hi (E k.castSucc)=a+k.val+1 ∧
      D.lo (E k.succ)=a+k.val+1 ∧ D.slope (E k.castSucc)≤D.slope (E k.succ)) := by
    apply visible_adjacent D H (a+k.val) (vertices _ (by omega) (by omega)) (seen k.castSucc)
    simpa [Nat.add_assoc] using seen k.succ
  have mon : Monotone (fun k => D.slope (E k)) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro k
    rcases side k with h|h
    · rw [h]
    · exact h.2.2
  have hfirst : D.slope first≤D.slope (E 0) := upper_slope D left la flo
  have hlast : D.slope (E (Fin.last N))≤D.slope last := lower_slope D right rb lhi
  let R:=D.orderedBetween (D.slope first) (D.slope last)
  have walk (k : Fin (N+1)) :
      Relation.ReflTransGen R (a,D.slope first) (D.hi (E k),D.slope (E k)) := by
    induction k using Fin.induction with
    | zero =>
      exact Relation.ReflTransGen.single
        ⟨E 0,la,rfl,rfl,hfirst,hfirst,(mon (Fin.le_last 0)).trans hlast⟩
    | succ k ih =>
      rcases side k with same|⟨hi,lo,inc⟩
      · rwa [←same]
      · exact ih.tail ⟨E k.succ,lo.trans hi.symm,rfl,rfl,inc,
          hfirst.trans (mon (Fin.zero_le _)),(mon (Fin.le_last _)).trans hlast⟩
  exact ⟨_,by simpa only [rb] using walk (Fin.last N)⟩

omit [Fintype ι] in
private theorem drop_order {lower upper : ℝ} {x y : ℕ×ℝ}
    (path : Relation.ReflTransGen (D.orderedBetween lower upper) x y) :
    Relation.ReflTransGen (D.between lower upper) x.1 y.1 := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e,lo,hi,slope,_,left,right⟩:=edge
    exact ih.tail ⟨e,lo,hi,slope.symm ▸ left,slope.symm ▸ right⟩

theorem visible_walk (H : Embedded D) (a N : ℕ) (first last : ι)
    (flo : D.lo first=a) (lhi : D.hi last=a+N+1)
    (present : ∀ k,a≤k → k<a+N+1 → ∃ e,D.spans k e)
    (vertices : ∀ k,a<k → k<a+N+1 → Free D k ∨ Left D k)
    (start_exposed : ∀ e,D.spans a e → D.atHeight e (D.y a)≤D.x a)
    (end_exposed : ∀ e,D.spans (a+N) e → D.atHeight e (D.y (a+N+1))≤D.x (a+N+1)) :
    Relation.ReflTransGen (D.between (D.slope first) (D.slope last)) a (a+N+1) := by
  obtain ⟨_,path⟩:=ordered_walk D H a N first last flo lhi present vertices start_exposed end_exposed
  exact drop_order D path

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
