module

public import DiskCovering.N27.Lower.Geometry.Bundle00
meta import DiskCovering.N27.Lower.Geometry.Bundle00
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section


/-! A dihedral cycle map induces a cycle map on every ordered subset.
The only bounded gate checks explicit rotations/reflections of three
labels.  It does not enumerate subsets or physical graphs. -/
namespace DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (cyclic_word_ring_orientation_surjective finRotate_iterate_val)
open Function

def turnPoint {n : ℕ} (reverse : Bool) (base i : Fin n) : Fin n :=
  if reverse then ((finRotate n).symm)^[i.val] base else (finRotate n)^[i.val] base

def BetweenTurn : Prop := ∀ n : Fin 18,3≤n.val →
  ∀ reverse : Bool,∀ base a b c : Fin n.val,
    cyclicBetween a b c ↔
      if reverse then cyclicBetween (turnPoint reverse base b) (turnPoint reverse base a)
        (turnPoint reverse base c)
      else cyclicBetween (turnPoint reverse base a) (turnPoint reverse base b)
        (turnPoint reverse base c)

opaque BetweenTurn.decision : Decidable BetweenTurn := by
  unfold BetweenTurn
  infer_instance

def betweenTurnCheck : Bool := @decide BetweenTurn BetweenTurn.decision

theorem betweenTurnCheck_true : betweenTurnCheck=true := by native_decide

private theorem betweenTurn_decided : BetweenTurn :=
  @of_decide_eq_true BetweenTurn BetweenTurn.decision betweenTurnCheck_true

private theorem semiconj_points {n : ℕ} {A : Type*} (hn : 0<n)
    (f : Fin n → A) (step : A → A)
    (hstep : ∀ i,f (finRotate n i)=step (f i)) (i : Fin n) :
    f i=step^[i.val] (f ⟨0,hn⟩) := by
  have hseq : ∀ q : ℕ,f ((finRotate n)^[q] ⟨0,hn⟩)=step^[q] (f ⟨0,hn⟩) := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [iterate_succ_apply',hstep,iterate_succ_apply',ih]
  have hi : (finRotate n)^[i.val] ⟨0,hn⟩=i := by
    apply Fin.ext
    rw [finRotate_iterate_val,zero_add,Nat.mod_eq_of_lt i.isLt]
  simpa only [hi] using hseq i.val

/-- A circle relabeling is one complete rotation or one complete reflection.
The same direction is used at every label. -/
theorem RingRelabel.turn_points {n : ℕ} (r : RingRelabel n n) (hn : 3≤n) :
    ∃ reverse : Bool,∃ base : Fin n,∀ i,r.vertex i=turnPoint reverse base i := by
  have hsteps (i : Fin n) : r.vertex i=r.vertex (finRotate n i) ∨
      r.vertex (finRotate n i)=finRotate n (r.vertex i) ∨
      r.vertex i=finRotate n (r.vertex (finRotate n i)) := by
    rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inr (Or.inl (by rw [h₀,h₁]))
    · exact Or.inr (Or.inr (by rw [h₀,h₁]))
  have huniq (i j : Fin n) (_hi : r.vertex i≠r.vertex (finRotate n i))
      (_hj : r.vertex j≠r.vertex (finRotate n j))
      (he : s(r.vertex i,r.vertex (finRotate n i))=s(r.vertex j,r.vertex (finRotate n j))) : i=j := by
    apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective hn
    simpa only [Sym2.eq_iff,r.vertex.injective.eq_iff] using he
  have hne (i : Fin n) : r.vertex i≠r.vertex (finRotate n i) :=
    fun h => DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i (r.vertex.injective h).symm
  let zero : Fin n := ⟨0,by omega⟩
  rcases cyclic_word_ring_orientation_surjective hn r.vertex r.vertex.surjective hsteps huniq with hf|hb
  · refine ⟨false,r.vertex zero,?_⟩
    exact semiconj_points (by omega) r.vertex (finRotate n)
      (fun i => (hf i).resolve_left (hne i))
  · refine ⟨true,r.vertex zero,?_⟩
    apply semiconj_points (by omega) r.vertex (finRotate n).symm
    intro i
    have h := (hb i).resolve_left (hne i)
    simpa only [Equiv.symm_apply_apply] using
      (congrArg (finRotate n).symm h).symm

theorem RingRelabel.between_orientation {n m : ℕ} (r : RingRelabel n m)
    (hn : 3≤n) (hbound : n≤17) :
    (∀ a b c,cyclicBetween (r.vertex a) (r.vertex b) (r.vertex c) ↔ cyclicBetween a b c) ∨
    (∀ a b c,cyclicBetween (r.vertex b) (r.vertex a) (r.vertex c) ↔ cyclicBetween a b c) := by
  have hcard : n=m := by simpa only [Fintype.card_fin] using Fintype.card_congr r.vertex
  cases hcard
  have hsteps (i : Fin n) : r.vertex i=r.vertex (finRotate n i) ∨
      r.vertex (finRotate n i)=finRotate n (r.vertex i) ∨
      r.vertex i=finRotate n (r.vertex (finRotate n i)) := by
    rcases Sym2.eq_iff.mp (r.pair i) with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · exact Or.inr (Or.inl (by rw [h₀,h₁]))
    · exact Or.inr (Or.inr (by rw [h₀,h₁]))
  have huniq (i j : Fin n) (_hi : r.vertex i≠r.vertex (finRotate n i))
      (_hj : r.vertex j≠r.vertex (finRotate n j))
      (he : s(r.vertex i,r.vertex (finRotate n i))=s(r.vertex j,r.vertex (finRotate n j))) : i=j := by
    apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective hn
    simpa only [Sym2.eq_iff,r.vertex.injective.eq_iff] using he
  have hne (i : Fin n) : r.vertex i≠r.vertex (finRotate n i) :=
    fun h => DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i (r.vertex.injective h).symm
  let zero : Fin n := ⟨0,by omega⟩
  rcases cyclic_word_ring_orientation_surjective hn r.vertex r.vertex.surjective hsteps huniq with hf|hb
  · have hstep (i : Fin n) : r.vertex (finRotate n i)=finRotate n (r.vertex i) :=
      (hf i).resolve_left (hne i)
    have hpoint (i : Fin n) : r.vertex i=turnPoint false (r.vertex zero) i :=
      semiconj_points (by omega) r.vertex (finRotate n) hstep i
    left
    intro a b c
    rw [hpoint a,hpoint b,hpoint c]
    exact (betweenTurn_decided ⟨n,by omega⟩ hn false (r.vertex zero) a b c).symm
  · have hstep (i : Fin n) : r.vertex (finRotate n i)=(finRotate n).symm (r.vertex i) := by
      have h := (hb i).resolve_left (hne i)
      simpa only [Equiv.symm_apply_apply] using (congrArg (finRotate n).symm h).symm
    have hpoint (i : Fin n) : r.vertex i=turnPoint true (r.vertex zero) i :=
      semiconj_points (by omega) r.vertex (finRotate n).symm hstep i
    right
    intro a b c
    rw [hpoint a,hpoint b,hpoint c]
    exact (betweenTurn_decided ⟨n,by omega⟩ hn true (r.vertex zero) a b c).symm

/-- Exact induced-subset transport.  The supplied equivalence binds
the same subset elements; circular edge preservation is derived here. -/
theorem RingRelabel.subset_exists {b B n m : ℕ} (r : RingRelabel b B)
    (hb : 3≤b) (hbound : b≤17) (hn : 3≤n)
    (v : Fin n ↪o Fin b) (w : Fin m ↪o Fin B)
    (p : Fin n ≃ Fin m) (hbind : ∀ i,w (p i)=r.vertex (v i)) :
    ∃ q : RingRelabel n m,q.vertex=p := by
  have hne (i : Fin n) : p i≠p (finRotate n i) :=
    fun h => DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i (p.injective h).symm
  rcases r.between_orientation hb hbound with hf|hr
  · have hnext (i : Fin n) : finRotate m (p i)=p (finRotate n i) := by
      apply next_of_no_between w _ _ (hne i)
      intro k hk
      obtain ⟨j,rfl⟩ := p.surjective k
      rw [hbind,hbind,hbind] at hk
      exact no_between_next v i j ((hf _ _ _).mp hk)
    exact ⟨RingRelabel.ofEdge hn p p (by
      intro i
      apply Sym2.eq_iff.mpr
      exact Or.inl ⟨rfl,(hnext i).symm⟩),rfl⟩
  · have hnext (i : Fin n) : finRotate m (p (finRotate n i))=p i := by
      apply next_of_no_between w _ _ (hne i).symm
      intro k hk
      obtain ⟨j,rfl⟩ := p.surjective k
      rw [hbind,hbind,hbind] at hk
      exact no_between_next v i j ((hr _ _ _).mp hk)
    exact ⟨RingRelabel.ofEdge hn p (fun i => p (finRotate n i)) (by
      intro i
      apply Sym2.eq_iff.mpr
      exact Or.inr ⟨(hnext i).symm,rfl⟩),rfl⟩

noncomputable def RingRelabel.onSubset {b B n m : ℕ} (r : RingRelabel b B)
    (hb : 3≤b) (hbound : b≤17) (hn : 3≤n)
    (v : Fin n ↪o Fin b) (w : Fin m ↪o Fin B)
    (p : Fin n ≃ Fin m) (hbind : ∀ i,w (p i)=r.vertex (v i)) : RingRelabel n m :=
  Classical.choose (r.subset_exists hb hbound hn v w p hbind)

theorem RingRelabel.onSubset_vertex {b B n m : ℕ} (r : RingRelabel b B)
    (hb : 3≤b) (hbound : b≤17) (hn : 3≤n)
    (v : Fin n ↪o Fin b) (w : Fin m ↪o Fin B)
    (p : Fin n ≃ Fin m) (hbind : ∀ i,w (p i)=r.vertex (v i)) :
    (r.onSubset hb hbound hn v w p hbind).vertex=p :=
  Classical.choose_spec (r.subset_exists hb hbound hn v w p hbind)


end DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
