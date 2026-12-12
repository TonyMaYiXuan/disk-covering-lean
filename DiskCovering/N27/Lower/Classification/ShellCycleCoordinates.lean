module

public import DiskCovering.N27.Lower.Classification.ShellArcData
meta import DiskCovering.N27.Lower.Classification.ShellArcData
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
meta import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.Exact.Certificate.TwoDeepGraph

@[expose] public section


/-! The only coordinate changes of a simple finite ring are one common
rotation or one common reflected rotation.  The proof uses the shared
complete ring-word theorem; the small checks below are just the explicit
cyclic-coordinate identities for at most twelve shell labels. -/
namespace DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
open Function Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N27.Lower.Classification.ShellArcData

def forward {n : ℕ} (start : Fin n) (i : Fin n) : Fin n := point start i.val
def backward {n : ℕ} (start : Fin n) (i : Fin n) : Fin n :=
  ((finRotate n).symm)^[i.val] start

def Across {n : ℕ} (a b c d : Fin n) : Prop :=
  c≠a ∧ c≠b ∧ d≠a ∧ d≠b ∧
    ((between a (position a b) c ∧ ¬between a (position a b) d) ∨
      (between a (position a b) d ∧ ¬between a (position a b) c))

instance {n : ℕ} (a b c d : Fin n) : Decidable (Across a b c d) := by
  unfold Across
  infer_instance

theorem zero_point {n : ℕ} (hn : 0<n) (i : Fin n) : point ⟨0,hn⟩ i.val=i := by
  apply Fin.ext
  rw [point,finRotate_iterate_val]
  simp only [zero_add,Nat.mod_eq_of_lt i.isLt]

theorem coherent {n : ℕ} (hn : 3≤n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate n i))) :
    (∀ i,e (finRotate n i)=finRotate n (e i)) ∨
      (∀ i,e i=finRotate n (e (finRotate n i))) := by
  have hunique : ∀ i j,e i≠e (finRotate n i) → e j≠e (finRotate n j) →
      s(e i,e (finRotate n i))=s(e j,e (finRotate n j)) → i=j := by
    intro i j hi hj he
    rcases Sym2.eq_iff.mp he with he | he
    · exact e.injective he.1
    · have h1 := e.injective he.1
      have h2 := e.injective he.2
      exact False.elim (Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne hn j (by rw [←h1,h2]))
  have hne (i : Fin n) : e i≠e (finRotate n i) :=
    fun h => Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i (e.injective h).symm
  rcases cyclic_word_ring_orientation_surjective hn e e.surjective
    (fun i => Or.inr (hstep i)) hunique with hfor | hback
  · exact Or.inl (fun i => (hfor i).resolve_left (hne i))
  · exact Or.inr (fun i => (hback i).resolve_left (hne i))

theorem forward_formula {n : ℕ} (hn : 0<n) (e : Fin n → Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i)) (i : Fin n) :
    e i=forward (e ⟨0,hn⟩) i := by
  have hseq (j : ℕ) : e (point ⟨0,hn⟩ j)=point (e ⟨0,hn⟩) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [point_succ,hstep,ih,point_succ]
  simpa only [zero_point hn i,forward] using hseq i.val

theorem backward_formula {n : ℕ} (hn : 0<n) (e : Fin n → Fin n)
    (hstep : ∀ i,e i=finRotate n (e (finRotate n i))) (i : Fin n) :
    e i=backward (e ⟨0,hn⟩) i := by
  have hprev (i : Fin n) : e (finRotate n i)=(finRotate n).symm (e i) := by
    apply (finRotate n).injective
    rw [Equiv.apply_symm_apply]
    exact (hstep i).symm
  have hseq (j : ℕ) : e (point ⟨0,hn⟩ j)=((finRotate n).symm)^[j] (e ⟨0,hn⟩) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [point_succ,hprev,ih,Function.iterate_succ_apply']
  simpa only [zero_point hn i,backward] using hseq i.val

theorem dihedral_formula {n : ℕ} (hn : 3≤n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate n i))) :
    (∀ i,e i=forward (e ⟨0,by omega⟩) i) ∨
      (∀ i,e i=backward (e ⟨0,by omega⟩) i) := by
  rcases coherent hn e hstep with hfor | hback
  · exact Or.inl (forward_formula (by omega) e hfor)
  · exact Or.inr (backward_formula (by omega) e hback)

def CrossingsTransport : Prop := ∀ n : Fin 13, 3≤n.val → ∀ start a b c d : Fin n.val,
    Exact.Certificate.TwoDeepGraph.Crossing a b c d →
      Across (forward start a) (forward start b) (forward start c) (forward start d) ∧
      Across (backward start a) (backward start b) (backward start c) (backward start d)

opaque CrossingsTransport.decision : Decidable CrossingsTransport := by
  unfold CrossingsTransport
  infer_instance

def crossingCheck : Bool := @decide CrossingsTransport CrossingsTransport.decision

theorem crossing_check : crossingCheck=true := by native_decide

private theorem crossing_decided : CrossingsTransport :=
  @of_decide_eq_true CrossingsTransport CrossingsTransport.decision crossing_check


theorem across_of_crossing {n : ℕ} (hn : n≤12) (hn3 : 3≤n)
    (e : Fin n ≃ Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate n i)))
    (a b c d : Fin n) (hc : Exact.Certificate.TwoDeepGraph.Crossing a b c d) :
    Across (e a) (e b) (e c) (e d) := by
  have hcheck := crossing_decided ⟨n,by omega⟩ hn3
    (e ⟨0,by omega⟩) a b c d hc
  rcases dihedral_formula hn3 e hstep with hfor | hback
  · rw [hfor a,hfor b,hfor c,hfor d]
    exact hcheck.1
  · rw [hback a,hback b,hback c,hback d]
    exact hcheck.2

theorem across_of_crossing_equiv {k n : ℕ} (hn : n≤12) (hn3 : 3≤n)
    (hkn : k=n) (e : Fin k ≃ Fin n)
    (hstep : ∀ i,e (finRotate k i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate k i)))
    (a b c d : Fin k) (hc : Exact.Certificate.TwoDeepGraph.Crossing a b c d) :
    Across (e a) (e b) (e c) (e d) := by
  subst n
  exact across_of_crossing hn hn3 e hstep a b c d hc

end DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
