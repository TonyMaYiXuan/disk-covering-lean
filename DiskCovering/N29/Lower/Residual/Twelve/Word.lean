module

public import DiskCovering.N29.Lower.Residual.Twelve.Intervals

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot steps)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def shellIndex (flip : Bool) (j : Fin 9) := if flip then -j else j
def edgeIndex (flip : Bool) (j : Fin 9) := if flip then -j-1 else j
def before (g : Fin 9→ℕ) (m : ℕ) := ∑ i∈Finset.range m,g (i:Fin 9)

private theorem end_of_gap : ∀ a b : Slot,a+(steps a b:Slot)=b := by decide
private theorem interval : ∀ a b k : Slot,k∈ownersBetween a b ↔ ∃ t : Slot,t.val<steps a b ∧ a+t=k := by decide

/-- The source uses outer slot zero at the start of shell zero. A reversed
original shell is reindexed without changing the positive order of the
actual boundary handovers. For each physical shell and edge the incidences
are determined by the partial sums of its actual word. -/
structure Word (T : Frame) where
  flip : Bool
  start : Slot
  g : Fin 9→ℕ
  counts : ∀ j,g j=sideCount T (shellIndex flip j)
  mass : ∑ j,g j=17
  cap : ∀ j,g j≤5
  zeroes : (Finset.univ.filter (fun j => g j=0)).card≤1
  support : ∀ j : Fin 9,T.support (edgeIndex flip j)=start+(before g (j.val+1):Slot)
  sides : ∀ j : Fin 9,∀ k : Slot,T.side k=shellIndex flip j ↔
    ∃ t : Slot,t.val<g j ∧ start+(before g j.val:Slot)+t=k

private theorem perm (f : Bool) : Function.Bijective (shellIndex f) := by
  have inv := (by decide : ∀ (f : Bool) (i : Fin 9),shellIndex f (shellIndex f i)=i) f
  exact ⟨fun i j eq => (inv i).symm.trans ((congrArg (shellIndex f) eq).trans (inv j)),fun i => ⟨_,inv i⟩⟩

theorem word_of_observed (T : Frame) (H : Local T) (hc : ∀ j,sideCount T j≤5)
    (zero : (Finset.univ.filter (fun j => sideCount T j=0)).card≤1) : Nonempty (Word T) := by
  obtain ⟨flip,all⟩ := common_direction T H hc
  let V := shellIndex flip
  let S := fun j => T.support (edgeIndex flip j)
  let g := fun j => sideCount T (V j)
  let start := S 8
  have law (j : Fin 9) :
      Finset.univ.filter (fun k => T.side k=V j)=ownersBetween (S (j-1)) (S j) ∧
      g j=steps (S (j-1)) (S j) := by
    have z := all (V j)
    have t := (by decide : ∀ j : Fin 9,edgeIndex true (j-1)=shellIndex true j ∧
      edgeIndex true j=shellIndex true j-1) j
    cases flip
    · exact z
    · simpa only [S,V,g,t.1,t.2,ite_true] using z
  have jump (j : Fin 9) : S j=S (j-1)+(g j:Slot) := by
    rw [(law j).2,end_of_gap]
  have pre (m : ℕ) (hm : m<9) : S ((m:Fin 9)-1)=start+(before g m:Slot) := by
    induction m with
    | zero =>
      have nz : (0:Fin 9)-1=8 := by decide
      simp [start,before,nz]
    | succ m ih =>
      have cancel : ((m+1:ℕ):Fin 9)-1=(m:Fin 9) := by push_cast; abel
      rw [cancel,jump (m:Fin 9),ih (by omega)]
      simp [before,Finset.sum_range_succ,Nat.cast_add,add_assoc]
  let e := Equiv.ofBijective V (perm flip)
  have card := Equiv.sum_comp e (sideCount T)
  have none : (Finset.univ.filter (fun j => g j=0)).image V=Finset.univ.filter (fun j => sideCount T j=0) := by
    ext j
    constructor
    · intro h; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
    · intro h
      obtain ⟨k,rfl⟩ := (perm flip).surjective j
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)
  rw [←none,Finset.card_image_of_injective _ (perm flip).injective] at zero
  refine ⟨⟨flip,start,g,fun _ => rfl,card.trans (count_sum T),fun j => hc _,zero,?_,?_⟩⟩
  · intro j
    have id : (j.val : Fin 9)=j := Fin.ofNat_val_eq_self j
    change S j=start+(before g (j.val+1):Slot)
    have bound : S (j-1)=start+(before g j.val:Slot) := by simpa only [id] using pre j.val j.isLt
    rw [jump j,bound]
    simp [before,Finset.sum_range_succ,add_assoc,id]
  · intro j k
    have id : (j.val : Fin 9)=j := Fin.ofNat_val_eq_self j
    have bound : S (j-1)=start+(before g j.val:Slot) := by simpa only [id] using pre j.val j.isLt
    have find := Finset.ext_iff.mp (law j).1 k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,interval] at find
    rw [←(law j).2,bound] at find
    exact find

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

structure Worded (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) extends Observed D Q hb P hs where
  word : Word frame

theorem worded (W : Observed D Q hb P hs) (dis : Disjoint Q (positiveOwners d)) :
    Nonempty (Worded D Q hb P hs) := by
  have short (j : Fin 9) : sideCount W.frame j≤5 := by obtain ⟨_,_,h⟩ := W.shortRuns j; exact h
  obtain ⟨g⟩ := word_of_observed W.frame («local» W.frame W.geom dis W.faces) short W.zeroes
  exact ⟨⟨W,g⟩⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
