module

public import DiskCovering.N29.Lower.Residual.Twelve.Trace
public import DiskCovering.N29.Lower.Residual.Bridge.Euler

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot prevOwner)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

private def augmented (T : Frame) : Bridge.Receiver.BridgeLeaf.Trace.Frame := ⟨fun i => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i),T.support,0,2⟩
private def index : Row→Bridge.Receiver.BridgeLeaf.Trace.Row | .inl i => .inl i | .inr j => .inr (.inl j)
private theorem source_row (T : Frame) : Function.Injective (vertices T) := by
  have inject : Function.Injective (Bridge.Receiver.BridgeLeaf.Trace.vertices (augmented T)) := by
    have size : (Finset.univ.image (Bridge.Receiver.BridgeLeaf.Trace.vertices (augmented T))).card=(Finset.univ : Finset Bridge.Receiver.BridgeLeaf.Trace.Row).card := by
      rw [show (Finset.univ : Finset Bridge.Receiver.BridgeLeaf.Trace.Row).card=28 by decide]
      exact (Bridge.Receiver.BridgeLeaf.Trace.shape (augmented T) (show 2 ≤ (2 : Fin 6).val by decide)).1
    exact fun i j h => (Finset.card_image_iff.mp size) (Finset.mem_univ _) (Finset.mem_univ _) h
  have same (i : Row) : Bridge.Receiver.BridgeLeaf.Trace.vertices (augmented T) (index i)=vertices T i := by cases i <;> rfl
  intro i j eq
  have q := inject ((same i).trans (eq.trans (same j).symm))
  cases i <;> cases j <;> simp [index] at q ⊢ <;> exact q

def selected (T : Frame) (k : Slot) := Finset.univ.filter (fun j => T.support j=k)
def sideCount (T : Frame) (j : Fin 9) := (Finset.univ.filter (fun k => T.side k=j)).card

def Local (T : Frame) : Prop := ∀ k x,
    (Bridge.Receiver.BridgeLeaf.Trace.degree (selected T k) false x+Bridge.Receiver.BridgeLeaf.Trace.bits (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner k))) (Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)) x)%2=0

theorem «local» {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {Q : Finset (Fin n)}
    (T : Frame) (Y : Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T)) (dis : Disjoint Q (positiveOwners d))
    (F : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices T a).image Y.l=f) : Local T := by
  intro k x
  have count := Bridge.Receiver.BridgeLeaf.Trace.even_exterior (vertices T) Y (source_row T) dis F x k
  have sum : (Finset.univ.filter (fun a : Row => Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆vertices T a)).card=
      ∑ a : Row,if Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆vertices T a then 1 else (0:ℕ) := by rw [←Finset.sum_filter]; simp
  rw [sum,Fintype.sum_sum_type] at count
  have I (j : Fin 9) : (Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆vertices T (.inr j)) ↔ j∈selected T k ∧
      (x=Bridge.Receiver.BridgeLeaf.Trace.shell j ∨ x=Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)) := by
    simpa only [vertices,selected,Finset.mem_filter,Finset.mem_univ,true_and] using
      Bridge.Receiver.BridgeLeaf.Trace.support_shape x k (T.support j) j
  have O (u : Slot) :
      (if Bridge.Receiver.BridgeLeaf.Trace.spoke x k⊆vertices T (.inl u) then 1 else (0:ℕ))=
      (if u=prevOwner k then (if Bridge.Receiver.BridgeLeaf.Trace.shell (T.side (prevOwner k))=x then 1 else 0) else 0)+
      (if u=k then (if Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k)=x then 1 else 0) else 0) :=
    Bridge.Receiver.BridgeLeaf.Trace.sideTerm (fun i => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side i)) x k u
  simp_rw [I,O] at count
  simpa [Bridge.Receiver.BridgeLeaf.Trace.degree,Bridge.Receiver.BridgeLeaf.Trace.bits,Finset.sum_add_distrib,add_assoc,add_left_comm,add_comm] using count

theorem zero_equal (T : Frame) (bal : Local T) (j : Fin 9) (none : sideCount T j=0) :
    T.support (j-1)=T.support j := by
  have miss (k : Slot) : T.side k≠j := by
    intro h
    have non : 0<sideCount T j := Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    omega
  have sj (a b : Fin 9) : Bridge.Receiver.BridgeLeaf.Trace.shell a=Bridge.Receiver.BridgeLeaf.Trace.shell b ↔ a=b :=
    ⟨fun e => Fin.ext (congrArg (fun x : Bridge.Receiver.BridgeLeaf.Trace.Small => x.val) e),congrArg Bridge.Receiver.BridgeLeaf.Trace.shell⟩
  let k := T.support j
  have even := bal k (Bridge.Receiver.BridgeLeaf.Trace.shell j)
  by_contra neq
  have count (a : Fin 9) : (if a∈selected T k ∧
      (Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell a ∨ Bridge.Receiver.BridgeLeaf.Trace.shell j=Bridge.Receiver.BridgeLeaf.Trace.shell (a+1)) then 1 else (0:ℕ))=
      if a=j then 1 else 0 := by
    have adj : (j=a+1) ↔ a=j-1 := by constructor <;> intro e <;> rw [e] <;> abel
    by_cases h : a=j
    · subst a; simp [selected,k]
    · have fail : ¬(a∈selected T k ∧ (j=a ∨ j=a+1)) := by
        rintro ⟨picked,eq|eq⟩
        · exact h eq.symm
        · have p := (Finset.mem_filter.mp picked).2
          exact neq ((adj.mp eq) ▸ p)
      simp only [sj,fail,h,ite_false]
  simp only [Bridge.Receiver.BridgeLeaf.Trace.degree] at even
  simp_rw [count] at even
  simp [Bridge.Receiver.BridgeLeaf.Trace.bits,sj,miss] at even

/-- Two distinct missing shell runs would remove at least two original
supporters from a nine-edge cycle. -/
theorem at_most_one_zero (T : Frame) (bal : Local T) (many : 8≤(Finset.univ.image T.support).card) :
    (Finset.univ.filter (fun j => sideCount T j=0)).card≤1 := by
  by_contra bad
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (by omega : 1<(Finset.univ.filter (fun j => sideCount T j=0)).card)
  let S : Finset (Fin 9) := {i,j}
  have back (k : Fin 9) (m : k∈S) : T.support (k-1)=T.support k := by
    rcases (show k=i ∨ k=j by simpa [S] using m) with rfl|rfl
    · exact zero_equal T bal _ (Finset.mem_filter.mp hi).2
    · exact zero_equal T bal _ (Finset.mem_filter.mp hj).2
  have skip : ∀ k∈S,k-1∉S ∨ (k-1)-1∉S :=
    (by decide : ∀ i j : Fin 9,i≠j → ∀ k∈({i,j}:Finset (Fin 9)),
      k-1∉({i,j}:Finset (Fin 9)) ∨ (k-1)-1∉({i,j}:Finset (Fin 9))) i j ij
  have sub : Finset.univ.image T.support⊆(Finset.univ \ S).image T.support := by
    intro v vv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp vv
    by_cases m : k∈S
    · by_cases p : k-1∈S
      · exact Finset.mem_image.mpr ⟨(k-1)-1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(skip k m).resolve_left (not_not.mpr p)⟩,
          (back _ p).trans (back _ m)⟩
      · exact Finset.mem_image.mpr ⟨k-1,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,p⟩,back _ m⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,m⟩)
  have upper := (Finset.card_le_card sub).trans Finset.card_image_le
  have diff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have pair : S.card=2 := Finset.card_pair ij
  simp only [Finset.card_univ,Fintype.card_fin,pair] at diff
  omega

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
