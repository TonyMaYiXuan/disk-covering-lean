module

public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Rules
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
open DiskCovering.Geometry.Basic (length)

private theorem counted {n : ℕ} (w : Fin n→Mask) (p : Mask→Bool) :
    (List.ofFn w).countP p=(Finset.univ.filter fun i=>p (w i)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.card_filter_univ_succ]
    rw [ih]
    split <;> simp_all

def within (m : Mode) (l : List Mask) : Prop :=
  (∀ u v : Fin 4,dd m u v=true →
    l.countP (fun a=>bit a u && bit a v)+commonDD m u v≤2) ∧
  ∀ d : Fin 4,degree m d+l.countP (fun a=>bit a d)≤m.maximum

instance (m : Mode) (l : List Mask) : Decidable (within m l) := by unfold within;infer_instance

def fitsEnd (m : Mode) (l : List Mask) : Prop :=
  (1<l.length → shared (l.getD (l.length-2) 0) (l.getD (l.length-1) 0)=1) ∧
  (2<l.length → link m (l.getD (l.length-3) 0) (l.getD (l.length-2) 0) (l.getD (l.length-1) 0)) ∧
  within m l

instance (m : Mode) (l : List Mask) : Decidable (fitsEnd m l) := by unfold fitsEnd; infer_instance

private theorem turn (m : Mode) (i j : Fin m.n) (h : i.val+1=j.val) : finRotate m.n i=j := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,h,Nat.mod_eq_of_lt j.isLt]

private theorem kept (m : Mode) {w : Word m} (V : Valid m w) (k : ℕ) (hk : k≤m.n) :
    fitsEnd m ((List.ofFn w).take k) := by
  let l:=(List.ofFn w).take k
  have len : l.length=k:=by simp [l,List.length_take,min_eq_left hk]
  have atSlot (j : ℕ) (hj : j<k) : l.getD j 0=w ⟨j,by omega⟩:=by
    rw [List.getD_eq_getElem l 0 (by omega : j<l.length)]
    simp [l,List.getElem_take,List.getElem_ofFn]
  have lim (p : Mask→Bool) : l.countP p≤(Finset.univ.filter fun i=>p (w i)).card:=by
    rw [←counted]; exact (List.take_prefix k (List.ofFn w)).countP_le
  change fitsEnd m l
  refine ⟨?_,?_,?_,?_⟩
  · rw [len]
    intro two
    rw [atSlot _ (by omega),atSlot _ (by omega)]
    have e:=turn m (⟨k-2,by omega⟩ : Fin m.n) ⟨k-1,by omega⟩ (by change k-2+1=k-1;omega)
    simpa only [e] using V.common ⟨k-2,by omega⟩
  · rw [len]
    intro three
    rw [atSlot _ (by omega),atSlot _ (by omega),atSlot _ (by omega)]
    let a : Fin m.n:=⟨k-3,by omega⟩
    let b : Fin m.n:=⟨k-2,by omega⟩
    let c : Fin m.n:=⟨k-1,by omega⟩
    have e:=turn m a b (by change k-3+1=k-2;omega)
    have f:=turn m b c (by change k-2+1=k-1;omega)
    have p : (finRotate m.n).symm b=a:=(finRotate m.n).symm_apply_eq.mpr e.symm
    simpa only [p,f] using V.star b
  · intro u v h
    exact (Nat.add_le_add_right (lim (fun a=>bit a u && bit a v)) _).trans (V.edge u v h).le
  · intro d
    exact (Nat.add_le_add_left (lim (fun a=>bit a d)) _).trans (V.degrees d).2

/-- Prune only when a completed edge, a completed link, or a physical
degree upper bound has already failed on the partial chain. -/
def candidates (m : Mode) : ℕ→List (List Mask)
  | 0 => [[]]
  | k+1 => (candidates m k).flatMap fun l=>
    ((List.finRange 16).map (fun a=>l++[a])).filter (fun v=>decide (fitsEnd m v))

theorem includes (m : Mode) {w : Word m} (V : Valid m w) :
    List.ofFn w∈candidates m m.n := by
  have live (k : ℕ) (hk : k≤m.n) : (List.ofFn w).take k∈candidates m k:=by
    induction k with
    | zero => simp [candidates]
    | succ k ih =>
      have h : k<(List.ofFn w).length:=by rw [List.length_ofFn];omega
      apply List.mem_flatMap.mpr
      refine ⟨(List.ofFn w).take k,ih (by omega),List.mem_filter.mpr ⟨?_,decide_eq_true (kept m V (k+1) hk)⟩⟩
      exact List.mem_map.mpr ⟨(List.ofFn w)[k],List.mem_finRange _,List.take_append_getElem h⟩
  simpa [List.take_of_length_le (by simp : (List.ofFn w).length≤m.n)] using live m.n (le_refl m.n)

theorem read_original (m : Mode) (w : Word m) : readAt m (List.ofFn w)=w := by
  funext i
  rw [readAt,List.getD_eq_getElem (List.ofFn w) 0 (by simp),List.getElem_ofFn]

def finished (m : Mode) (l : List Mask) : Bool :=
  let w:=readAt m l
  decide ((∀ i,shared (w i) (w (finRotate m.n i))=1) ∧
    (∀ i,link m (w ((finRotate m.n).symm i)) (w i) (w (finRotate m.n i))) ∧
    (∀ u v : Fin 4,dd m u v=true → l.countP (fun a=>bit a u && bit a v)+commonDD m u v=2) ∧
    (∀ d : Fin 4,6≤degree m d+l.countP (fun a=>bit a d)))

theorem complete (m : Mode) {w : Word m} (V : Valid m w) :
    List.ofFn w∈(candidates m m.n).filter (finished m) := by
  refine List.mem_filter.mpr ⟨includes m V,?_⟩
  unfold finished
  rw [read_original]
  apply decide_eq_true
  exact ⟨V.common,V.star,fun u v h=>by rw [counted];exact V.edge u v h,
    fun d=>by rw [counted];exact (V.degrees d).1⟩

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
