module

public import DiskCovering.N27.Lower.Exact.BoundaryDihedral
meta import DiskCovering.N27.Lower.Exact.BoundaryDihedral
public import DiskCovering.Exact.Root.BoundedCompositions
meta import DiskCovering.Exact.Root.BoundedCompositions
public import DiskCovering.N27.Lower.Residual.MixedSupportOrder
meta import DiskCovering.N27.Lower.Residual.MixedSupportOrder

@[expose] public section


/-! Complete bounded words obtained from the actual cyclic support order.
The cut is one dihedral map of the whole shell, and one map of the whole
owner circle.  Forward increments are derived from the shortest-span
bounds and at least six distinct supporters; they are not inferred by
silently identifying shortest span with a directed increment. -/
namespace DiskCovering.N27.Lower.Classification.OrderedSupportWords
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.Exact.Root.BoundedCompositions DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ShortPaths
open Residual.MixedSupportOrder
open scoped BigOperators
set_option maxHeartbeats 0

def normalized {b k : ℕ} (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) (u : Fin k → Fin b) :
    Fin k → Fin b := fun j => ownerInv r (u (edge r j))

theorem normalized_binding {b k : ℕ} (hb : b≤17) (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k)
    (u : Fin k → Fin b) : Relabels r (normalized r u) u := by
  intro j
  exact ((ownerEquiv hb r).apply_symm_apply (u (edge r j))).symm

theorem normalized_used {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) (u : Fin k → Fin b) :
    (used (normalized r u)).card=(used u).card :=
  reindex_used_card u (edgeEquiv hk r) (ownerEquiv hb r).symm

theorem normalized_repeated {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) (u : Fin k → Fin b) :
    (repeated (normalized r u)).card=(repeated u).card :=
  reindex_repeated_card u (edgeEquiv hk r) (ownerEquiv hb r).symm

theorem relabel_normalized {b k : ℕ} (hb : b≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) {source target : Fin k → Fin b}
    (h : Relabels r source target) : normalized r target=source := by
  funext j
  rw [normalized,h]
  exact (ownerEquiv hb r).symm_apply_apply (source j)

theorem relabel_used {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) {source target : Fin k → Fin b}
    (h : Relabels r source target) : (used source).card=(used target).card := by
  rw [←relabel_normalized hb r h,normalized_used hb hk]

theorem relabel_repeated {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) {source target : Fin k → Fin b}
    (h : Relabels r source target) : (repeated source).card=(repeated target).card := by
  rw [←relabel_normalized hb r h,normalized_repeated hb hk]

private theorem inverse_linear_check : ∀ b : Fin 18, ∀ base x : Fin b.val,
    (base≤x → (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse false base x).val=x.val-base.val) ∧
    (x≤base → (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse true base x).val=base.val-x.val) := by
  native_decide

theorem normalized_monotone {b k : ℕ} (hb : b≤17) (hk : k≤17) (hk0 : 0<k)
    (u : Fin k → Fin b) (start : Fin k) (reverse : Bool)
    (hm : Monotone (fun j : Fin k => u
      (if reverse then ((finRotate k).symm)^[j.val] start
       else (finRotate k)^[j.val] start))) :
    Monotone (normalized (cut false (u start) reverse start) u) ∧
      normalized (cut false (u start) reverse start) u ⟨0,hk0⟩=⟨0,positive (u start)⟩ := by
  let a : Fin k → Fin b := fun j => u
    (if reverse then ((finRotate k).symm)^[j.val] start
      else (finRotate k)^[j.val] start)
  have hzero : a ⟨0,hk0⟩=u start := by cases reverse <;> rfl
  have hlow (j : Fin k) : u start≤a j := by
    rw [← hzero]
    exact hm (show (⟨0,hk0⟩ : Fin k)≤j from Nat.zero_le _)
  have hval (j : Fin k) :
      (normalized (cut false (u start) reverse start) u j).val=(a j).val-(u start).val := by
    rw [normalized,cut_edge hk]
    exact (inverse_linear_check ⟨b,by omega⟩ (u start) (a j)).1 (hlow j)
  constructor
  · intro i j hij
    rw [Fin.le_def,hval,hval]
    exact Nat.sub_le_sub_right (hm hij) _
  · apply Fin.ext
    rw [hval,hzero]
    simp

theorem normalized_antitone {b k : ℕ} (hb : b≤17) (hk : k≤17) (hk0 : 0<k)
    (u : Fin k → Fin b) (start : Fin k) (reverse : Bool)
    (hm : Antitone (fun j : Fin k => u
      (if reverse then ((finRotate k).symm)^[j.val] start
       else (finRotate k)^[j.val] start))) :
    Monotone (normalized (cut true (u start) reverse start) u) ∧
      normalized (cut true (u start) reverse start) u ⟨0,hk0⟩=⟨0,positive (u start)⟩ := by
  let a : Fin k → Fin b := fun j => u
    (if reverse then ((finRotate k).symm)^[j.val] start
      else (finRotate k)^[j.val] start)
  have hzero : a ⟨0,hk0⟩=u start := by cases reverse <;> rfl
  have hupp (j : Fin k) : a j≤u start := by
    rw [← hzero]
    exact hm (show (⟨0,hk0⟩ : Fin k)≤j from Nat.zero_le _)
  have hval (j : Fin k) :
      (normalized (cut true (u start) reverse start) u j).val=(u start).val-(a j).val := by
    rw [normalized,cut_edge hk]
    exact (inverse_linear_check ⟨b,by omega⟩ (u start) (a j)).2 (hupp j)
  constructor
  · intro i j hij
    rw [Fin.le_def,hval,hval]
    exact Nat.sub_le_sub_left (hm hij) _
  · apply Fin.ext
    rw [hval,hzero]
    simp

theorem ordered_normalized {b k : ℕ} (hb : b≤17) (hk : k≤17) (hk0 : 0<k)
    (u : Fin k → Fin b) (horder : CyclicOrdered u) :
    ∃ r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k,
      Monotone (normalized r u) ∧
      (normalized r u ⟨0,hk0⟩).val=0 := by
  obtain ⟨start,(hm|ha)|(hm|ha)⟩ := horder
  · obtain ⟨hmono,hzero⟩ := normalized_monotone hb hk hk0 u start false hm
    exact ⟨cut false (u start) false start,hmono,congrArg Fin.val hzero⟩
  · obtain ⟨hmono,hzero⟩ := normalized_antitone hb hk hk0 u start false ha
    exact ⟨cut true (u start) false start,hmono,congrArg Fin.val hzero⟩
  · obtain ⟨hmono,hzero⟩ := normalized_monotone hb hk hk0 u start true hm
    exact ⟨cut false (u start) true start,hmono,congrArg Fin.val hzero⟩
  · obtain ⟨hmono,hzero⟩ := normalized_antitone hb hk hk0 u start true ha
    exact ⟨cut true (u start) true start,hmono,congrArg Fin.val hzero⟩

private theorem inverse_span_check : ∀ b : Fin 18, ∀ reverse : Bool,
    ∀ base a c : Fin b.val,
      cyclicSpan (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse reverse base a)
        (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse reverse base c)=cyclicSpan a c := by native_decide

private theorem span_symm_check : ∀ b : Fin 18, ∀ a c : Fin b.val,
    cyclicSpan a c=cyclicSpan c a := by native_decide

private theorem edge_step_check : ∀ k : Fin 18, ∀ reverse : Bool, ∀ base j : Fin k.val,
    let r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 1 k.val := ⟨false,0,reverse,base⟩
    (edge r (finRotate k.val j)=finRotate k.val (edge r j) ∨
      edge r j=finRotate k.val (edge r (finRotate k.val j))) ∧
    (edge r (finRotate k.val (finRotate k.val j))=
        finRotate k.val (finRotate k.val (edge r j)) ∨
      edge r j=finRotate k.val
        (finRotate k.val (edge r (finRotate k.val (finRotate k.val j))))) := by
  native_decide

theorem normalized_span {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) (u : Fin k → Fin b) (bound : ℕ)
    (hu : ∀ j,cyclicSpan (u j) (u (finRotate k j))≤bound) :
    ∀ j,cyclicSpan (normalized r u j) (normalized r u (finRotate k j))≤bound := by
  intro j
  have hspan (a c : Fin b) := inverse_span_check ⟨b,by omega⟩ r.ownerReverse r.ownerBase a c
  have hsymm (a c : Fin b) := span_symm_check ⟨b,by omega⟩ a c
  simp only [normalized,ownerInv,hspan]
  have hs := (edge_step_check ⟨k,by omega⟩ r.shellReverse r.shellBase j).1
  change edge r (finRotate k j)=finRotate k (edge r j) ∨
    edge r j=finRotate k (edge r (finRotate k j)) at hs
  rcases hs with h|h
  · rw [h];exact hu _
  · rw [hsymm,h];exact hu _

theorem normalized_two_span {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k) (u : Fin k → Fin b) (bound : ℕ)
    (hu : ∀ j,cyclicSpan (u j)
      (u (finRotate k (finRotate k j)))≤bound) :
    ∀ j,cyclicSpan (normalized r u j)
      (normalized r u (finRotate k (finRotate k j)))≤bound := by
  intro j
  have hspan (a c : Fin b) := inverse_span_check ⟨b,by omega⟩ r.ownerReverse r.ownerBase a c
  have hsymm (a c : Fin b) := span_symm_check ⟨b,by omega⟩ a c
  simp only [normalized,ownerInv,hspan]
  have hs := (edge_step_check ⟨k,by omega⟩ r.shellReverse r.shellBase j).2
  change edge r (finRotate k (finRotate k j))=finRotate k (finRotate k (edge r j)) ∨
    edge r j=finRotate k (finRotate k (edge r (finRotate k (finRotate k j)))) at hs
  rcases hs with h|h
  · rw [h];exact hu _
  · rw [hsymm,h];exact hu _

def delta {b k : ℕ} (v : Fin k → Fin b) (j : Fin k) : ℕ :=
  if j.val+1<k then (v (finRotate k j)).val-(v j).val else b-(v j).val

theorem next_of_not_last {k : ℕ} (j : Fin k) (hj : j.val+1<k) :
    (finRotate k j).val=j.val+1 := by
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt hj]

theorem next_of_last {k : ℕ} (j : Fin k) (hj : ¬j.val+1<k) :
    (finRotate k j).val=0 := by
  have he : j.val+1=k := by have := j.isLt;omega
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,he,Nat.mod_self]

theorem delta_prefix {b k : ℕ} (hk0 : 0<k) (v : Fin k → Fin b)
    (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0) (m : ℕ) (hmm : m<k) :
    DiskCovering.Exact.Root.BoundedCompositions.«prefix» (delta v) m=(v ⟨m,hmm⟩).val := by
  induction m with
  | zero => simpa only [DiskCovering.Exact.Root.BoundedCompositions.prefix_zero] using hz.symm
  | succ m ih =>
      have hm' : m<k := by omega
      have hn : finRotate k ⟨m,hm'⟩=⟨m+1,hmm⟩ := by
        apply Fin.ext
        exact next_of_not_last _ hmm
      have hle : (v ⟨m,hm'⟩).val≤(v ⟨m+1,hmm⟩).val := hm (Fin.mk_le_mk.mpr (Nat.le_succ m))
      rw [DiskCovering.Exact.Root.BoundedCompositions.prefix_succ _ m hm',ih hm']
      simp only [delta,ite_eq_left hmm,hn]
      omega

theorem delta_sum {b k : ℕ} (hk0 : 0<k) (v : Fin k → Fin b)
    (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0) : ∑ j,delta v j=b := by
  let j : Fin k := ⟨k-1,by omega⟩
  have hlast : ¬(k-1+1<k) := by omega
  have he : k-1+1=k := by omega
  have hp := DiskCovering.Exact.Root.BoundedCompositions.prefix_succ (delta v) (k-1) j.isLt
  rw [he,DiskCovering.Exact.Root.BoundedCompositions.prefix_length,delta_prefix hk0 v hm hz (k-1) j.isLt] at hp
  have hdlast : delta v ⟨k-1,j.isLt⟩=b-(v ⟨k-1,j.isLt⟩).val := ite_eq_right hlast
  rw [hp,hdlast]
  exact Nat.add_sub_of_le (v ⟨k-1,j.isLt⟩).isLt.le

private theorem gap_check : ∀ b : Fin 18, b.val=15 ∨ b.val=16 →
    ∀ a c : Fin b.val,a≤c →
      6≤(Finset.univ.filter (fun x : Fin b.val => x≤a ∨ c≤x)).card →
      cyclicSpan a c≤b.val-12 → c.val-a.val≤b.val-12 := by native_decide

private theorem last_gap_check : ∀ b : Fin 18, (hb : b.val=15 ∨ b.val=16) →
    ∀ a : Fin b.val,
      6≤(Finset.univ.filter (fun x : Fin b.val => x≤a)).card →
      cyclicSpan a ⟨0,by omega⟩≤b.val-12 → b.val-a.val≤b.val-12 := by native_decide

theorem delta_bound {b k : ℕ} (hb : b=15 ∨ b=16) (hk0 : 0<k)
    (v : Fin k → Fin b) (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0)
    (hused : 6≤(used v).card)
    (hspan : ∀ j,cyclicSpan (v j) (v (finRotate k j))≤b-12) (j : Fin k) :
    delta v j≤b-12 := by
  have hb17 : b<18 := by omega
  by_cases hj : j.val+1<k
  · have hn := next_of_not_last j hj
    have hle : v j≤v (finRotate k j) := hm (by change j.val≤_;omega)
    have hsub : used v⊆Finset.univ.filter (fun x : Fin b => x≤v j ∨ v (finRotate k j)≤x) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_cases hi : i≤j
      · exact Or.inl (hm hi)
      · right
        exact hm (by change _≤ i.val;change ¬i.val≤j.val at hi;omega)
    have hg := gap_check ⟨b,hb17⟩ hb (v j) (v (finRotate k j)) hle
      (hused.trans (Finset.card_le_card hsub)) (hspan j)
    simpa only [delta,ite_eq_left hj] using hg
  · have hn : finRotate k j=⟨0,hk0⟩ := Fin.ext (next_of_last j hj)
    have hz' : v ⟨0,hk0⟩=⟨0,by omega⟩ := Fin.ext hz
    have hsub : used v⊆Finset.univ.filter (fun x : Fin b => x≤v j) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm ?_⟩
      change i.val≤j.val
      have := i.isLt;have := j.isLt;omega
    have hg := last_gap_check ⟨b,hb17⟩ hb (v j)
      (hused.trans (Finset.card_le_card hsub)) (by simpa only [hn,hz'] using hspan j)
    simpa only [delta,ite_eq_right hj] using hg

def support {b k : ℕ} (hb : 0<b) (w : Fin k → ℕ) (j : Fin k) : Fin b :=
  ⟨DiskCovering.Exact.Root.BoundedCompositions.«prefix» w j.val%b,Nat.mod_lt _ hb⟩

theorem support_delta {b k : ℕ} (hb : 0<b) (hk0 : 0<k)
    (v : Fin k → Fin b) (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0) :
    support hb (delta v)=v := by
  funext j
  apply Fin.ext
  change DiskCovering.Exact.Root.BoundedCompositions.«prefix» (delta v) j.val%b=(v j).val
  rw [delta_prefix hk0 v hm hz j.val j.isLt,Nat.mod_eq_of_lt (v j).isLt]

theorem delta_step {b k : ℕ} (hk0 : 0<k) (v : Fin k → Fin b)
    (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0) (j : Fin k) :
    ((v j).val+delta v j)%b=(v (finRotate k j)).val := by
  by_cases hj : j.val+1<k
  · have hn := next_of_not_last j hj
    have hle : (v j).val≤(v (finRotate k j)).val := hm (by change j.val≤_;omega)
    rw [delta,ite_eq_left hj,Nat.add_sub_of_le hle,Nat.mod_eq_of_lt (v _).isLt]
  · have hn : finRotate k j=⟨0,hk0⟩ := Fin.ext (next_of_last j hj)
    rw [delta,ite_eq_right hj,Nat.add_sub_of_le (v j).isLt.le,Nat.mod_self,hn,hz]

private theorem two_gap_check : ∀ b : Fin 18, (hb : b.val=15 ∨ b.val=16) →
    ∀ a c d : Fin b.val, ∀ s t : Fin 5,
      s.val≤b.val-12 → t.val≤b.val-12 →
      (a.val+s.val)%b.val=c.val → (c.val+t.val)%b.val=d.val →
      cyclicSpan a d≤b.val-10 → s.val+t.val≤b.val-10 := by native_decide

theorem delta_two_bound {b k : ℕ} (hb : b=15 ∨ b=16) (hk0 : 0<k)
    (v : Fin k → Fin b) (hm : Monotone v) (hz : (v ⟨0,hk0⟩).val=0)
    (hd : ∀ j,delta v j≤b-12)
    (hspan : ∀ j,cyclicSpan (v j)
      (v (finRotate k (finRotate k j)))≤b-10) (j : Fin k) :
    delta v j+delta v (finRotate k j)≤b-10 := by
  have hs := hd j
  have ht := hd (finRotate k j)
  exact two_gap_check ⟨b,by omega⟩ hb
    (v j) (v (finRotate k j)) (v (finRotate k (finRotate k j)))
    ⟨delta v j,by omega⟩ ⟨delta v (finRotate k j),by omega⟩ hs ht
    (delta_step hk0 v hm hz j) (delta_step hk0 v hm hz (finRotate k j)) (hspan j)

/-- Complete extraction from the actual unoriented short-path domain.
The returned composition has its genuine sum and directed bounds, and
the one global transport binds every physical support label. -/
theorem extract {b k : ℕ} (hb : b=15 ∨ b=16) (hk : k≤17) (hk0 : 0<k)
    (u : Fin k → Fin b) (horder : CyclicOrdered u) (hused : 6≤(used u).card)
    (hspan : ∀ j,cyclicSpan (u j) (u (finRotate k j))≤b-12)
    (htwo : ∀ j,cyclicSpan (u j)
      (u (finRotate k (finRotate k j)))≤b-10) :
    ∃ w∈DiskCovering.Exact.Root.BoundedCompositions.words (b-12) k b,
      (∀ j,w j+w (finRotate k j)≤b-10) ∧
      ∃ r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k,
        Relabels r (support (by omega : 0<b) w) u := by
  have hb17 : b≤17 := by omega
  obtain ⟨r,hm,hz⟩ := ordered_normalized hb17 hk hk0 u horder
  let v := normalized r u
  have husedv : 6≤(used v).card := by rw [normalized_used hb17 hk];exact hused
  have hs := normalized_span hb17 hk r u (b-12) hspan
  have ht := normalized_two_span hb17 hk r u (b-10) htwo
  have hd := delta_bound hb hk0 v hm hz husedv hs
  refine ⟨delta v,(DiskCovering.Exact.Root.BoundedCompositions.mem_words _ _ _ _).mpr
    ⟨hd,delta_sum hk0 v hm hz⟩,delta_two_bound hb hk0 v hm hz hd ht, r,?_⟩
  rw [support_delta (by omega) hk0 v hm hz]
  exact normalized_binding hb17 r u

end DiskCovering.N27.Lower.Classification.OrderedSupportWords
