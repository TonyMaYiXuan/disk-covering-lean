module

public import DiskCovering.N29.Lower.B18.FanPhysical
meta import DiskCovering.N29.Lower.B18.FanPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (neighbors shell shell_lower)
open Geometry.Basic (length)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

private theorem span_ten (a : Lifts 10) (i : Fin 10) : span a i 10 = ∑ j,(a j).val := by
  unfold span
  rw [← Fin.sum_univ_eq_sum_range (fun j : Nat => (a (slot i j)).val) 10]
  have read (j : Fin 10) : slot i j.val = i+j := Fin.ext rfl
  simp only [read]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j : Fin 10 => (a j).val)

private theorem run_close {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin 10→Fin n} {a : Lifts 10}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels S (positiveOwners d) D.labels.1 v o) (H : NineGeometry d v a)
    (hpos : ∀ k,0<length (d (v k))) {i j : Fin 10} (same : o j=o i) :
    ∃ k : Fin 3, j=slot i k.val ∨ i=slot j k.val := by
  have exclude (x : Fin 10) (k : ℕ) (low : 3≤k) (high : k≤5) (eqn : o (slot x k)=o x) : False := by
    obtain ⟨charge,cap⟩ := same_support_span (D:=D) L W hu P H hpos x k high eqn
    let t := 10-(k+1)
    have count : k+1+t=10 := by dsimp [t]; omega
    have short : (t:ℝ)≤6 := by exact_mod_cast (show t≤6 by dsimp [t]; omega)
    have total := span_add a x (k+1) t
    rw [count,span_ten,H.1] at total
    have tail := span_abs a (step_limit (D:=D) L W hu P H hpos) (slot x (k+1)) t
    linarith only [charge,cap,total,le_abs_self (span a x (k+1)),le_abs_self (span a (slot x (k+1)) t),
      tail,short,Real.pi_gt_d4]
  have alternatives : ∀ x y : Fin 10,(∃ k : Fin 3,y=slot x k.val ∨ x=slot y k.val) ∨
    (∃ k : Fin 6,3≤k.val ∧ (y=slot x k.val ∨ x=slot y k.val)) := by native_decide
  rcases alternatives i j with h|⟨k,hk,h|h⟩
  · exact h
  · exact (exclude i k.val hk (by omega) (h ▸ same)).elim
  · exact (exclude j k.val hk (by omega) (h ▸ same.symm)).elim

/-- In a ten-star each shell edge already has its deep third vertex. If
the same outer label occurs on the two flanking edges then three-cycle
filling and the two-face edge bound force it on the middle edge too. -/
private theorem middle {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n}
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (ins : ∀ i,∃ x∈Q,({v i,v (finRotate 10 i),x}:Finset (Fin n))∈D.labels.1)
    (i : Fin 10) (eqn : o (slot i 2)=o i) : o (slot i 1)=o i := by
  let j := slot i 1
  let k := slot i 2
  obtain ⟨x,hx,insJ⟩ := ins j
  let p := v j
  let z := v k
  let y := o i
  let t := o j
  have steps : finRotate 10 i=j ∧ finRotate 10 j=k := by
    constructor
    · simpa only [slot_zero] using (slot_succ i 0).symm
    · exact (slot_succ i 1).symm
  have ne : ∀ l : Fin 10,slot l 1≠slot l 2 := by native_decide
  have pz : p≠z := P.1.ne (ne i)
  have mem (m) : v m∈Q := (Finset.mem_filter.mp (show v m∈shell Q (positiveOwners d) D.labels.1 from
      P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ m))).1
  have diff {m l} : v m≠o l := fun he => Finset.disjoint_left.mp A.nonowners (mem m) (by simpa only [he] using P.2.2.1 l)
  have xy : x≠y := fun he => Finset.disjoint_left.mp A.nonowners hx (by simpa only [he] using P.2.2.1 i)
  have xt : x≠t := fun he => Finset.disjoint_left.mp A.nonowners hx (by simpa only [he] using P.2.2.1 j)
  have pY : y∈neighbors D.labels.1 p := adjacent_of_face (P.2.2.2 i) (diff (m:=j) (l:=i))
    (by simp [p,←steps.1]) (by simp [y])
  have zY : y∈neighbors D.labels.1 z := by
    have e : o k=y := eqn
    rw [←e]
    exact adjacent_of_face (P.2.2.2 k) (diff (m:=k) (l:=k)) (by simp [z]) (by simp)
  have normal : ({p,z,t}:Finset (Fin n))∈D.labels.1 := by simpa only [p,z,t,steps.2] using P.2.2.2 j
  have filled := original_three D (adjacent_of_face normal pz (by simp) (by simp)) zY (neighbor_symm pY)
  have inside : ({p,z,x}:Finset (Fin n))∈D.labels.1 := by simpa only [p,z,steps.2] using insJ
  by_contra bad
  change t≠y at bad
  let V := D.labels.1.filter fun f => p∈f ∧ z∈f
  let triple (h : Fin n) : Finset (Fin n) := {p,z,h}
  have setMem (h) (hf : triple h∈D.labels.1) : triple h∈V := Finset.mem_filter.mpr ⟨hf,by simp [triple]⟩
  have unq {α β : Fin n} (h₁ : α≠p) (h₂ : α≠z) (h : triple α=triple β) : α=β := by
    have hh : α∈triple β := h ▸ (by simp [triple] : α∈triple α)
    simpa [triple,h₁,h₂] using hh
  have ty : triple t≠triple y := fun e => bad (unq (diff (m:=j) (l:=j)).symm (diff (m:=k) (l:=j)).symm e)
  have tx : triple t≠triple x := fun e => xt (unq (diff (m:=j) (l:=j)).symm (diff (m:=k) (l:=j)).symm e).symm
  have yx : triple y≠triple x := fun e => xy (unq (diff (m:=j) (l:=i)).symm (diff (m:=k) (l:=i)).symm e).symm
  have sub : ({triple t,triple y,triple x}:Finset (Finset (Fin n)))⊆V := by
    intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact setMem _ normal
    · exact setMem _ filled
    · exact setMem _ inside
  have badcard := (Finset.card_le_card sub).trans (pair_at_most_two D pz)
  simp [ty,tx,yx] at badcard

def run (i : Fin 10) (j : Fin 3) := (Finset.range (j.val+1)).image (slot i)

private theorem run_patterns :
    ∀ B ∈ (Finset.univ : Finset (Fin 10)).powerset, B.Nonempty →
      (∀ i ∈ B, ∀ k ∈ B, ∃ j : Fin 3, k=slot i j.val ∨ i=slot k j.val) →
      (∀ i ∈ B, slot i 2∈B → slot i 1∈B) →
      ∃ (i : Fin 10) (j : Fin 3), B=run i j ∧ B.card=j.val+1 ∧ i∈B ∧ slot i j.val∈B := by
  native_decide

/-- All nonempty original support fibers have size one, two or three,
are cyclic intervals, and pay their physical enclosing cone only once. -/
theorem owner_runs_with_inside {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n} {a : Lifts 10}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) (ins : ∀ i,∃ x∈Q,({v i,v (finRotate 10 i),x}:Finset (Fin n))∈D.labels.1)
    (y : Fin n) :
    let B := Finset.univ.filter (fun j => o j=y)
    B.Nonempty → ∃ (i : Fin 10) (j : Fin 3), B=run i j ∧ B.card=j.val+1 ∧
      (∑ t∈B,(a t).val)≤cone (DiskCovering.N29.Lower.Classification.EightPrice.radial d y) := by
  let B := Finset.univ.filter (fun j => o j=y)
  change B.Nonempty → _
  intro hn
  have pos (k : Fin 10) : 0<length (d (v k)) := by
    have hmem := P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ k)
    have hh := shell_lower D L.covering W hmem
    have h := hu.trans_lt (show (Root.cap:ℝ)<2/9 by norm_num [Root.cap])
    linarith
  have eqy {i : Fin 10} (hi : i∈B) : o i=y := (Finset.mem_filter.mp hi).2
  obtain ⟨i,j,br,bc,hi,hj⟩ := run_patterns B (Finset.mem_powerset.mpr (Finset.subset_univ _))
    hn (fun u hu' w hw => run_close (D:=D) L W hu P H pos
    ((eqy hw).trans (eqy hu').symm)) (fun u hu' h₂ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (middle D A P ins u ((eqy h₂).trans (eqy hu').symm)).trans (eqy hu')⟩)
  have hs := (same_support_span (D:=D) L W hu P H pos i j.val (by omega) ((eqy hj).trans (eqy hi).symm)).1
  rw [eqy hi] at hs
  have hs' : (∑ t∈B,(a t).val)=span a i (j.val+1) := by
    rw [br,run,Finset.sum_image]
    · rfl
    · have finite : ∀ k : Fin 10,∀ a b : Fin 3,slot k a.val=slot k b.val → a=b := by native_decide
      intro u hu' w hw eqn
      have hi' := Finset.mem_range.mp hu'
      have hj' := Finset.mem_range.mp hw
      exact congrArg Fin.val (finite i ⟨u,by omega⟩ ⟨w,by omega⟩ eqn)
  refine ⟨i,j,br,bc,?_⟩
  rw [hs']
  apply (le_abs_self _).trans
  apply hs.trans
  unfold cone DiskCovering.N29.Lower.Classification.EightPrice.radial
  apply mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin _) (by norm_num)
  have hy := DiskCovering.N29.Lower.Classification.NineDisk.far L.covering.1 y (W.positive_touch ((eqy hi) ▸ P.2.2.1 i))
  have qpos : 0<(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  have leng : 0<length (d y) := by linarith [hu.trans_lt (show (Root.cap:ℝ)<1 by norm_num [Root.cap])]
  apply (div_le_div_iff₀ leng (mul_pos qpos leng)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right (scaled_small hu) leng.le]

theorem owner_runs {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} (A : Autonomous d mark r D.labels Q)
    {v o : Fin 10→Fin n} {a : Lifts 10} {x : Fin n} (hx : x∈Q)
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) (ins : ∀ i,({v i,v (finRotate 10 i),x}:Finset (Fin n))∈D.labels.1)
    (y : Fin n) :
    let B := Finset.univ.filter (fun j => o j=y)
    B.Nonempty → ∃ (i : Fin 10) (j : Fin 3), B=run i j ∧ B.card=j.val+1 ∧
      (∑ t∈B,(a t).val)≤cone (DiskCovering.N29.Lower.Classification.EightPrice.radial d y) :=
  owner_runs_with_inside D A L W hu P H (fun j => ⟨x,hx,ins j⟩) y

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
