module

public import DiskCovering.N29.Lower.Classification.SignedShellArea
public import DiskCovering.N29.Lower.B18.Support

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NinePair
open Geometry.Basic (length)
open B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section

def fiber {α : Type*} [DecidableEq α] (o : Fin 9→α) (u : α) :=
  Finset.univ.filter fun i => o i=u

theorem sum_fiber {α : Type*} [Fintype α] [DecidableEq α] (o : Fin 9→α) (p : Fin 9→ℝ) :
    (∑ u,∑ i∈fiber o u,p i)=∑ i,p i := by
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem count_fiber {α : Type*} [Fintype α] [DecidableEq α] (o : Fin 9→α) :
    (∑ u,((fiber o u).card:ℝ))=9 := by
  have h := sum_fiber o (fun _ => (1:ℝ))
  simpa using h

def twice {α : Type*} [Fintype α] [DecidableEq α] (o : Fin 9→α) :=
  Finset.univ.filter fun u => (fiber o u).card=2

def indicator {α : Type*} [DecidableEq α] (o : Fin 9→α) (u : α) : ℝ :=
  if (fiber o u).card=2 then 1 else 0

theorem indicator_sum {α : Type*} [Fintype α] [DecidableEq α] (o : Fin 9→α) :
    (∑ u,indicator o u)=((twice o).card:ℝ) := by
  calc
    _ = ∑ u ∈ twice o, (1 : ℝ) := by
      rw [twice, Finset.sum_filter]
      rfl
    _ = _ := by simp

def Typed {n : ℕ} {O : Finset (Fin n)} (o : Fin 9→Fin n) (ho : ∀ i,o i∈O) :
    Fin 9→↥O := fun i => ⟨o i,ho i⟩

variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
variable (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
variable (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
  (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)

private def adjacent (i j : Fin 9) := i=j ∨ j=slot i 1 ∨ i=slot j 1

private theorem no_triangle : ∀ i j k : Fin 9, adjacent i j → adjacent i k → adjacent j k →
    i=j ∨ i=k ∨ j=k := by
  unfold adjacent
  decide

include M W hu G

theorem fiber_le_two (u : ↥(positiveOwners d)) : (fiber (Typed o L.2.2.1) u).card≤2 := by
  let F := fiber (Typed o L.2.2.1) u
  have bound (i j) (hi : i∈F) (hj : j∈F) : adjacent i j := by
    have eq := ((Finset.mem_filter.mp hj).2).trans ((Finset.mem_filter.mp hi).2).symm
    exact same_support_adjacent (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) (congrArg Subtype.val eq)
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp h
  rcases no_triangle i j k (bound i j hi hj) (bound i k hi hk) (bound j k hj hk) with h|h|h
  · exact ij h
  · exact ik h
  · exact jk h

theorem two_angles {u : ↥(positiveOwners d)} {i j : Fin 9}
    (diff : i≠j) (hi : Typed o L.2.2.1 i=u) (hj : Typed o L.2.2.1 j=u) :
    ((a i).val+(a j).val≤2*Real.arcsin (2/DiskCovering.N29.Lower.Classification.EightPrice.radial d u.val)) ∧
    (a i).val+(a j).val≤122/100 := by
  have pos := DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu
  have scale : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1 := by norm_num [Root.cap] at hu; norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]; linarith
  have qpos : 0<(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  have dom := DiskCovering.N29.Lower.Classification.EightPrice.owner_domain M scale u.property
  have hlen : 0<length (d u.val) := by
    have p := dom.1
    norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q,DiskCovering.N29.Lower.Classification.EightPrice.radial] at p
    linarith
  have comparison : 2*r/length (d u.val)≤2/DiskCovering.N29.Lower.Classification.EightPrice.radial d u.val := by
    apply (div_le_div_iff₀ hlen (mul_pos qpos hlen)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right scale hlen.le]
  have same : o j=o i := congrArg Subtype.val (hj.trans hi.symm)
  have span2 (x : Fin 9) (hx : o x=u.val) (he : o (slot x 1)=o x) :
      (a x).val+(a (slot x 1)).val ≤ 2*Real.arcsin (2*r/length (d u.val)) ∧
      2*Real.arcsin (2*r/length (d u.val))≤122/100 := by
    have h := same_support_span (D:=D) M W hu L G pos x 1 (by omega) he
    rw [hx] at h
    have e : span a x (1+1)=(a x).val+(a (slot x 1)).val := by
      simp [span,Finset.sum_range_succ,slot_zero]
    exact ⟨by rw [←e]; exact (le_abs_self _).trans h.1,h.2⟩
  have adj := same_support_adjacent (D:=D) M W hu L G pos same
  have result : (a i).val+(a j).val≤2*Real.arcsin (2*r/length (d u.val)) ∧
      2*Real.arcsin (2*r/length (d u.val))≤122/100 := by
    rcases adj with eq | eq | eq
    · exact (diff eq).elim
    · subst j; exact span2 i (congrArg Subtype.val hi) same
    · subst i; have H := span2 j (congrArg Subtype.val hj) same.symm
      simpa only [add_comm] using H
  exact ⟨result.1.trans (mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin comparison) (by norm_num)),
    result.1.trans result.2⟩

theorem at_most_two_doubles : (twice (Typed o L.2.2.1)).card≤2 := by
  let f := Typed o L.2.2.1
  let δ := fun i => (a i).val
  have hl (u : ↥(positiveOwners d)) :
      (∑ i∈fiber f u,δ i) ≤ (82/100:ℝ)*((fiber f u).card:ℝ)-(42/100:ℝ)*indicator f u := by
    have max := fiber_le_two (D:=D) M W hu L G u
    change (fiber f u).card≤2 at max
    have cases' : (fiber f u).card=0 ∨ (fiber f u).card=1 ∨ (fiber f u).card=2 := by omega
    rcases cases' with z|s|t
    · simp [Finset.card_eq_zero.mp z,indicator]
    · obtain ⟨i,h⟩ := Finset.card_eq_one.mp s
      have b := (abs_le.mp (step_limit (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu) i)).2
      simpa [indicator,h,δ] using b
    · obtain ⟨i,j,ij,h⟩ := Finset.card_eq_two.mp t
      have hi : i∈fiber f u := by rw [h]; simp
      have hj : j∈fiber f u := by rw [h]; simp
      have H := (two_angles (D:=D) M W hu L G ij (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2).2
      simp [indicator,h,ij,δ]
      linarith only [H]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => hl u)
  rw [sum_fiber,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,count_fiber,indicator_sum] at sum
  change (∑ i,(a i).val)≤_ at sum
  rw [G.1] at sum
  change (twice f).card ≤ 2
  by_contra! bad
  have h : (3:ℝ)≤((twice f).card:ℝ) := by exact_mod_cast (show 3≤(twice f).card by omega)
  linarith only [sum,h,Real.pi_gt_d4]

end
end DiskCovering.N29.Lower.Classification.NinePair
