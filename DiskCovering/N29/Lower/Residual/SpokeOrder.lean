module

public import DiskCovering.N29.Lower.Residual.SpokeDegree
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord
meta import DiskCovering.N29.Lower.Residual.SpokeDegree

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

def rawSSO (s : Fin 9→I) (j : Fin 9) := triple j (ownerSlot (s j))
def rawBase (s : Fin 9→I) := fixedCore ∪ Finset.univ.image (rawSSO s)

private theorem fixed_size : fixedCore.card=13 := by native_decide
private theorem fixed_no_spoke : ∀ f : ↥fixedCore,∀ x t,¬spoke x t⊆f.val := by native_decide
private theorem raw_disjoint : ∀ j t,triple j (ownerSlot t)∉fixedCore := by native_decide
private theorem raw_unique : ∀ j k t u,triple j (ownerSlot t)=triple k (ownerSlot u) → j=k := by native_decide
private theorem side_not_fixed : ∀ a t,side a t∉fixedCore := by native_decide
private theorem side_not_raw : ∀ a t j u,side a t≠triple j (ownerSlot u) := by native_decide
private theorem spoke_raw : ∀ x t j u,x.val<12 →
    (spoke x t⊆triple j (ownerSlot u) ↔ t=u ∧ (x=shell j ∨ x=shell (j+1))) := by native_decide
private theorem shell_inner : ∀ j : Fin 9,(shell j).val<12 := by decide

private theorem raw_size (s : Fin 9→I) : (rawBase s).card=22 := by
  have dis : Disjoint fixedCore (Finset.univ.image (rawSSO s)) := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact raw_disjoint j (s j) hf
  have inj : Function.Injective (rawSSO s) := fun j k eq => raw_unique j k _ _ eq
  rw [rawBase,Finset.card_union_of_disjoint dis,fixed_size,Finset.card_image_of_injective _ inj]
  decide

private theorem raw_count (s : Fin 9→I) (x : Site) (hx : x.val<12) (t : I) :
    (((rawBase s).filter (fun f => spoke x t⊆f)).card)=
      (Finset.univ.filter (fun j : Fin 9 => t=s j ∧ (x=shell j ∨ x=shell (j+1)))).card := by
  let J := Finset.univ.filter (fun j : Fin 9 => t=s j ∧ (x=shell j ∨ x=shell (j+1)))
  have eq : (rawBase s).filter (fun f => spoke x t⊆f) = J.image (rawSSO s) := by
    ext f
    constructor
    · intro hf
      obtain ⟨H,sp⟩ := Finset.mem_filter.mp hf
      rcases Finset.mem_union.mp H with core | support
      · exact False.elim (fixed_no_spoke ⟨_,core⟩ x t sp)
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp support
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(spoke_raw x t j _ hx).mp sp⟩,rfl⟩
    · intro hf
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        (spoke_raw x t j _ hx).mpr (Finset.mem_filter.mp hj).2⟩
  have inj : Function.Injective (rawSSO s) := fun a b h => raw_unique a b _ _ h
  rw [eq, Finset.card_image_of_injective _ inj]

/-- At a used owner, the two bordering physical rim faces have exactly
the two endpoints of that owner's supported shell edge as third labels.
At an unused owner the bordering physical rim faces share their third
label. No direction, order, marking or shell word is given as input. -/
theorem actual_transitions {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (s : Fin 9→I) (distinct : Function.Injective s) (ss : ∀ j,(rawSSO s j).image l∈D.labels.1) :
    ∃ S : I→Site,(∀ t,(side (S t) t).image l∈D.labels.1) ∧
      (∀ j,(S (prev (s j))=shell j ∧ S (s j)=shell (j+1)) ∨
        (S (prev (s j))=shell (j+1) ∧ S (s j)=shell j)) ∧
      ∀ t,(∀ j,s j≠t) → S (prev t)=S t := by
  obtain ⟨size,boundary,even⟩ := physical_incidence_data D l rim (owner_labels D l rim) noOOO
  choose S inner row using boundary
  let F := pull l D.labels
  let T := Finset.univ.image (fun t => side (S t) t)
  have dis : Disjoint (rawBase s) T := by
    apply Finset.disjoint_left.mpr
    intro f hf ht
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hf with fixed | sup
    · exact side_not_fixed _ _ fixed
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp sup
      exact side_not_raw _ _ _ _ eq.symm
  have base : rawBase s⊆F := by
    intro f hf
    apply (pull_mem l D.labels _).mpr
    rcases Finset.mem_union.mp hf with fixed | sup
    · exact central_faces_of_raw_support D l deepEdges (fun j => ownerSlot (s j)) ss _ fixed
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp sup
      exact ss j
  have inj : Function.Injective (fun t => side (S t) t) := fun t u h =>
    side_unique _ _ _ _ (inner t) (inner u) h
  have part : rawBase s∪T=F := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset base
      intro f hf
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
      exact row t
    · rw [Finset.card_union_of_disjoint dis,raw_size,size]
      simp [T,Finset.card_image_of_injective _ inj]
  have parity (x : Site) (hx : x.val<12) (t : I) :
      ((Finset.univ.filter (fun j : Fin 9 => t=s j ∧ (x=shell j ∨ x=shell (j+1)))).card+
      bits (S (prev t)) (S t) x)%2=0 := by
    have h := even x hx t
    change ((F.filter _).card)%2=0 at h
    rw [←part,Finset.filter_union,Finset.card_union_of_disjoint
      (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),raw_count _ _ hx] at h
    change (_+((Finset.univ.image (fun t => side (S t) t)).filter _).card)%2=0 at h
    rwa [side_count S inner x hx t] at h
  refine ⟨S,fun t => (pull_mem l D.labels _).mp (row t),?_,?_⟩
  · intro j
    have odd (x : Site) (hx : x=shell j ∨ x=shell (j+1)) : S (prev (s j))=x ∨ S (s j)=x := by
      have xi : x.val<12 := by rcases hx with h | h <;> rw [h] <;> apply shell_inner
      have h := parity x xi (s j)
      have one : Finset.univ.filter (fun k : Fin 9 => s j=s k ∧ (x=shell k ∨ x=shell (k+1)))={j} := by
        ext k
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hk; exact (distinct hk.1).symm
        · rintro rfl; exact ⟨rfl,hx⟩
      rw [one,Finset.card_singleton] at h
      by_contra! missing
      simp [bits,missing.1,missing.2] at h
    have left := odd (shell j) (Or.inl rfl)
    have right := odd (shell (j+1)) (Or.inr rfl)
    rcases left with a | a <;> rcases right with b | b
    · exact False.elim (shell_distinct j (a.symm.trans b))
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact False.elim (shell_distinct j (a.symm.trans b))
  · intro t miss
    let x := S t
    have h := parity x (inner t) t
    have zero : Finset.univ.filter (fun j : Fin 9 => t=s j ∧ (x=shell j ∨ x=shell (j+1)))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj; exact miss j (Finset.mem_filter.mp hj).2.1.symm
    rw [zero,Finset.card_empty] at h
    by_contra neq
    simp [bits,x,neq] at h

private theorem shell_one : Function.Injective shell := by
  intro i j h; exact Fin.ext (congrArg (fun s : Site => s.val) h)
private theorem R9 : ∀ j : Fin 9,finRotate 9 j=j+1 := by decide
private theorem NR : ∀ j : Fin 9,j≠j+1 ∧ j≠(j+1)+1 := by decide
private theorem rp : ∀ i : I,finRotate 17 (prev i)=i := by decide
private theorem pr : ∀ i : I,prev (finRotate 17 i)=i := by decide
private theorem pairI : ∀ j k : Fin 9,s(j,finRotate 9 j)=s(k,finRotate 9 k) → j=k := by decide

/-- The actual nine SSO supporters occur in one common shell direction
around the original seventeen owners. Opposite local turns, even at
widely separated owners, cannot be combined. -/
theorem oriented_transitions {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (o : Fin 9→I) (distinct : Function.Injective o) (ss : ∀ j,(rawSSO o j).image l∈D.labels.1) :
    ∃ w : I→Fin 9,(∀ t,(side (shell (w t)) t).image l∈D.labels.1) ∧
      (∀ t,(∀ j,o j≠t) → w (prev t)=w t) ∧
      ((∀ j,w (prev (o j))=j ∧ w (o j)=j+1) ∨
        (∀ j,w (prev (o j))=j+1 ∧ w (o j)=j)) := by
  obtain ⟨S,actual,used,idle⟩ := actual_transitions D l rim noOOO deepEdges o distinct ss
  let onShell (t : I) := ∃ j : Fin 9,S t=shell j
  have same (t : I) : onShell (prev t) ↔ onShell t := by
    by_cases hit : ∃ j,o j=t
    · obtain ⟨j,rfl⟩ := hit
      rcases used j with ⟨a,b⟩ | ⟨a,b⟩
      · exact iff_of_true ⟨j,a⟩ ⟨j+1,b⟩
      · exact iff_of_true ⟨j+1,a⟩ ⟨j,b⟩
    · have h := idle t (fun j eq => hit ⟨j,eq⟩)
      change (∃ j,S (prev t)=shell j) ↔ (∃ j,S t=shell j)
      rw [h]
  have base : onShell (o 0) := by
    rcases used 0 with ⟨_,b⟩ | ⟨_,b⟩ <;> exact ⟨_,b⟩
  have allS (t : I) : ∃ j : Fin 9,S t=shell j := (prev_chain onShell same _ t).mp base
  choose w hw using allS
  have hit (j : Fin 9) : (w (prev (o j))=j ∧ w (o j)=j+1) ∨
      (w (prev (o j))=j+1 ∧ w (o j)=j) := by
    rcases used j with ⟨a,b⟩ | ⟨a,b⟩
    · left; exact ⟨shell_one ((hw _).symm.trans a),shell_one ((hw _).symm.trans b)⟩
    · right; exact ⟨shell_one ((hw _).symm.trans a),shell_one ((hw _).symm.trans b)⟩
  have still (t : I) (h : ∀ j,o j≠t) : w (prev t)=w t :=
    shell_one ((hw _).symm.trans ((idle t h).trans (hw _)))
  have changeAt (t : I) (h : w t≠w (finRotate 17 t)) :
      ∃ j,o j=finRotate 17 t ∧ s(w t,w (finRotate 17 t))=s(j,finRotate 9 j) := by
    by_cases found : ∃ j,o j=finRotate 17 t
    · obtain ⟨j,hj⟩ := found
      refine ⟨j,hj,?_⟩
      have h := hit j
      rw [hj,pr] at h
      rcases h with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b,R9]
      · rw [a,b,R9]; exact Sym2.eq_swap
    · exact False.elim (h (by simpa only [pr] using still (finRotate 17 t) (fun j h => found ⟨j,h⟩)))
  have steps (t : I) : w t=w (finRotate 17 t) ∨ w (finRotate 17 t)=finRotate 9 (w t) ∨
      w t=finRotate 9 (w (finRotate 17 t)) := by
    by_cases eq : w t=w (finRotate 17 t)
    · exact Or.inl eq
    obtain ⟨j,hj,_⟩ := changeAt t eq
    have p := hit j
    rw [hj,pr] at p
    rcases p with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inr (Or.inl (by rw [a,b,R9]))
    · exact Or.inr (Or.inr (by rw [a,b,R9]))
  have one (t u : I) (ht : w t≠w (finRotate 17 t)) (hu : w u≠w (finRotate 17 u))
      (e : s(w t,w (finRotate 17 t))=s(w u,w (finRotate 17 u))) : t=u := by
    obtain ⟨j,hj,ej⟩ := changeAt t ht
    obtain ⟨k,hk,ek⟩ := changeAt u hu
    have jk := pairI j k (ej.symm.trans (e.trans ek))
    exact (finRotate 17).injective (hj.symm.trans ((congrArg o jk).trans hk))
  have allE (j : Fin 9) : ∃ t,s(w t,w (finRotate 17 t))=s(j,finRotate 9 j) := by
    refine ⟨prev (o j),?_⟩
    rw [rp,R9]
    rcases hit j with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b]
    · rw [a,b]; exact Sym2.eq_swap
  have direction := Geometry.FiniteComplex.FiniteDirectedCycles.cyclic_word_ring_orientation (by decide : 3≤9) w steps one allE
  refine ⟨w,fun t => (hw t) ▸ actual t,still,?_⟩
  rcases direction with fw | bw
  · left; intro j
    rcases hit j with h | ⟨a,b⟩
    · exact h
    have step := fw (prev (o j))
    rw [rp,a,b,R9] at step
    rcases step with eq | eq
    · exact False.elim ((NR j).1 eq.symm)
    · exact False.elim ((NR j).2 eq)
  · right; intro j
    rcases hit j with ⟨a,b⟩ | h
    · have step := bw (prev (o j))
      rw [rp,a,b,R9] at step
      rcases step with eq | eq
      · exact False.elim ((NR j).1 eq)
      · exact False.elim ((NR j).2 eq)
    · exact h

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
