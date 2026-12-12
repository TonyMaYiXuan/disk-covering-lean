module

public import DiskCovering.N14.Lower.Classification.RadialCapacity

@[expose] public section

namespace DiskCovering.N14.Lower.Classification.CycleGuards
open DiskCovering.Geometry.Basic (blend)
open scoped BigOperators
open DiskCovering.N14.Lower.Classification.RadialCapacity DiskCovering.Geometry.Radial.SmallCarrierRadial
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

def next3 (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
def shift4 (i : Fin 4) (k : ℕ) : Fin 4 := ⟨(i.val+k)%4,by omega⟩

theorem owner_endpoints (hρ : ρ<radiusMajorant) (E : GuardedEdge D) :
    sqDist (D.prepared.center E.left) E.owner≤(2*radiusMajorant)^2 ∧
    sqDist (D.prepared.center E.right) E.owner≤(2*radiusMajorant)^2 := by
  constructor
  · apply owner_segment hρ E
    refine ⟨1,⟨by norm_num,by norm_num⟩,?_⟩
    simp [blend,DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint]
  · apply owner_segment hρ E
    refine ⟨0,⟨by norm_num,by norm_num⟩,?_⟩
    simp [blend,DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint]

theorem triangle_guards_injective (hρ : ρ<radiusMajorant)
    (v : Fin 3 → Fin D.prepared.m) (E : Fin 3 → GuardedEdge D)
    (hleft : ∀ i, (E i).left=v i) (hright : ∀ i, (E i).right=v (next3 i))
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint))) :
    Function.Injective (fun i => (E i).guard) := by
  intro i j hg
  by_contra hij
  have hfinite : ∀ i j : Fin 3, i≠j → ∀ k : Fin 3,
      k=i ∨ k=next3 i ∨ k=j ∨ k=next3 j := by decide +kernel
  have ho : (E j).owner=(E i).owner := by simp only [DiskCovering.N14.Lower.Classification.GuardedEdge.owner,hg]
  have hi := owner_endpoints hρ (E i)
  have hj := owner_endpoints hρ (E j)
  rw [ho] at hj
  have hv (k : Fin 3) : sqDist (D.prepared.center (v k)) (E i).owner≤(2*radiusMajorant)^2 := by
    rcases hfinite i j hij k with rfl | rfl | rfl | rfl
    · simpa only [hleft] using hi.1
    · simpa only [hright] using hi.2
    · simpa only [hleft] using hj.1
    · simpa only [hright] using hj.2
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.one_disk_impossible _ (E i).owner (2*radiusMajorant)
    (mul_nonneg (by norm_num) radiusMajorant_pos.le) (owner_outside hρ (E i).guard) hcover
  intro edge hedge
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hedge
  exact ⟨by simpa only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,hleft] using hv k,
    by simpa only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,hright] using hv (next3 k)⟩

theorem quadrilateral_opposite_guards_ne (hρ : ρ<radiusMajorant)
    (v : Fin 4 → Fin D.prepared.m) (E : Fin 4 → GuardedEdge D)
    (hleft : ∀ i, (E i).left=v i) (hright : ∀ i, (E i).right=v (shift4 i 1))
    (hcover : RadialCover (List.ofFn (fun i => (E i).edgePoint))) (i : Fin 4) :
    (E i).guard≠(E (shift4 i 2)).guard := by
  intro hg
  have hfinite : ∀ i k : Fin 4,
      k=i ∨ k=shift4 i 1 ∨ k=shift4 i 2 ∨ k=shift4 (shift4 i 2) 1 := by decide +kernel
  have ho : (E (shift4 i 2)).owner=(E i).owner := by simp only [DiskCovering.N14.Lower.Classification.GuardedEdge.owner,hg]
  have hi := owner_endpoints hρ (E i)
  have hj := owner_endpoints hρ (E (shift4 i 2))
  rw [ho] at hj
  have hv (k : Fin 4) : sqDist (D.prepared.center (v k)) (E i).owner≤(2*radiusMajorant)^2 := by
    rcases hfinite i k with rfl | rfl | rfl | rfl
    · simpa only [hleft] using hi.1
    · simpa only [hright] using hi.2
    · simpa only [hleft] using hj.1
    · simpa only [hright] using hj.2
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.one_disk_impossible _ (E i).owner (2*radiusMajorant)
    (mul_nonneg (by norm_num) radiusMajorant_pos.le) (owner_outside hρ (E i).guard) hcover
  intro edge hedge
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hedge
  exact ⟨by simpa only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,hleft] using hv k,
    by simpa only [DiskCovering.N14.Lower.Classification.GuardedEdge.edgePoint,hright] using hv (shift4 k 1)⟩

theorem adjacent_repeat_of_not_injective {ι : Type*} (g : Fin 4 → ι)
    (hopposite : ∀ i, g i≠g (shift4 i 2)) (hinj : ¬ Function.Injective g) :
    ∃ i, g i=g (shift4 i 1) := by
  classical
  have hfinite : ∀ i j : Fin 4, i≠j →
      j=shift4 i 1 ∨ i=shift4 j 1 ∨ j=shift4 i 2 := by decide +kernel
  simp only [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨i,j,hg,hij⟩ := hinj
  rcases hfinite i j hij with h | h | h
  · exact ⟨i,by simpa only [h] using hg⟩
  · exact ⟨j,by simpa only [h] using hg.symm⟩
  · exact (hopposite i (by simpa only [h] using hg)).elim

/-- This elementary finite sum keeps all unused responsibility arcs. -/
theorem three_responsibility_lower (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=10) (pick : Fin 3 → Fin D.boundaryCount)
    (hinj : Function.Injective pick) :
    1-7*responsibilityCap≤∑ i, D.responsibility (pick i) := by
  let a := pick 0
  let b := pick 1
  let c := pick 2
  have hab : a≠b := hinj.ne (by decide)
  have hac : a≠c := hinj.ne (by decide)
  have hbc : b≠c := hinj.ne (by decide)
  have hpoint (j : Fin D.boundaryCount) : D.responsibility j≤responsibilityCap+
      (if j=a then D.responsibility a-responsibilityCap else 0)+
      (if j=b then D.responsibility b-responsibilityCap else 0)+
      (if j=c then D.responsibility c-responsibilityCap else 0) := by
    by_cases hja : j=a
    · subst j
      simp only [ite_true,ite_eq_right hab,ite_eq_right hac]
      linarith
    by_cases hjb : j=b
    · subst j
      simp only [ite_eq_right hab.symm,ite_true,ite_eq_right hbc]
      linarith
    by_cases hjc : j=c
    · subst j
      simp only [ite_eq_right hac.symm,ite_eq_right hbc.symm,ite_true]
      linarith
    · simpa only [ite_eq_right hja,ite_eq_right hjb,ite_eq_right hjc,add_zero] using
        (D.responsibility_lt_cap hρ j).le
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin D.boundaryCount)))
    (fun j _ => hpoint j)
  rw [D.responsibility_sum] at hs
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,hB] at hs
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  norm_num only [Nat.cast_ofNat] at hs
  have hfinal : 1-7*responsibilityCap≤
      D.responsibility a+D.responsibility b+D.responsibility c := by linarith
  simpa [a,b,c,Fin.sum_univ_succ,add_assoc] using hfinal

end
end DiskCovering.N14.Lower.Classification.CycleGuards
