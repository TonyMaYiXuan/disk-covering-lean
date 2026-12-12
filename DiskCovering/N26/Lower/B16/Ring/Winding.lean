module

public import DiskCovering.N26.Lower.B16.Ring.Order
public import DiskCovering.N26.Lower.Minimality.RimCounts
meta import DiskCovering.N26.Lower.B16.Ring.Order
meta import DiskCovering.N26.Lower.Minimality.RimCounts

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Winding
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Cuts DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Order DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N26.Lower.Minimality
open scoped Classical BigOperators
noncomputable section

def bit (a b t : Fin 16) : ℕ := if before a b t then 1 else 0

private theorem balance : ∀ a b t : Fin 16,
    bit a b (finRotate 16 t)+(if finRotate 16 t=b then 1 else 0)=
      bit a b t+(if finRotate 16 t=a then 1 else 0) := by native_decide

private theorem length_check : ∀ a b : Fin 16, (∑ t,bit a b t)=distance a b := by native_decide
private theorem nonempty_check : ∀ a b : Fin 16, a≠b → bit a b a=1 := by native_decide
private theorem support_check : ∀ (k K t : Fin 11),
    k.val≤9 → DiskCovering.N26.Lower.Classification.supported 16 k K t=true → 6≤K.val := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=16)

def step (i : Fin A.rim.size) :=
  distance (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i)

def marks := Finset.univ.image (mark D hb A)
def live (i : Fin A.rim.size) (t : Fin 16) :=
  bit (mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)) (mark D hb A i) t
def multiplicity (t : Fin 16) := ∑ i,live D A hb i t

theorem six_marks (hR : R≤workingUpper) (hm : D.m=26) : 6≤(marks D A hb).card := by
  obtain ⟨X⟩ := DiskCovering.N26.Lower.Classification.original_cycle D hR
  have ten := ((DiskCovering.N26.Lower.Classification.shell_cases X hm).2.2.1 hb).2
  let owners := (usedOwners X).card
  let repeats := (DiskCovering.N26.Lower.Classification.repeatedOwners X).card
  have budget : owners+repeats≤X.cycle.length := DiskCovering.N26.Lower.Classification.repeat_budget (C:=X)
  let k : Fin 11 := ⟨X.cycle.length,by omega⟩
  let K : Fin 11 := ⟨owners,by omega⟩
  let t : Fin 11 := ⟨repeats,by omega⟩
  have check : DiskCovering.N26.Lower.Classification.supported 16 k.val K.val t.val=true :=
    DiskCovering.N26.Lower.Classification.actual_supported_at (DiskCovering.N26.Lower.Classification.atCap D hR) X hb
  have lo : 6≤(usedOwners X).card := support_check k K t ten check
  have sub : (usedOwners X).image (finCongr hb) ⊆ marks D A hb := by
    intro z hz
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨j,_,_,matchOwner⟩ := Minimality.EightSupport.edge_identified_mid D hR hm A X (Or.inr (Or.inr (Or.inl hb))) i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg (finCongr hb) matchOwner⟩
  have ct := Finset.card_le_card sub
  have sameCard : ((usedOwners X).image (finCongr hb)).card=(usedOwners X).card :=
    Finset.card_image_of_injective _ (finCongr hb).injective
  exact lo.trans (sameCard.symm.trans_le ct)

theorem uniform (s t : Fin 16) : multiplicity D A hb s=multiplicity D A hb t := by
  let p := (finRotate A.rim.size).symm
  let m := mark D hb A
  have per (u : Fin 16) : multiplicity D A hb (finRotate 16 u)=multiplicity D A hb u := by
    let e := fun i : Fin A.rim.size => if finRotate 16 u=m i then 1 else 0
    have sums := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun (i : Fin A.rim.size) _ => balance (m (p i)) (m i) u)
    change (∑ i,(live D A hb i (finRotate 16 u)+e i))=(∑ i,(live D A hb i u+e (p i))) at sums
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,p.sum_comp e] at sums
    exact Nat.add_right_cancel sums
  have loop (n : ℕ) : multiplicity D A hb ((finRotate 16)^[n] s)=multiplicity D A hb s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',per,ih]
  obtain ⟨i,hi⟩ := (rotateAt_bijective s).surjective t
  exact hi ▸ (loop i.val).symm

/-- Each nonempty support sector uses at most its initial marked owner.
Repeated supports do not require injective marking. -/
theorem at_most_one (i : Fin A.rim.size) : ∑ t∈marks D A hb,live D A hb i t≤1 := by
  let p := mark D hb A (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)
  have small (t : Fin 16) (ht : t∈marks D A hb) :
      live D A hb i t ≤ (if t=p then 1 else 0) := by
    by_cases h : t=p
    · rw [ite_eq_left h]; dsimp only [live,bit]; split <;> decide
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp ht
      have miss := no_other_label D hb A i j (eq.symm ▸ h)
      simp only [live,bit,←eq,ite_eq_right miss]
      exact Nat.zero_le _
  have cap := Finset.sum_le_sum small
  have pMem : p∈marks D A hb := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simpa only [Finset.sum_ite_eq',pMem,ite_true] using cap

theorem wind_all (hR : R≤workingUpper) (hm : D.m=26) :
    ∑ i,step D A hb i=16 := by
  let m := mark D hb A
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim
  let c := multiplicity D A hb 0
  let S := marks D A hb
  have K : 6≤S.card := six_marks D A hb hR hm
  have total : D.B+(DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card=D.m := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  have small := Finset.card_le_card (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset A.root)
  have k := A.root_off_rim
  have ten : A.rim.size≤10 := by omega
  have per (t : Fin 16) : multiplicity D A hb t=c := uniform D A hb t 0
  have bound : S.card*c ≤ A.rim.size := by
    calc
      S.card*c = ∑ t∈S,multiplicity D A hb t := by simp [per]
      _ = ∑ i,∑ t∈S,live D A hb i t := Finset.sum_comm
      _ ≤ ∑ _ : Fin A.rim.size,1 := Finset.sum_le_sum fun i _ => at_most_one D A hb i
      _ = _ := by simp
  have positive : 0<c := by
    by_contra! zero
    have same (i : Fin A.rim.size) : m (p i)=m i := by
      by_contra bad
      have pat := nonempty_check _ _ bad
      have le := Finset.single_le_sum (f:=fun j => live D A hb j (m (p i)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change bit (m (p i)) (m i) (m (p i))≤multiplicity D A hb (m (p i)) at le
      rw [per,pat] at le
      omega
    let o : Fin A.rim.size := ⟨0,by have := A.seven; omega⟩
    have move (i : Fin A.rim.size) : m (finRotate A.rim.size i)=m i := by
      simpa only [p,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] using (same (finRotate A.rim.size i)).symm
    have loop (n : ℕ) : m ((finRotate A.rim.size)^[n] o)=m o := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',move,ih]
    have subset : S⊆{m o} := by
      intro t ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨u,hu⟩ := (rotateAt_bijective o).surjective j
      exact Finset.mem_singleton.mpr (hu ▸ loop u.val)
    have low := Finset.card_le_card subset
    simp only [Finset.card_singleton] at low
    omega
  have one : c=1 := by
    have h := Nat.mul_le_mul_right c K
    omega
  calc
    (∑ i,step D A hb i) = ∑ i,∑ t,live D A hb i t :=
      Finset.sum_congr rfl (fun i _ => (length_check (m (p i)) (m i)).symm)
    _ = ∑ t : Fin 16,multiplicity D A hb t := Finset.sum_comm
    _ = 16 := by simp [per,one]

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.Winding
