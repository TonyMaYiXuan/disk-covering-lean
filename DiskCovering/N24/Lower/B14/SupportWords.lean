module

public import DiskCovering.N24.Lower.B14.FanSteps

@[expose] public section

namespace DiskCovering.N24.Lower.B14.OwnerFan
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

def guard (C : CentralGeometry D) (s : Fin C.rim.size) := DiskCovering.N24.Lower.B14.SupportCircle.owner D C.rim s
def span (C : CentralGeometry D) (s : Fin C.rim.size) :=
  forward (guard D C (previous C.rim s)) (guard D C s)

theorem guard_label (C : CentralGeometry D) (s : Fin C.rim.size) :
    D.boundary.owner (guard D C s)=C.rim.support s := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex D.boundary) _

def midIndex (C : CentralGeometry D) (s : Fin C.rim.size)
    (j : Fin ((star D C s).length-2)) : Fin (star D C s).length :=
  ⟨j.val+1,by have := j.isLt; omega⟩

def ownerAt (C : CentralGeometry D) (s : Fin C.rim.size) (h₀ : (outerNonowners C).card=0)
    (j : Fin ((star D C s).length-2)) : Fin D.B :=
  Classical.choose ((middle_owner D C s h₀ (midIndex D C s j) (by dsimp [midIndex]; omega)
    (by have := j.isLt; dsimp [midIndex]; omega)).exists)

theorem ownerAt_label (C : CentralGeometry D) (s : Fin C.rim.size) (h₀ : (outerNonowners C).card=0)
    (j : Fin ((star D C s).length-2)) :
    D.boundary.owner (ownerAt D C s h₀ j)=(star D C s).vertex (midIndex D C s j) :=
  Classical.choose_spec ((middle_owner D C s h₀ (midIndex D C s j) (by dsimp [midIndex]; omega)
    (by have := j.isLt; dsimp [midIndex]; omega)).exists)

theorem lift_next (hb : D.B=14) {b i j : Fin D.B} (li : forward b i≤3) (lj : forward b j≤3)
    (step : D.boundary.next i=j ∨ D.boundary.next (D.boundary.next i)=j) :
    forward b i<forward b j ∧ forward b j≤forward b i+2 := by
  have bi : b.val<14 := hb ▸ b.isLt
  have ii : i.val<14 := hb ▸ i.isLt
  have ji : j.val<14 := hb ▸ j.isLt
  have nv (k : Fin D.B) : (D.boundary.next k).val=(k.val+1)%14 := by
    change (k.val + 1) % D.B = _
    exact congrArg (fun n => (k.val + 1) % n) hb
  rcases step with st|st <;> have e := congrArg Fin.val st <;> simp only [nv] at e
  all_goals dsimp only [forward] at *; simp only [hb] at li lj ⊢; split_ifs at * <;> omega

theorem lift_unit (hb : D.B=14) {b i j : Fin D.B} (li : forward b i≤3) (lj : forward b j≤3)
    (step : D.boundary.next i=j) : forward b j=forward b i+1 := by
  have bi : b.val<14 := hb ▸ b.isLt
  have ii : i.val<14 := hb ▸ i.isLt
  have ji : j.val<14 := hb ▸ j.isLt
  have eq : (i.val+1)%14=j.val := by
    have e := congrArg Fin.val step
    change (i.val+1)%D.B=j.val at e
    simpa only [hb] using e
  dsimp only [forward] at li lj ⊢
  simp only [hb] at li lj ⊢
  split_ifs at * <;> omega

theorem lift_difference (hb : D.B=14) {b i j : Fin D.B}
    (li : forward b i≤3) (_lj : forward b j≤3) (ord : forward b i≤forward b j) :
    forward i j=forward b j-forward b i := by
  have bi : b.val<14 := hb ▸ b.isLt
  have ii : i.val<14 := hb ▸ i.isLt
  have ji : j.val<14 := hb ▸ j.isLt
  dsimp only [forward] at *
  simp only [hb] at li _lj ord ⊢
  split_ifs at * <;> omega

/-- The two end labels are the actual support owners. An interior jump
of length two must cross an original three-owner ear. -/
def OrderedFan (C : CentralGeometry D) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B) : Prop :=
    let d := (star D C s).length-2
    ∃ b : Fin D.B, (∀ j,forward b (o j)≤3) ∧ StrictMono (fun j=>forward b (o j)) ∧
      (∀ (j k : Fin d),j.val+1=k.val →
        (D.boundary.next (o j)=o k ∨
          (D.boundary.next (D.boundary.next (o j))=o k ∧ Ear D (o j)))) ∧
      (∀ j : Fin d,j.val=0 → o j=guard D C (previous C.rim s)) ∧
      (∀ j : Fin d,j.val+1=d → o j=guard D C s)

/-- All positions of this particular shell fan are original owners, even
when there is a nonowner attachment at a different shell vertex. -/
theorem increasing_fan_of_labels (hR : R≤comparisonRadius) (hb : D.B=14)
    (C : CentralGeometry D) (s : Fin C.rim.size)
    (o : Fin ((star D C s).length-2) → Fin D.B)
    (label : ∀ j,D.boundary.owner (o j)=(star D C s).vertex (midIndex D C s j)) :
    OrderedFan D C s o := by
  let P := star D C s
  let d := P.length-2
  have ends := end_supports D C s
  obtain ⟨b,win⟩ := all_neighbors_window D hR hb (C.rim.vertex s)
  have positions (j : Fin d) : forward b (o j)≤3 := by
    apply win
    rw [label]
    exact adjacent_original D.normalizedCover (adjacent_star D C s (midIndex D C s j) (by dsimp [midIndex]; omega))
  have adjacent (j k : Fin d) (eq : j.val+1=k.val) :
      D.boundary.next (o j)=o k ∨ (D.boundary.next (D.boundary.next (o j))=o k ∧ Ear D (o j)) := by
    let l : Fin (P.length-1) := ⟨j.val+1,by have h:=k.isLt; dsimp [d] at h; omega⟩
    apply star_step D hR hb C s l
    · exact (label j).symm
    · have kEq : (⟨l.val+1,by have := l.isLt; omega⟩:Fin P.length)=midIndex D C s k :=
        Fin.ext (by change j.val+1+1=k.val+1; omega)
      rw [kEq]; exact (label k).symm
  have asc (i k : Fin d) (h : i.val≤k.val) : forward b (o i) ≤ forward b (o k) := by
    have walk (t : ℕ) (tlt : i.val+t<d) : forward b (o i)≤forward b (o ⟨i.val+t,tlt⟩) := by
      induction t with
      | zero => exact le_rfl
      | succ u ih =>
        let a : Fin d := ⟨i.val+u,by omega⟩
        let z : Fin d := ⟨i.val+(u+1),tlt⟩
        have adj := adjacent a z (by dsimp [a,z]; omega)
        have near := lift_next D hb (positions a) (positions z) (adj.imp id And.left)
        exact (ih (by omega)).trans near.1.le
    have kl := k.isLt
    have e : (⟨i.val+(k.val-i.val),by omega⟩:Fin d)=k := Fin.ext (by change i.val+(k.val-i.val)=k.val; omega)
    rw [←e]
    exact walk _ _
  have mono : StrictMono (fun j : Fin d => forward b (o j)) := by
    intro i k ord
    have hv : i.val<k.val := ord
    let a : Fin d := ⟨i.val+1,by have hk := k.isLt; omega⟩
    have adj := adjacent i a rfl
    exact (lift_next D hb (positions i) (positions a) (adj.imp id And.left)).1.trans_le
      (asc a k (by change i.val+1≤k.val; omega))
  refine ⟨b,positions,mono,adjacent,?_,?_⟩
  · intro j hj
    apply D.owner_injective
    rw [label,guard_label,←ends.2.1]
    exact congrArg P.vertex (Fin.ext (by change j.val+1=1; omega))
  · intro j hj
    apply D.owner_injective
    rw [label,guard_label,←ends.2.2]
    exact congrArg P.vertex (Fin.ext (by change j.val+1=P.length-2; exact hj))

theorem increasing_fan (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (s : Fin C.rim.size) (h₀ : (outerNonowners C).card=0) :
    OrderedFan D C s (ownerAt D C s h₀) :=
  increasing_fan_of_labels D hR hb C s _ (ownerAt_label D C s h₀)

theorem span_le_of_ordered (hb : D.B=14) (C : CentralGeometry D) (s : Fin C.rim.size)
    {o : Fin ((star D C s).length-2) → Fin D.B} (ordered : OrderedFan D C s o) :
    span D C s≤3 := by
  let d := (star D C s).length-2
  have dl : 0<d := by have h := (end_supports D C s).1; dsimp [d]; omega
  let a : Fin d := ⟨0,dl⟩
  let z : Fin d := ⟨d-1,by omega⟩
  obtain ⟨b,win,mono,_,ha,hz⟩ := ordered
  dsimp only [span]
  rw [←ha a rfl,←hz z (by change d-1+1=d; omega)]
  rw [lift_difference D hb (win a) (win z) (mono.monotone (by change 0≤_; omega))]
  exact (Nat.sub_le _ _).trans (win z)

theorem regular_span (hb : D.B=14) (C : CentralGeometry D) (s : Fin C.rim.size)
    {o : Fin ((star D C s).length-2) → Fin D.B} (ordered : OrderedFan D C s o)
    (no : ∀ t,¬Ear D t) : span D C s=(star D C s).length-3 := by
  let P := star D C s
  let d := P.length-2
  have long := (end_supports D C s).1
  have dl : 0<d := by dsimp [d,P]; omega
  let a : Fin d := ⟨0,dl⟩
  let z : Fin d := ⟨d-1,by omega⟩
  obtain ⟨b,win,mono,steps,start,finish⟩ := ordered
  have walk (n : ℕ) (small : n<d) : forward b (o ⟨n,small⟩)=forward b (o a)+n := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      let i : Fin d := ⟨n,by omega⟩
      let j : Fin d := ⟨n+1,small⟩
      have next := (steps i j rfl).resolve_right (fun h=>no _ h.2)
      have eq := lift_unit D hb (win i) (win j) next
      exact eq.trans (by change forward b (o ⟨n,_⟩)+1=_; rw [ih]; omega)
  change forward (guard D C (previous C.rim s)) (guard D C s)=P.length-3
  rw [←start a rfl,←finish z (by change d-1+1=d; omega)]
  have eq := walk (d-1) (by omega)
  change forward b (o z)=forward b (o a)+(d-1) at eq
  rw [lift_difference D hb (win a) (win z) (by omega),eq]
  change forward b (o a)+(P.length-2-1)-forward b (o a)=P.length-3
  omega

theorem span_le (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (h₀ : (outerNonowners C).card=0) (s : Fin C.rim.size) : span D C s≤3 :=
  span_le_of_ordered D hb C s (increasing_fan D hR hb C s h₀)

private theorem forward_zero {B : ℕ} (u v : Fin B) (e : forward u v=0) : u=v := by
  apply Fin.ext
  have := u.isLt
  dsimp only [forward] at e
  split_ifs at e <;> omega

private theorem varying_guard (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (hk : C.rim.size=8 ∨ C.rim.size=9) : ∃ s,guard D C (previous C.rim s)≠guard D C s := by
  by_contra! all
  let z : Fin C.rim.size := ⟨0,by have := C.rim.size_ge_three; omega⟩
  have same (i : Fin C.rim.size) : guard D C i=guard D C z := by
    have fixed (j : Fin C.rim.size) : guard D C (finRotate C.rim.size j)=guard D C j := by
      have e := (all (finRotate C.rim.size j)).symm
      simpa only [previous,Equiv.symm_apply_apply] using e
    have walk (k : ℕ) : guard D C (((finRotate C.rim.size)^[k]) z)=guard D C z := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',fixed]; exact ih
    have reaches : ((finRotate C.rim.size)^[i.val]) z=i := by
      apply Fin.ext
      rw [finRotate_iterate_val]
      simp [z,Nat.mod_eq_of_lt i.isLt]
    rw [←reaches]
    exact walk _
  have sub : DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim ⊆ {guard D C z} := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_singleton.mpr (same i)
  have c := Finset.card_le_card sub
  rw [Finset.card_singleton] at c
  have low := support_count D hR hb C
  omega

/-- The advances have total fourteen. The closed physical support word
travels once around the original owner cycle, with no winding assumption:
the sum is divisible by fourteen, positive, and less than twenty-eight. -/
theorem span_sum_of_bounds (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (hk : C.rim.size=8 ∨ C.rim.size=9) (bounds : ∀ s,span D C s≤3) :
    (∑ s,span D C s)=14 := by
  let g := guard D C
  let back := previous C.rim
  let carry (s : Fin C.rim.size) : ℕ := if (g s).val<(g (back s)).val then 1 else 0
  have step (s) : span D C s + (g (back s)).val=(g s).val+14*carry s := by
    have a : (g s).val<14 := hb ▸ (g s).isLt
    have b : (g (back s)).val<14 := hb ▸ (g (back s)).isLt
    change forward (g (back s)) (g s)+_=_+14*carry s
    dsimp [forward,carry]
    simp only [hb]
    split_ifs <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun s _ => step s)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have perm : (∑ s,(g (back s)).val)=∑ s,(g s).val :=
    Equiv.sum_comp (finRotate C.rim.size).symm (fun s=>(g s).val)
  rw [perm] at sum
  obtain ⟨s,neq⟩ := varying_guard D hR hb C hk
  have sp : 0<span D C s := Nat.pos_of_ne_zero (fun e=>neq (forward_zero _ _ e))
  have lower := Finset.single_le_sum (s:=Finset.univ) (fun j _=>Nat.zero_le (span D C j)) (Finset.mem_univ s)
  have upper := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => bounds s)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
  have rimCap : C.rim.size ≤ 9 := hk.elim (fun h => by rw [h]; decide)
    (fun h => by rw [h])
  have bound : (∑ s,span D C s) ≤ 27 := upper.trans (Nat.mul_le_mul_right 3 rimCap)
  omega

theorem span_sum (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (hk : C.rim.size=8 ∨ C.rim.size=9) (h₀ : (outerNonowners C).card=0) :
    (∑ s,span D C s)=14 :=
  span_sum_of_bounds D hR hb C hk (span_le D hR hb C h₀)

/-- Each distinct guard appears at the end of a positive advance: if all
occurrences had the same predecessor, that one guard would fill the cycle. -/
theorem positive_spans (hR : R≤comparisonRadius) (hb : D.B=14) (C : CentralGeometry D)
    (hk : C.rim.size=8 ∨ C.rim.size=9) :
    (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card ≤ (Finset.univ.filter (fun s=>0<span D C s)).card := by
  let g := guard D C
  let S := Finset.univ.filter (fun s => 0<span D C s)
  have sub : DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim ⊆ S.image g := by
    intro j hj
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hj
    change g t=j at ht
    by_contra hn
    have propagate (s : Fin C.rim.size) (has : g (finRotate C.rim.size s)=j) : g s=j := by
      by_contra h
      let q := finRotate C.rim.size s
      have wrong : g (previous C.rim q)≠g q := by simpa only [q,previous,Equiv.symm_apply_apply,has] using h
      have pos : 0<span D C q := Nat.pos_of_ne_zero (fun e => wrong (forward_zero _ _ e))
      exact hn (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,has⟩)
    have same (s : Fin C.rim.size) : g s=j := by
      have prop (k : ℕ) (s : Fin C.rim.size) (h : g (((finRotate C.rim.size)^[k]) s)=j) : g s=j := by
        induction k with
        | zero => exact h
        | succ k ih =>
          rw [Function.iterate_succ_apply'] at h
          exact ih (propagate _ h)
      let k := C.rim.size-s.val+t.val
      have reach : ((finRotate C.rim.size)^[k]) s=t := by
        apply Fin.ext
        rw [finRotate_iterate_val,show s.val+k=C.rim.size+t.val by
          have := s.isLt; dsimp [k]; omega,Nat.add_mod_left,Nat.mod_eq_of_lt t.isLt]
      exact prop k s (by rw [reach]; exact ht)
    obtain ⟨s,ne⟩ := varying_guard D hR hb C hk
    exact ne ((same _).trans (same _).symm)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end
end DiskCovering.N24.Lower.B14.OwnerFan
