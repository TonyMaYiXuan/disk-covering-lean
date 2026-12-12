module

public import DiskCovering.N27.Lower.B16.K8.Area.Book
meta import DiskCovering.N27.Lower.B16.K8.Area.Book
public import DiskCovering.N27.Lower.B16.K8.Area.Shapes
meta import DiskCovering.N27.Lower.B16.K8.Area.Shapes
public import DiskCovering.N27.Lower.Residual.PhaseSupportDomain
meta import DiskCovering.N27.Lower.Residual.PhaseSupportDomain

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual Elimination.Residual.B16EightRelabel DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.SupportWordEncoding
open scoped BigOperators

def headGate (a b : Fin 5) : Bool :=
  (compositions 4 6 (16-a.val-b.val)).all (fun t => acceptedWord choices shapes.val (a.val::b.val::t))

private theorem heads : ∀ a b : Fin 5, headGate a b=true := by native_decide

private theorem covered (w : List Nat) (hk : w.length=8) (hs : w.sum=16)
    (cap : ∀ x ∈ w, x≤4) (hn : necessary w=true) :
    ∃ c : Choice, c.test shapes.val (supportOf w)=true := by
  cases w with
  | nil => simp at hk
  | cons a w =>
    cases w with
    | nil => simp at hk
    | cons b t =>
      have ha := cap a (by simp)
      have hb := cap b (by simp)
      have hm := compositions_complete 4 t (fun x hx => cap x (by simp [hx]))
      simp only [List.length_cons,List.sum_cons] at hk hs
      have ht : t.length=6 := by omega
      have ht' : t.sum=16-a-b := by omega
      rw [ht,ht'] at hm
      exact accepted_choice choices shapes.val _ hn
        (List.all_eq_true.mp (heads ⟨a,by omega⟩ ⟨b,by omega⟩) _ hm)

private theorem count_bound : ∀ a m : Fin 9,
    Residual.PhaseSupportDomain.CountBudget 16 8 a.val m.val → 8≤a.val := by native_decide

private theorem apply_count_bound (a m : Nat) (h : Residual.PhaseSupportDomain.CountBudget 16 8 a m) :
    8 ≤ a := by
  have hs : a + m ≤ 8 := h.1
  exact count_bound ⟨a, by omega⟩ ⟨m, by omega⟩ h

private theorem cast_owner {n : Nat} (h : n=16) (base v : Fin n) (r : Bool) :
    Fin.cast h (ownerMap base r v) = ownerMap (Fin.cast h base) r (Fin.cast h v) := by
  subst n
  rfl

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=16) (hk : C.interfaceShell.card=8)

private theorem actual_word :
    ∃ (w : List Nat) (d : Elimination.Residual.B16EightRelabel.Data), w.length=8 ∧ w.sum=16 ∧ (∀ x ∈ w, x≤4) ∧
      necessary w=true ∧ Relabels d (supportOf w) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  let D := C.actualBoundary
  have hsize : D.size=8 := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellCount C hk
  have hc : C.ownerCycle.count=16 := DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerCount C hB
  let _ : NeZero D.size := ⟨by omega⟩
  obtain ⟨L⟩ := actual_support_lift C D C.all_deep_in_block
  let w := List.ofFn L.increment
  let u := DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk
  let d : Elimination.Residual.B16EightRelabel.Data := ⟨L.reverse,Fin.cast hc (C.supportCycleIndex D 0),false,0⟩
  have hcap (i : Fin D.size) : L.increment i≤4 := by
    simpa only [hc] using DiskCovering.N27.Lower.Classification.SupportWordBounds.single_step C D (Or.inl hc) L i
  have hpair (i : Fin D.size) : L.increment i+L.increment (finRotate D.size i)≤6 := by
    simpa only [hc] using DiskCovering.N27.Lower.Classification.SupportWordBounds.adjacent_steps C D (Or.inl hc) L i
  have he (i : Fin 8) : edge d i=i := by
    apply Fin.ext
    simp [edge,shell,d,Nat.mod_eq_of_lt i.isLt]
  have bind (i : Fin 8) : u i=owner d (supportOf w i) := by
    let j := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk i
    have h := prefix_recovers_support (by rw [hc]; decide : C.ownerCycle.count≤18) L j
    change ownerMap (C.supportCycleIndex D 0) L.reverse (wordSupport L j) =
      C.supportCycleIndex D j at h
    have hp : Fin.cast hc (wordSupport L j) = supportOf w i := by
      apply Fin.ext
      simp only [Fin.val_cast,wordSupport,Fin.val_mk,supportOf,own,w,list_prefix_ofFn]
      exact congrArg (fun n : Nat => «prefix» L.increment j.val % n) hc
    have hbind := congrArg (Fin.cast hc) h
    rw [cast_owner,hp] at hbind
    have hu : u i=Fin.cast hc (C.supportCycleIndex D j) := Fin.ext (DiskCovering.N27.Lower.Classification.BoundaryLabels.support_val C hB hk i)
    exact hu.trans hbind.symm
  have eight : 8 ≤ (DiskCovering.N27.Lower.Classification.SupportAccounting.used u).card :=
    apply_count_bound _ _ (Residual.PhaseSupportDomain.actual_count_budget C hB hk)
  have hu' : u=DiskCovering.N27.Lower.Classification.SupportAccounting.reindex (supportOf w) (Equiv.refl _) (Elimination.Residual.B16EightRelabel.ownerEquiv d) :=
    funext bind
  have count : 8≤(DiskCovering.N27.Lower.Classification.SupportAccounting.used (supportOf w)).card := by
    rw [hu',DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_used_card] at eight
    exact eight
  have step (i : Fin D.size) : w.getD i.val 0=L.increment i := by
    simp [w,List.getD]
  have pairs (i : Fin 8) : w.getD i.val 0+w.getD (nextShell i).val 0≤6 := by
    let j := DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk i
    have hj : DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk (nextShell i)=finRotate D.size j := by
      simpa only [rotate_shell] using DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv_rotate C hk i
    have h₀ : w.getD i.val 0=L.increment j := step j
    have h₁ : w.getD (nextShell i).val 0=L.increment (finRotate D.size j) := by
      rw [←hj]
      exact step (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellEquiv C hk (nextShell i))
    rw [h₀,h₁]
    exact hpair j
  have hsum : w.sum = 16 := by
    simpa only [w,List.sum_ofFn,hc] using L.increment_sum
  have hn : necessary w = true := by
    unfold necessary
    exact decide_eq_true ⟨count,pairs⟩
  have hlen : w.length = D.size := List.length_ofFn
  refine ⟨w,d,hlen.trans hsize,hsum,?_,hn,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hcap i
  · intro j
    rw [he]
    exact bind j

theorem remaining :
    ∃ i : Fin 6, ∃ r : Elimination.Residual.B16EightRelabel.Data, (0 : Nat) < i.val ∧
      Relabels r (Elimination.Residual.B16EightTargets.support i) (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hB hk) := by
  obtain ⟨w,d,hl,hs,hb,hn,hr⟩ := actual_word C hB hk
  obtain ⟨c,ok⟩ := covered w hl hs hb hn
  by_cases hc : c.id<158
  · cases hp : shapes.val[c.id]? with
    | none => simp [Choice.test,hc,hp] at ok
    | some p =>
      have mounted : Mounted p c.mount (supportOf w) := by
        simpa [Choice.test,hc,hp] using ok
      obtain ⟨hidx,heq⟩ := List.getElem?_eq_some_iff.mp hp
      have mem : p ∈ shapes.val := heq ▸ List.getElem_mem hidx
      exact False.elim (excludes_mounted C hB hk p (shapes.property p mem)
        (compose d c.mount) (mount_comp hr mounted))
  · by_cases hi : c.id-158<6
    · have leaf : 0<c.id-158 ∧ Relabels c.mount
          (Elimination.Residual.B16EightTargets.support ⟨c.id-158,hi⟩) (supportOf w) := by
        simpa [Choice.test,hc,hi] using ok
      obtain ⟨pos,m⟩ := leaf
      exact ⟨⟨c.id-158,hi⟩,compose d c.mount,pos,relabels_comp hr m⟩
    · simp [Choice.test,hc,hi] at ok

end
end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
