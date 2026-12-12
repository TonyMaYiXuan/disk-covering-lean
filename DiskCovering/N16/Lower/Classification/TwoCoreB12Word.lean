module

public import DiskCovering.N16.Lower.Classification.TwoCoreSharedEars
public import DiskCovering.N16.Lower.Classification.TwoCoreOuterEars
public import DiskCovering.N16.Lower.Classification.TwoCoreActiveWord
public import DiskCovering.N16.Lower.Classification.InnerFanFiniteBridge
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! The B12 outer word uses original BBI rows after skipping the sole ear
tip. The active edge across the ear uses the actual base-side BBI row. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

def activeAfterEar {B : ℕ} (ear : Fin B) (i : Fin 11) : Fin B :=
  (finRotate B)^[if i.val = 0 then 0 else i.val+1] ear

theorem activeAfterEar_specs {B : ℕ} (hB : B = 12) (ear : Fin B) :
    Function.Injective (activeAfterEar ear) ∧
    (∀ x : Fin B, x ≠ finRotate B ear ↔ ∃ i : Fin 11, activeAfterEar ear i = x) ∧
    (∀ i : Fin 11, if i.val = 0 then
      activeAfterEar ear i = ear ∧
        activeAfterEar ear (finRotate 11 i) = (finRotate B)^[2] ear
      else activeAfterEar ear (finRotate 11 i) = finRotate B (activeAfterEar ear i) ∧
        activeAfterEar ear i ≠ ear ∧ activeAfterEar ear i ≠ finRotate B ear) := by
  subst B
  have h : ∀ ear : Fin 12,
      (∀ i j, activeAfterEar ear i = activeAfterEar ear j → i = j) ∧
      (∀ x : Fin 12, x ≠ finRotate 12 ear ↔ ∃ i : Fin 11, activeAfterEar ear i = x) ∧
      (∀ i : Fin 11, if i.val = 0 then
        activeAfterEar ear i = ear ∧
          activeAfterEar ear (finRotate 11 i) = (finRotate 12)^[2] ear
        else activeAfterEar ear (finRotate 11 i) = finRotate 12 (activeAfterEar ear i) ∧
          activeAfterEar ear i ≠ ear ∧ activeAfterEar ear i ≠ finRotate 12 ear) := by
    decide +kernel
  exact h ear

theorem twoCore_B12_single_ear_word (ρ : ℝ) (s : TwoCoreInput ρ)
    (hB : s.B = 12) (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Fin s.B)
    (hear : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s ear 0)
      (twoCoreOwnerAfter ρ s ear 2)) :
    ∃ (word : Fin 11 → Fin 4) (row : Fin 11 → Fin s.faces.length),
      ∀ i, faceVertices (s.faces.get (row i)) =
        {(activeAfterEar ear i).val,(activeAfterEar ear (finRotate 11 i)).val,
          (twoCoreInnerSite ρ s 4 hn (word i)).val} := by
  classical
  have hlocal (i : Fin 11) :
      ∃ (h : Fin s.faces.length) (k : Fin 4), faceVertices (s.faces.get h) =
        {(activeAfterEar ear i).val,(activeAfterEar ear (finRotate 11 i)).val,
          (twoCoreInnerSite ρ s 4 hn k).val} := by
    have hstep := (activeAfterEar_specs hB ear).2.2 i
    have hxrow : ∃ (h : Fin s.faces.length) (x : Fin 16), s.B ≤ x.val ∧
        faceVertices (s.faces.get h) =
          {(activeAfterEar ear i).val,(activeAfterEar ear (finRotate 11 i)).val,x.val} := by
      by_cases hi : i.val = 0
      · rw [ite_eq_left hi] at hstep
        obtain ⟨h,⟨x,hx,hrow⟩,_⟩ := twoCore_ear_base_actual_BBI ρ s
          (twoCore_no_three_step_chord ρ s) ear hear
        refine ⟨h,x,hx,?_⟩
        rw [hstep.1,hstep.2]
        simpa [twoCoreOwnerAfter,twoCoreBoundaryOwner] using hrow
      · rw [ite_eq_right hi] at hstep
        let a := activeAfterEar ear i
        have hclear (j : Fin s.B) (hj : j = a ∨ finRotate s.B j = a)
            (hc : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s j 0)
              (twoCoreOwnerAfter ρ s j 2)) : False := by
          have he := c.four_outer_ear_unique hB j ear hc hear
          subst j
          rcases hj with he | he
          · exact hstep.2.1 he.symm
          · exact hstep.2.2 he.symm
        obtain ⟨h,⟨x,hx,hrow⟩,_⟩ := twoCore_non_ear_boundary_actual_BBI ρ s
          (twoCore_no_three_step_chord ρ s) a hclear
        refine ⟨h,x,hx,?_⟩
        rw [hstep.1]
        simpa [a,twoCoreOwnerAfter,twoCoreBoundaryOwner] using hrow
    obtain ⟨h,x,hx,hrow⟩ := hxrow
    have hinner : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers x q := by
      intro howner
      have hh := (s.boundary_owners x).mp howner
      omega
    obtain ⟨k,hk⟩ := twoCoreInnerSite_covers ρ s 4 hn x hinner
    exact ⟨h,k,by simpa [hk] using hrow⟩
  choose row word hrow using hlocal
  exact ⟨word,row,hrow⟩

abbrev b12ActiveCount : Option (Fin 12) → ℕ
  | none => 12
  | some _ => 11

def b12Active (ear : Option (Fin 12)) : Fin (b12ActiveCount ear) → Fin 12 :=
  match ear with
  | none => id
  | some e => activeAfterEar e

def b12OuterEar (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) : Prop :=
  (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
    (twoCoreOwnerAfter ρ s i 2)

def b12EarSpec (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12) :
    Option (Fin 12) → Prop
  | none => ∀ j : Fin s.B, ¬ b12OuterEar ρ s j
  | some j => b12OuterEar ρ s (Fin.cast hB.symm j)

theorem b12EarSpec_exists (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12) :
    ∃ ear, b12EarSpec ρ s hB ear := by
  by_cases h : ∃ j : Fin s.B, b12OuterEar ρ s j
  · obtain ⟨j,hj⟩ := h
    exact ⟨some (Fin.cast hB j),by simpa [b12EarSpec] using hj⟩
  · exact ⟨none,fun j hj => h ⟨j,hj⟩⟩

theorem b12Active_injective (ear : Option (Fin 12)) :
    Function.Injective (b12Active ear) := by
  cases ear with
  | none => exact Function.injective_id
  | some j => exact (activeAfterEar_specs rfl j).1

private theorem b12_cast_activeAfterEar {B : ℕ} (hB : B = 12)
    (j : Fin 12) (i : Fin 11) :
    Fin.cast hB.symm (activeAfterEar j i) = activeAfterEar (Fin.cast hB.symm j) i := by
  subst B
  rfl

/-- The active boundary is made of actual BBI rows, including the unique
base-side row when the ear is present. -/
theorem twoCore_B12_active_rows (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear) :
    let m := b12ActiveCount ear
    let active := fun i : Fin m => Fin.cast hB.symm (b12Active ear i)
    ∃ (word : Fin m → Fin 4) (row : Fin m → Fin s.faces.length),
      ∀ i, faceVertices (s.faces.get (row i)) =
        {(active i).val,(active (finRotate m i)).val,
          (twoCoreInnerSite ρ s 4 hn (word i)).val} := by
  classical
  cases ear with
  | some j =>
    obtain ⟨word,row,hs⟩ := twoCore_B12_single_ear_word ρ s hB hn c
      (Fin.cast hB.symm j) hear
    refine ⟨word,row,fun i => ?_⟩
    change Fin 11 at i
    change faceVertices (s.faces.get (row i)) =
      {(Fin.cast hB.symm (activeAfterEar j i)).val,
        (Fin.cast hB.symm (activeAfterEar j (finRotate 11 i))).val,
        (twoCoreInnerSite ρ s 4 hn (word i)).val}
    rw [b12_cast_activeAfterEar hB j i,b12_cast_activeAfterEar hB j (finRotate 11 i)]
    exact hs i
  | none =>
    change ∃ (word : Fin 12 → Fin 4) (row : Fin 12 → Fin s.faces.length),
      ∀ i, faceVertices (s.faces.get (row i)) =
        {i.val,(finRotate 12 i).val,(twoCoreInnerSite ρ s 4 hn (word i)).val}
    have hlocal (i : Fin 12) : ∃ (h : Fin s.faces.length) (k : Fin 4),
        faceVertices (s.faces.get h) =
          {i.val,(finRotate 12 i).val,(twoCoreInnerSite ρ s 4 hn k).val} := by
      let a := Fin.cast hB.symm i
      obtain ⟨h,⟨x,hx,hrow⟩,_⟩ := twoCore_non_ear_boundary_actual_BBI ρ s
        (twoCore_no_three_step_chord ρ s) a (fun j _ => hear j)
      have hinner : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers x q := by
        intro howner
        have hh := (s.boundary_owners x).mp howner
        omega
      obtain ⟨k,hk⟩ := twoCoreInnerSite_covers ρ s 4 hn x hinner
      refine ⟨h,k,?_⟩
      simpa only [hk,twoCoreOwnerAfter,twoCoreBoundaryOwner,Function.iterate_zero,
        Function.iterate_one,id_eq,Fin.val_cast,finRotate_val,hB,a] using hrow
    choose row word hr using hlocal
    exact ⟨word,row,hr⟩

theorem twoCore_B12_active_guards (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear) (k : Fin 4) :
    ∃ j, Fin.cast hB.symm (b12Active ear j) = c.guardIndex k := by
  cases ear with
  | none =>
    exact ⟨Fin.cast hB (c.guardIndex k),Fin.ext rfl⟩
  | some e =>
    have he := c.guard_not_ear_middle (Fin.cast hB.symm e) hear k
    have he' : Fin.cast hB (c.guardIndex k) ≠ finRotate 12 e := by
      intro heq
      apply he
      apply Fin.ext
      change (c.guardIndex k).val = (finRotate s.B (Fin.cast hB.symm e)).val
      have hh := congrArg Fin.val heq
      simpa only [Fin.val_cast,finRotate_val,hB] using hh
    obtain ⟨j,hj⟩ := ((activeAfterEar_specs rfl e).2.1 _).mp he'
    exact ⟨j,by simp [b12Active,hj]⟩

/-- The inner reflection fixes the pivot at 0. -/
def b12CoreLabel (rev : Bool) (j : Fin 4) : Fin 4 :=
  if rev then ⟨(4-j.val)%4,by omega⟩ else j

def b12CoreEdge (rev : Bool) (j : Fin 4) : Fin 4 :=
  if rev then b12CoreLabel rev (finRotate 4 j) else j

theorem b12CoreLabel_involutive (rev : Bool) :
    Function.Involutive (b12CoreLabel rev) := by
  unfold Function.Involutive
  cases rev <;> decide +kernel

theorem b12CoreEdge_ends (rev : Bool) (j : Fin 4) :
    s(b12CoreEdge rev j,next (b12CoreEdge rev j)) =
      s(b12CoreLabel rev j,b12CoreLabel rev (finRotate 4 j)) := by
  cases rev <;> revert j <;> decide +kernel

private theorem b12_ring_edge_injective :
    Function.Injective (fun j : Fin 4 => s(j,next j)) := by
  decide +kernel

private theorem b12_next_rotate {n : ℕ} (i : Fin n) :
    next i = finRotate n i := by
  exact Fin.ext ((finRotate_val i).symm)

private theorem b12CoreStep (rev : Bool) (x y : Fin 4) :
    (if rev then x = finRotate 4 y else y = finRotate 4 x) →
    b12CoreLabel rev y = finRotate 4 (b12CoreLabel rev x) := by
  cases rev <;> revert x y <;> decide +kernel

/-- The active BBI word traverses each supported inner edge once. After
possibly reflecting inner labels, cut at the change from 3 to 0. -/
theorem twoCore_B12_ordered_word (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear)
    (word : Fin (b12ActiveCount ear) → Fin 4)
    (row : Fin (b12ActiveCount ear) → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(b12Active ear i).val,(b12Active ear (finRotate (b12ActiveCount ear) i)).val,
        (twoCoreInnerSite ρ s 4 hn (word i)).val}) :
    let m := b12ActiveCount ear
    ∃ (rev : Bool) (first : Fin m),
      let index := fun i : Fin m => (finRotate m)^[i.val] first
      let ordered := fun i : Fin m => b12CoreLabel rev (word (index i))
      Monotone ordered ∧ Function.Surjective ordered ∧
      ∀ i j : Fin m, index j = finRotate m (index i) →
        ∀ k : Fin 4, ordered i = k → ordered j = finRotate 4 k →
          c.guardIndex (b12CoreEdge rev k) = Fin.cast hB.symm (b12Active ear (index j)) := by
  classical
  let m := b12ActiveCount ear
  let rot := finRotate m
  let active := fun i : Fin m => Fin.cast hB.symm (b12Active ear i)
  have ha : Function.Injective active := (Fin.cast_injective _).comp (b12Active_injective ear)
  have hnonloop : ∀ i : Fin m, i ≠ rot i ∧ i ≠ rot (rot i) := by
    cases ear with
    | none =>
      change ∀ i : Fin 12, i ≠ finRotate 12 i ∧ i ≠ finRotate 12 (finRotate 12 i)
      decide +kernel
    | some _ =>
      change ∀ i : Fin 11, i ≠ finRotate 11 i ∧ i ≠ finRotate 11 (finRotate 11 i)
      decide +kernel
  have hchange (i : Fin m) (h : word i ≠ word (rot i)) :
      ∃ k : Fin 4, c.guardIndex k = active (rot i) ∧
        s(word i,word (rot i)) = s(k,next k) := by
    obtain ⟨k,hg,hs⟩ := c.active_word_change (active (rot i)) (word i) (word (rot i)) h
      (row i) (row (rot i))
      (by rw [hrow i]; simp [active,rot])
      (by rw [hrow (rot i)]; simp [active,rot])
      (by rw [hrow i]; simp)
      (by rw [hrow (rot i)]; simp)
    exact ⟨k,hg,Sym2.eq_iff.mpr (hs.imp id And.comm.mp)⟩
  have hcov (k : Fin 4) : ∃ i, s(word i,word (rot i)) = s(k,next k) := by
    obtain ⟨j,hj⟩ := twoCore_B12_active_guards ρ s hB hn c ear hear k
    let i := rot.symm j
    have he : rot i = j := rot.apply_symm_apply j
    have hg : active (rot i) = c.guardIndex k := by rw [he]; exact hj
    have hw : word i ≠ word (rot i) :=
      c.active_guard_changes_word k (active i) (active (rot (rot i)))
        (ha.ne (hnonloop i).2) ((ha.ne (hnonloop i).1).trans_eq hg)
        (by rw [←hg]; exact ha.ne (hnonloop (rot i)).1.symm)
        (word i) (word (rot i)) (row i) (row (rot i))
        (by rw [←hg]; exact hrow i) (by rw [←hg]; exact hrow (rot i))
    obtain ⟨e,he',hs⟩ := hchange i hw
    exact ⟨i,by rw [← c.guardIndex_injective (he'.trans hg)]; exact hs⟩
  have horient := cyclic_word_ring_orientation (n := 4) (m := m) (by omega) word
    (fun i => by
      by_cases h : word i = word (rot i)
      · exact Or.inl h
      · obtain ⟨k,_,hs⟩ := hchange i h
        rw [b12_next_rotate] at hs
        rcases Sym2.eq_iff.mp hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact Or.inr (Or.inl (by rw [hx]; exact hy))
        · exact Or.inr (Or.inr (by rw [hy]; exact hx)))
    (fun i j hi hj h => by
      obtain ⟨a,ha',hea⟩ := hchange i hi
      obtain ⟨b,hb',heb⟩ := hchange j hj
      have he := b12_ring_edge_injective (hea.symm.trans (h.trans heb))
      rw [he] at ha'
      exact rot.injective (ha (ha'.symm.trans hb')))
    (fun k => by simpa only [b12_next_rotate] using hcov k)
  obtain ⟨rev, hdir⟩ : ∃ rev : Bool, ∀ i,
      word i = word (rot i) ∨
      (if rev then word i = finRotate 4 (word (rot i))
        else word (rot i) = finRotate 4 (word i)) := by
    rcases horient with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let normalized := b12CoreLabel rev ∘ word
  have hforward (i : Fin m) : normalized i = normalized (rot i) ∨
      normalized (rot i) = finRotate 4 (normalized i) :=
    (hdir i).imp (congrArg (b12CoreLabel rev)) (b12CoreStep rev _ _)
  have hne4 : ∀ k : Fin 4, k ≠ finRotate 4 k := by decide +kernel
  have htrans (i : Fin m) (k : Fin 4) (h₀ : normalized i = k)
      (h₁ : normalized (rot i) = finRotate 4 k) :
      c.guardIndex (b12CoreEdge rev k) = active (rot i) := by
    have hne : word i ≠ word (rot i) := by
      intro he
      exact hne4 k (h₀.symm.trans ((congrArg (b12CoreLabel rev) he).trans h₁))
    obtain ⟨e,hg,he⟩ := hchange i hne
    have hx : word i = b12CoreLabel rev k :=
      (b12CoreLabel_involutive rev _).symm.trans (congrArg (b12CoreLabel rev) h₀)
    have hy : word (rot i) = b12CoreLabel rev (finRotate 4 k) :=
      (b12CoreLabel_involutive rev _).symm.trans (congrArg (b12CoreLabel rev) h₁)
    rw [hx,hy,← b12CoreEdge_ends] at he
    simpa only [b12_ring_edge_injective he] using hg
  obtain ⟨start,hstart⟩ := twoCore_B12_active_guards ρ s hB hn c ear hear
    (b12CoreEdge rev 3)
  let cut := rot.symm start
  have hcut (i : Fin m) (h₀ : (normalized i).val+1 = 4)
      (h₁ : (normalized (rot i)).val = 0) : i = cut := by
    have hi : normalized i = 3 := Fin.ext (by change (normalized i).val = 3; omega)
    have hj : normalized (rot i) = finRotate 4 3 := Fin.ext h₁
    apply rot.injective
    apply ha
    rw [show rot cut = start from rot.apply_symm_apply start]
    exact (htrans i 3 hi hj).symm.trans hstart.symm
  refine ⟨rev,rot cut,(cyclic_word_cut_forward normalized hforward cut hcut).1,?_,?_⟩
  · intro k
    obtain ⟨i,hi⟩ := hcov (b12CoreEdge rev k)
    have hs := congrArg (Sym2.map (b12CoreLabel rev)) (hi.trans (b12CoreEdge_ends rev k))
    have hinv (j : Fin 4) : b12CoreLabel rev (b12CoreLabel rev j) = j :=
      b12CoreLabel_involutive rev j
    have hpair : s(normalized i,normalized (rot i)) = s(k,finRotate 4 k) := by
      simpa only [normalized,Function.comp_apply,Sym2.map_mk,hinv] using hs
    obtain ⟨j,hj⟩ : ∃ j : Fin m, normalized j = k := by
      rcases Sym2.eq_iff.mp hpair with ⟨h,_⟩ | ⟨_,h⟩
      · exact ⟨i,h⟩
      · exact ⟨rot i,h⟩
    refine ⟨(finCycle (rot cut)).symm j,?_⟩
    change normalized ((rot : Fin m → Fin m)^[(↑((finCycle (rot cut)).symm j) : ℕ)] (rot cut)) = k
    rw [show rot = finRotate m by rfl,← finCycle_eq_cycle_iteration,Equiv.apply_symm_apply,hj]
  · intro i j hj k h₀ h₁
    let index (k : Fin m) := (rot : Fin m → Fin m)^[k.val] (rot cut)
    change index j = rot (index i) at hj
    change normalized (index j) = finRotate 4 k at h₁
    change c.guardIndex (b12CoreEdge rev k) = active (index j)
    rw [hj] at h₁ ⊢
    exact htrans _ k h₀ h₁

end
end DiskCovering.N16.Lower.Classification
