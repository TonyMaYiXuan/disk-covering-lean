module

public import DiskCovering.N20.Lower.Classification.NormalForms.ModelExpansion
public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage

@[expose] public section

/-! Necessary counting properties of an actual complete cap/fan model.
Guard counts come from original cumulative cap spans.  Empty runs do not
create a new outer guard, including runs across the cyclic cut. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity
open Geometry.Basic (length)

open DiskCovering.N20.Lower.Classification.CoreEnumeration
open scoped BigOperators
noncomputable section

def guardList (B : ℕ) : ℕ → FanRow → List ℕ
  | _,[] => []
  | position,fan::rest => position%B::guardList B (position+weight fan) rest

def activeGuardList (B : ℕ) : ℕ → FanRow → List ℕ
  | _,[] => []
  | position,fan::rest =>
      if fan.isEmpty then activeGuardList B (position+weight fan) rest
      else position%B::activeGuardList B (position+weight fan) rest

theorem guards_le_length (fans : FanRow) : guards fans ≤ fans.length := by
  induction fans with
  | nil => simp [guards]
  | cons fan rest ih =>
    cases fan with
    | nil => simpa [guards] using Nat.le_trans ih (Nat.le_succ rest.length)
    | cons cap tail => simpa [guards] using Nat.succ_le_succ ih

theorem weight_zero_iff (fan : Fan) : weight fan=0 ↔ fan=[] := by
  cases fan with
  | nil => simp [weight]
  | cons cap rest => simp [weight]

theorem activeGuardList_length (B position : ℕ) (fans : FanRow) :
    (activeGuardList B position fans).length=guards fans := by
  induction fans generalizing position with
  | nil => simp [activeGuardList,guards]
  | cons fan rest ih =>
    cases fan <;> simp [activeGuardList,guards,ih]

theorem guardList_mem (B position : ℕ) (fans : FanRow) (i : Fin fans.length) :
    (position+rowStart fans i.val)%B ∈ guardList B position fans := by
  induction fans generalizing position with
  | nil => exact Fin.elim0 i
  | cons fan rest ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change (position + rowStart (fan::rest) 0) % B ∈ guardList B position (fan::rest)
      simp [guardList]
    · change (position + rowStart (fan::rest) (i.val+1)) % B ∈
        position%B :: guardList B (position+weight fan) rest
      rw [rowStart_cons_succ,← Nat.add_assoc]
      exact List.mem_cons_of_mem _ (ih (position+weight fan) i)

/-- A run with no cap has the same guard as the next run. Induction
continues through all consecutive empty runs and retains the final
endpoint only when the remainder of the row is empty. -/
theorem guardList_mem_active_or_end (B position : ℕ) (fans : FanRow)
    (v : ℕ) (hv : v ∈ guardList B position fans) :
    v ∈ activeGuardList B position fans ∨ v=(position+rowWeight fans)%B := by
  induction fans generalizing position with
  | nil => simp [guardList] at hv
  | cons fan rest ih =>
    rcases List.mem_cons.mp hv with hhead | htail
    · subst v
      cases fan with
      | nil =>
        by_cases hr : rest=[]
        · right
          simp_all [rowWeight,weight]
        · have hm : position%B ∈ guardList B position rest := by
            cases rest with
            | nil => exact False.elim (hr rfl)
            | cons f fs => simp [guardList]
          have h := ih position hm
          simpa [activeGuardList,rowWeight,weight] using h
      | cons cap tail =>
        left
        simp [activeGuardList]
    · have h := ih (position+weight fan) htail
      rcases h with h | h
      · left
        cases fan <;> simp_all [activeGuardList]
      · right
        simpa only [rowWeight,List.map_cons,List.sum_cons,Nat.add_assoc] using h

theorem first_active_guard (B position : ℕ) (fans : FanRow)
    (hweight : 0 < rowWeight fans) : position%B ∈ activeGuardList B position fans := by
  induction fans generalizing position with
  | nil => simp [rowWeight] at hweight
  | cons fan rest ih =>
    cases fan with
    | nil =>
      have htail : 0 < rowWeight rest := by simpa [rowWeight,weight] using hweight
      simpa [activeGuardList,weight] using ih position htail
    | cons cap tail => simp [activeGuardList]

theorem guardList_mem_active (B : ℕ) (hB : 0 < B) (position : ℕ) (fans : FanRow)
    (hfull : rowWeight fans=B) (v : ℕ) (hv : v ∈ guardList B position fans) :
    v ∈ activeGuardList B position fans := by
  rcases guardList_mem_active_or_end B position fans v hv with h | h
  · exact h
  · have he : v=position%B := by simpa only [hfull,Nat.add_mod_right] using h
    rw [he]
    exact first_active_guard B position fans (by omega)

def guardValues (B : ℕ) (fans : FanRow) : Finset ℕ :=
  Finset.univ.image (fun i : Fin fans.length => rowStart fans i.val%B)

theorem guardValues_card_le (B : ℕ) (hB : 0 < B) (fans : FanRow)
    (hfull : rowWeight fans=B) : (guardValues B fans).card ≤ guards fans := by
  classical
  have hsub : guardValues B fans ⊆ (activeGuardList B 0 fans).toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    apply List.mem_toFinset.mpr
    apply guardList_mem_active B hB 0 fans hfull
    simpa only [zero_add] using guardList_mem B 0 fans i
  have hc := Finset.card_le_card hsub
  have hl : (activeGuardList B 0 fans).toFinset.card ≤
      (activeGuardList B 0 fans).length := by apply List.toFinset_card_le
  rw [activeGuardList_length] at hl
  exact hc.trans hl

/-- A family of genuine guard owners can be relabelled by any injective
outer numbering. It cannot have more distinct owners than nonempty fans. -/
theorem guard_image_card_le {α : Type*} [Fintype α]
    (B : ℕ) (hB : 0 < B) (fans : FanRow) (hfull : rowWeight fans=B)
    (g : α → Fin B)
    (hguard : ∀ a,(g a).val ∈ guardValues B fans) :
    (Finset.univ.image g).card ≤ guards fans := by
  classical
  have hsub : (Finset.univ.image g).image Fin.val ⊆ guardValues B fans := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact hguard a
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _
    (show Function.Injective (Fin.val : Fin B → ℕ) from fun _ _ h => Fin.ext h)] at hc
  exact hc.trans (guardValues_card_le B hB fans hfull)

theorem all_fans_nonempty_of_guard_count (fans : FanRow)
    (hcount : fans.length ≤ guards fans) : ∀ fan ∈ fans,fan ≠ [] := by
  induction fans with
  | nil => simp
  | cons fan rest ih =>
    have hne : fan ≠ [] := by
      intro he
      subst fan
      have hg := guards_le_length rest
      have hcount' : rest.length+1 ≤ guards rest := by simpa [guards] using hcount
      omega
    have htail : rest.length ≤ guards rest := by
      cases fan with
      | nil => exact False.elim (hne rfl)
      | cons cap tail => simpa [guards] using hcount
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hne
    · exact ih htail f hf

end
end DiskCovering.N20.Lower.Classification.NormalForms.ModelNecessity
