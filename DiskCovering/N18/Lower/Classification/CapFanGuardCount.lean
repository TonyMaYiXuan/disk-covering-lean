module

public import DiskCovering.N18.Lower.Classification.NormalForms
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
Distinct guards of a cyclic cap/fan row.

Zero fans are permitted. Their starting owner is the next positive fan's
starting owner, or the starting owner across the seam. Removing these zero
advances leaves strictly increasing starts in `[0,B)`. Thus the actual
modulo-B prefix image has exactly one element for each nonempty fan.
-/

namespace DiskCovering.N18.Lower.Classification.Census.CapFanGuardCount

def prefixes (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | w::ws => start::prefixes (start+w) ws

def positiveStarts (start : ℕ) : List ℕ → List ℕ
  | [] => []
  | w::ws => if w=0 then positiveStarts start ws
      else start::positiveStarts (start+w) ws

@[simp] theorem prefixes_length (start : ℕ) (ws : List ℕ) :
    (prefixes start ws).length=ws.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [prefixes,ih]

theorem positiveStarts_bounds {start a : ℕ} {ws : List ℕ}
    (ha : a∈positiveStarts start ws) : start≤a ∧ a<start+ws.sum := by
  induction ws generalizing start with
  | nil => simp [positiveStarts] at ha
  | cons w ws ih =>
      by_cases hw : w=0
      · subst w
        simpa [positiveStarts] using ih (by simpa [positiveStarts] using ha)
      · simp only [positiveStarts,ite_eq_right hw,List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [List.sum_cons]
          constructor <;> omega
        · have h := ih ha
          simp only [List.sum_cons]
          constructor <;> omega

theorem positiveStarts_nodup (start : ℕ) (ws : List ℕ) :
    (positiveStarts start ws).Nodup := by
  induction ws generalizing start with
  | nil => simp [positiveStarts]
  | cons w ws ih =>
      by_cases hw : w=0
      · subst w
        simpa [positiveStarts] using ih start
      · rw [positiveStarts,ite_eq_right hw,List.nodup_cons]
        refine ⟨?_,ih (start+w)⟩
        intro hm
        have h := (positiveStarts_bounds hm).1
        omega

theorem first_positive_start (start : ℕ) {ws : List ℕ} (hs : 0<ws.sum) :
    start∈positiveStarts start ws := by
  induction ws generalizing start with
  | nil => simp at hs
  | cons w ws ih =>
      by_cases hw : w=0
      · subst w
        simp only [List.sum_cons,Nat.zero_add] at hs
        simpa [positiveStarts] using ih start hs
      · simp [positiveStarts,hw]

theorem positiveStarts_subset_prefixes {start a : ℕ} {ws : List ℕ}
    (ha : a∈positiveStarts start ws) : a∈prefixes start ws := by
  induction ws generalizing start with
  | nil => simp [positiveStarts] at ha
  | cons w ws ih =>
      by_cases hw : w=0
      · subst w
        have ht : a∈positiveStarts start ws := by simpa [positiveStarts] using ha
        simpa only [prefixes,Nat.add_zero] using List.mem_cons_of_mem start (ih ht)
      · simp only [positiveStarts,ite_eq_right hw,List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp [prefixes]
        · exact List.mem_cons_of_mem _ (ih ha)

/-- A prefix at a zero advance either repeats a positive start or is the
terminal prefix. The latter is exactly the cyclic seam. -/
theorem prefix_mem_positive_or_end {start a : ℕ} {ws : List ℕ}
    (ha : a∈prefixes start ws) :
    a∈positiveStarts start ws ∨ a=start+ws.sum := by
  induction ws generalizing start with
  | nil => simp [prefixes] at ha
  | cons w ws ih =>
      simp only [prefixes,List.mem_cons] at ha
      by_cases hw : w=0
      · subst w
        simp only [Nat.add_zero] at ha
        rcases ha with rfl | ha
        · by_cases hs : ws.sum=0
          · exact Or.inr (by simp [hs])
          · have hp : 0<ws.sum := Nat.pos_of_ne_zero hs
            exact Or.inl (by simpa [positiveStarts] using first_positive_start _ hp)
        · rcases ih ha with hp | he
          · exact Or.inl (by simpa [positiveStarts] using hp)
          · exact Or.inr (by simpa using he)
      · rcases ha with rfl | ha
        · exact Or.inl (by simp [positiveStarts,hw])
        · rcases ih ha with hp | he
          · exact Or.inl (by simp [positiveStarts,hw,hp])
          · exact Or.inr (by simpa [Nat.add_assoc] using he)

theorem prefixes_mod_set {B : ℕ} (hB : 0<B) (ws : List ℕ) (htotal : ws.sum=B) :
    ((prefixes 0 ws).map (fun p => p%B)).toFinset=(positiveStarts 0 ws).toFinset := by
  classical
  ext a
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases prefix_mem_positive_or_end hp with hpos | hend
    · have hpB : p<B := by
        have hb := (positiveStarts_bounds hpos).2
        simpa only [Nat.zero_add,htotal] using hb
      simpa only [Nat.mod_eq_of_lt hpB] using hpos
    · have hpEq : p=B := by simpa only [Nat.zero_add,htotal] using hend
      have hzero := first_positive_start 0 (show 0<ws.sum by omega)
      simpa only [hpEq,Nat.mod_self] using hzero
  · intro hp
    have hpB : a<B := by
      have hb := (positiveStarts_bounds hp).2
      simpa only [Nat.zero_add,htotal] using hb
    exact ⟨a,positiveStarts_subset_prefixes hp,Nat.mod_eq_of_lt hpB⟩

theorem prefixes_get (ws : List ℕ) (start : ℕ) (i : Fin ws.length) :
    (prefixes start ws).get ⟨i.val,by simp⟩=
      start+(ws.take i.val).sum := by
  induction ws generalizing start with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [prefixes]
      · simpa [prefixes,Nat.add_assoc] using ih (start+w) j

theorem prefix_image (B : ℕ) (ws : List ℕ) :
    (Finset.univ.image (fun i : Fin ws.length => (ws.take i.val).sum%B))=
      ((prefixes 0 ws).map (fun p => p%B)).toFinset := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hm := List.get_mem (prefixes 0 ws) ⟨i.val,by simp⟩
    rw [prefixes_get ws 0 i] at hm
    simp only [Nat.zero_add] at hm
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)
  · intro ha
    obtain ⟨p,hp,hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨j,hj⟩ := (List.exists_mem_iff_get (p := fun x : ℕ => x=p)).mp ⟨p,hp,rfl⟩
    let i : Fin ws.length := ⟨j.val,by simpa using j.isLt⟩
    have hindex : (⟨i.val,by simp⟩ : Fin (prefixes 0 ws).length)=j :=
      Fin.ext rfl
    have hget := prefixes_get ws 0 i
    rw [hindex,hj,Nat.zero_add] at hget
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    rw [← hget]
    exact hpa

theorem fanWeight_eq_zero_iff (fan : Fan) : fanWeight fan=0 ↔ fan=[] := by
  constructor
  · intro hw
    have hl := fan_length_le_weight fan
    have hz : fan.length=0 := by omega
    exact List.length_eq_zero_iff.mp hz
  · rintro rfl
    rfl

theorem positive_fan_starts_length (start : ℕ) (fans : Fans) :
    (positiveStarts start (fans.map fanWeight)).length=guardCount fans := by
  induction fans generalizing start with
  | nil => simp [positiveStarts,guardCount]
  | cons fan tail ih =>
      by_cases hf : fan=[]
      · subst fan
        simpa [positiveStarts,fanWeight,guardCount] using ih start
      · have hw : fanWeight fan≠0 := fun hz => hf ((fanWeight_eq_zero_iff fan).mp hz)
        have hb : fan.isEmpty=false := by cases fan <;> simp_all
        simpa [positiveStarts,hw,guardCount,hb] using
          congrArg Nat.succ (ih (start+fanWeight fan))

/-- Prefix sum of the actual original-owner advances. -/
def fanPrefix (fans : Fans) (i : ℕ) : ℕ := ((fans.map fanWeight).take i).sum

@[simp] theorem fanPrefix_zero (fans : Fans) : fanPrefix fans 0=0 := by
  simp [fanPrefix]

@[simp] theorem fanPrefix_cons_succ (fan : Fan) (fans : Fans) (i : ℕ) :
    fanPrefix (fan::fans) (i+1)=fanWeight fan+fanPrefix fans i := by
  simp [fanPrefix]

def prefixGuard (B : ℕ) (fans : Fans) (i : Fin fans.length) : ℕ :=
  fanPrefix fans i.val%B

theorem prefix_guard_set (B : ℕ) (fans : Fans) :
    (Finset.univ.image (prefixGuard B fans))=
      ((prefixes 0 (fans.map fanWeight)).map (fun p => p%B)).toFinset := by
  classical
  have hi := prefix_image B (fans.map fanWeight)
  have heq : (Finset.univ.image (prefixGuard B fans))=
      Finset.univ.image (fun i : Fin (fans.map fanWeight).length =>
        ((fans.map fanWeight).take i.val).sum%B) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr
        ⟨⟨i.val,by simp⟩,Finset.mem_univ _,hi⟩
    · intro ha
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr
        ⟨⟨i.val,by simpa using i.isLt⟩,Finset.mem_univ _,hi⟩
  exact heq.trans hi

/-- The cyclic prefix image counts physical guards correctly even when a
row has empty fans, including empty fans immediately before the seam. -/
theorem prefix_guard_card {B : ℕ} (hB : 0<B) (fans : Fans)
    (htotal : totalWeight fans=B) :
    (Finset.univ.image (prefixGuard B fans)).card=guardCount fans := by
  rw [prefix_guard_set,prefixes_mod_set hB (fans.map fanWeight) htotal,
    List.toFinset_card_of_nodup (positiveStarts_nodup 0 (fans.map fanWeight))]
  exact positive_fan_starts_length 0 fans

def prefixGuardFin {B : ℕ} (hB : 0<B) (fans : Fans) (i : Fin fans.length) : Fin B :=
  ⟨prefixGuard B fans i,Nat.mod_lt _ hB⟩

theorem prefix_guard_fin_card {B : ℕ} (hB : 0<B) (fans : Fans)
    (htotal : totalWeight fans=B) :
    (Finset.univ.image (prefixGuardFin hB fans)).card=guardCount fans := by
  classical
  have heq : (Finset.univ.image (prefixGuardFin hB fans)).image Fin.val=
      Finset.univ.image (prefixGuard B fans) := by
    rw [Finset.image_image]
    rfl
  have hcard := Finset.card_image_of_injective
    (Finset.univ.image (prefixGuardFin hB fans))
    (show Function.Injective (Fin.val : Fin B → ℕ) from fun i j h => Fin.ext h)
  rw [heq,prefix_guard_card hB fans htotal] at hcard
  exact hcard.symm

end DiskCovering.N18.Lower.Classification.Census.CapFanGuardCount
