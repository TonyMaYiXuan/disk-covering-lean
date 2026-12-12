module

public import DiskCovering.Geometry.FiniteComplex.FiniteCircularWordCut
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Sampling the changes of a circular word

A word changes by one fixed permutation at each nonstationary position.
The j-th nonstationary position, in the original linear order, therefore
has value equal to the j-th iterate of that permutation at the initial
value.  This is the finite subsequence fact used to extract an actual
annular support word from its complete mixed-face circle.
-/
namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

open Function
open scoped Classical
noncomputable section

def rotateAt {m : ℕ} (start i : Fin m) : Fin m := (finRotate m)^[i.val] start

theorem rotateAt_fixed {m : ℕ} (start i : Fin m) :
    rotateAt start i=(finRotate m)^[start.val] i := by
  apply Fin.ext
  simp only [rotateAt,finRotate_iterate_val,Nat.add_comm]

theorem rotate_iterate_bijective (m k : ℕ) : Function.Bijective ((finRotate m)^[k]) := by
  induction k with
  | zero => exact ⟨Function.injective_id,Function.surjective_id⟩
  | succ k ih =>
      constructor
      · intro i j he
        rw [iterate_succ_apply',iterate_succ_apply'] at he
        exact ih.1 ((finRotate m).injective he)
      · intro i
        obtain ⟨j,hj⟩ := ih.2 ((finRotate m).symm i)
        exact ⟨j,by rw [iterate_succ_apply',hj,Equiv.apply_symm_apply]⟩

theorem rotateAt_bijective {m : ℕ} (start : Fin m) : Function.Bijective (rotateAt start) := by
  have he : rotateAt start=(finRotate m)^[start.val] := funext (rotateAt_fixed start)
  rw [he]
  exact rotate_iterate_bijective m start.val

theorem rotateAt_next {m : ℕ} (start i : Fin m) :
    rotateAt start (finRotate m i)=finRotate m (rotateAt start i) := by
  apply Fin.ext
  rw [rotateAt,finRotate_iterate_val,finRotate_val,finRotate_val,
    rotateAt,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod]
  congr 1

def before {m : ℕ} (S : Finset (Fin m)) (k : ℕ) : ℕ :=
  (S.filter (fun i => i.val<k)).card

@[simp] theorem before_zero {m : ℕ} (S : Finset (Fin m)) : before S 0=0 := by
  simp [before]

theorem before_succ {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    before S (i.val+1)=before S i.val+if i∈S then 1 else 0 := by
  by_cases hi : i∈S
  · have he : S.filter (fun j => j.val< i.val+1)=insert i (S.filter (fun j => j.val< i.val)) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨hj,hji⟩
        by_cases he : j=i
        · exact Or.inl he
        · have hv : j.val≠i.val := fun h => he (Fin.ext h)
          exact Or.inr ⟨hj,by omega⟩
      · rintro (rfl|⟨hj,hji⟩)
        · exact ⟨hi,by omega⟩
        · exact ⟨hj,by omega⟩
    have hn : i∉S.filter (fun j => j.val< i.val) := by simp
    simp only [before,he,Finset.card_insert_of_notMem hn,ite_eq_left hi]
  · have he : S.filter (fun j => j.val< i.val+1)=S.filter (fun j => j.val< i.val) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj,hji⟩
        have hv : j.val≠i.val := fun h => hi ((Fin.ext h) ▸ hj)
        exact ⟨hj,by omega⟩
      · rintro ⟨hj,hji⟩
        exact ⟨hj,by omega⟩
    simp only [before,he,ite_eq_right hi,add_zero]

/-- The number of selected positions before the j-th sorted position is
exactly j, including arbitrary cardinality-index transports. -/
theorem before_orderEmb {m q : ℕ} (S : Finset (Fin m)) (hq : S.card=q) (j : Fin q) :
    before S ((S.orderEmbOfFin hq j).val)=j.val := by
  let v := S.orderEmbOfFin hq
  have himage : (Finset.Iio j).image v=S.filter (fun i => i.val<(v j).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hq k,
        v.strictMono (Finset.mem_Iio.mp hk)⟩
    · intro hi
      have hS := (Finset.mem_filter.mp hi).1
      have hv := (Finset.mem_filter.mp hi).2
      have hfull : Finset.univ.image v=S := by
        dsimp [v]
        rw [Finset.image_orderEmbOfFin_univ]
      rw [← hfull] at hS
      obtain ⟨k,_hk,hki⟩ := Finset.mem_image.mp hS
      have hkj : k<j := by
        by_contra hn
        have hle := v.monotone (le_of_not_gt hn)
        rw [hki] at hle
        exact not_lt_of_ge hle hv
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Iio.mpr hkj,hki⟩
  change (S.filter (fun i => i.val<(v j).val)).card=j.val
  rw [← himage,Finset.card_image_of_injective _ v.injective,Fin.card_Iio]

def changes {m : ℕ} {A : Type*} (word : Fin m → A) : Finset (Fin m) :=
  Finset.univ.filter (fun i => word i≠word (finRotate m i))

theorem word_lift_before {m : ℕ} {A : Type*} (hm : 0<m) (word : Fin m → A)
    (step : A ≃ A)
    (hstep : ∀ i,word (finRotate m i)=word i ∨ word (finRotate m i)=step (word i))
    (i : Fin m) :
    word i=step^[before (changes word) i.val] (word ⟨0,hm⟩) := by
  let S := changes word
  have aux : ∀ k : ℕ,∀ hk : k<m,
      word ⟨k,hk⟩=step^[before S k] (word ⟨0,hm⟩) := by
    intro k
    induction k with
    | zero => intro hk; simp only [before_zero,iterate_zero_apply]
    | succ k ih =>
        intro hk
        have hk' : k<m := by omega
        let p : Fin m := ⟨k,hk'⟩
        have hnext : finRotate m p=⟨k+1,hk⟩ := by
          apply Fin.ext
          rw [finRotate_val,Nat.mod_eq_of_lt hk]
        by_cases hstay : word p=word (finRotate m p)
        · have hp : p∉S := by simp only [S,changes,Finset.mem_filter,Finset.mem_univ,true_and]; exact not_not.mpr hstay
          have hc : before S (k+1)=before S k := by
            simpa only [p,ite_eq_right hp,add_zero] using before_succ S p
          rw [hc,← hnext,← hstay]
          exact ih hk'
        · have hp : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hstay⟩
          have hc : before S (k+1)=before S k+1 := by
            simpa only [p,ite_eq_left hp] using before_succ S p
          have hs : word (finRotate m p)=step (word p) :=
            (hstep p).resolve_left (fun h => hstay h.symm)
          rw [hc,iterate_succ_apply',← hnext,hs,ih hk']
  exact aux i.val i.isLt

theorem sample_changes {m q : ℕ} {A : Type*} (hm : 0<m) (word : Fin m → A)
    (step : A ≃ A)
    (hstep : ∀ i,word (finRotate m i)=word i ∨ word (finRotate m i)=step (word i))
    (hq : (changes word).card=q) (j : Fin q) :
    word ((changes word).orderEmbOfFin hq j)=step^[j.val] (word ⟨0,hm⟩) := by
  rw [word_lift_before hm word step hstep,before_orderEmb]

end
end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
