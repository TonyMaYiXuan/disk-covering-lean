module

public import DiskCovering.N17.Lower.Geometry.FiniteFanBounds

@[expose] public section

/-! Consecutive distinct guards in a positive four-fan word are
consecutive inner edges, with a one-step fan between them.  The result
is a finite-order fact about arbitrary natural fan lengths; it does not
require a geometric bound on the number of outer vertices.
-/

namespace DiskCovering.N17.Lower.Geometry.FiniteAnnularWord
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord (OrderedWord)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open scoped BigOperators

namespace FourFan

def guard (f : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![f 0,f 0+f 1,f 0+f 1+f 2,0]

theorem guard_next {M : ℕ} (f : Fin 4 → ℕ)
    (hpos : ∀ j,0<f j) (hsum : (∑ j,f j)=M) (a b : Fin 4)
    (hnext : (guard f a+1)%M=guard f b) :
    b=finRotate 4 a ∧ f b=1 := by
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have hs : f 0+f 1+f 2+f 3=M := by
    simpa [Fin.sum_univ_succ,add_assoc] using hsum
  have hm0 : (f 0+1)%M=f 0+1 := Nat.mod_eq_of_lt (by omega)
  have hm1 : (f 0+f 1+1)%M=f 0+f 1+1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (f 0+f 1+f 2+1)%M=
      if f 3=1 then 0 else f 0+f 1+f 2+1 := by
    by_cases h : f 3=1
    · rw [ite_eq_left h,show f 0+f 1+f 2+1=M by omega,Nat.mod_self]
    · rw [ite_eq_right h,Nat.mod_eq_of_lt (by omega)]
  have hm3 : 1%M=1 := Nat.mod_eq_of_lt (by omega)
  fin_cases a <;> fin_cases b
  all_goals simp [guard,hm0,hm1,hm2,hm3,Fin.ext_iff] at hnext ⊢
  all_goals first
    | split_ifs at hnext <;> omega
    | omega

end FourFan

namespace OrderedWord
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord (OrderedWord)
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord (fan fanPrefix fanPrefix_step fan_sum outerIndex)

variable {M I : ℕ} (W : OrderedWord M I)

theorem guardIndex_to_next_prefix (j : Fin I) :
    (guardIndex W) j=W.outerIndex (W.fanPrefix (finRotate I j).val) := by
  by_cases hj : j.val+1<I
  · have hn : (finRotate I j).val=j.val+1 := by
      rw [finRotate_val,Nat.mod_eq_of_lt hj]
    rw [hn]
    rfl
  · have he : j.val+1=I := by have := j.isLt; omega
    have hn : (finRotate I j).val=0 := by rw [finRotate_val,he,Nat.mod_self]
    change W.outerIndex (W.fanPrefix (j.val+1))=_
    rw [he,hn,(fanPrefix_last W),(fanPrefix_zero W)]
    apply Fin.ext
    simp only [outerIndex,Fin.val_mk,Nat.mod_self,Nat.zero_mod]

theorem four_guard_formula (hI : I=4) (hpos : ∀ j,0<W.fan j) (j : Fin I) :
    ((guardIndex W) j).val=
      DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.FourFan.guard (fun i : Fin 4 => W.fan ((finCongr hI).symm i)) (finCongr hI j) := by
  subst I
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have hs : W.fan 0+W.fan 1+W.fan 2+W.fan 3=M := by
    simpa [Fin.sum_univ_succ,add_assoc] using W.fan_sum
  have hp1 : W.fanPrefix 1=W.fan 0 := by
    rw [W.fanPrefix_step,(fanPrefix_zero W)]
    simp [fan]
  have hp2 : W.fanPrefix 2=W.fan 0+W.fan 1 := by
    rw [W.fanPrefix_step,hp1]
    rfl
  have hp3 : W.fanPrefix 3=W.fan 0+W.fan 1+W.fan 2 := by
    rw [W.fanPrefix_step,hp2]
    rfl
  have hp4 : W.fanPrefix 4=M := (fanPrefix_last W)
  fin_cases j
  · change W.fanPrefix 1%M=W.fan 0
    rw [hp1,Nat.mod_eq_of_lt (by omega)]
  · change W.fanPrefix 2%M=W.fan 0+W.fan 1
    rw [hp2,Nat.mod_eq_of_lt (by omega)]
  · change W.fanPrefix 3%M=W.fan 0+W.fan 1+W.fan 2
    rw [hp3,Nat.mod_eq_of_lt (by omega)]
  · change W.fanPrefix 4%M=0
    rw [hp4,Nat.mod_self]

theorem guards_adjacent_four (hI : I=4) (hpos : ∀ j,0<W.fan j)
    (a b : Fin I) (hadj : finRotate M ((guardIndex W) a)=(guardIndex W) b) :
    b=finRotate I a ∧ W.fan b=1 := by
  subst I
  have hv := congrArg Fin.val hadj
  rw [finRotate_val,(four_guard_formula W) rfl hpos a,(four_guard_formula W) rfl hpos b] at hv
  exact DiskCovering.N17.Lower.Geometry.FiniteAnnularWord.FourFan.guard_next W.fan hpos W.fan_sum a b hv

end OrderedWord
end DiskCovering.N17.Lower.Geometry.FiniteAnnularWord
