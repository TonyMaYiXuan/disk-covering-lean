module

public import DiskCovering.N26.Lower.Residual.StarPriceCells

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star

open scoped Classical BigOperators
noncomputable section

variable {I O : Type*} [Fintype I] [DecidableEq O]
variable (owner : I → O)

def used := Finset.univ.image owner
def fiber (o : O) := Finset.univ.filter (fun i => owner i=o)
def multiplicity (o : O) := (fiber owner o).card

theorem used_mem (i : I) : owner i∈used owner := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem mult_pos {o : O} (ho : o∈used owner) : 0<multiplicity owner o := by
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ho
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩

theorem summed_mult : (∑ o∈used owner,multiplicity owner o)=Fintype.card I := by
  symm
  simpa only [Finset.card_univ, multiplicity, fiber] using
    (Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ : Finset I)) (t:=used owner) (f:=owner)
      (fun i _ => used_mem owner i))

theorem mult_le_two (one : Fintype.card I≤(used owner).card+1) {o : O} (ho : o∈used owner) :
    multiplicity owner o=1 ∨ multiplicity owner o=2 := by
  have rest : (used owner).card-1 ≤ ∑ b∈(used owner).erase o,multiplicity owner b := by
    simpa [Finset.card_erase_of_mem ho] using
      Finset.sum_le_sum (s:=(used owner).erase o) (f:=fun _ => 1)
        (fun b hb => Nat.succ_le_of_lt (mult_pos owner (Finset.mem_of_mem_erase hb)))
  have eq := Finset.sum_erase_add (s:=used owner) (multiplicity owner) ho
  rw [summed_mult] at eq
  have card_pos := Finset.card_pos.mpr ⟨o,ho⟩
  have p := mult_pos owner ho
  omega

theorem group {M : Type*} [AddCommMonoid M] (f : O → M) :
    (∑ i : I,f (owner i))=∑ o∈used owner, multiplicity owner o • f o := by
  calc
    _ = ∑ i : I,∑ o∈used owner,if owner i=o then f o else 0 := by
      simp [used_mem]
    _ = ∑ o∈used owner,∑ i : I,if owner i=o then f o else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o _
      rw [←Finset.sum_filter]
      simp [multiplicity,fiber]

theorem split_owner_cost (f : O → ℝ) :
    (∑ i : I,f (owner i)/(multiplicity owner (owner i):ℝ))=∑ o∈used owner,f o := by
  rw [group owner (fun o => f o/(multiplicity owner o:ℝ))]
  apply Finset.sum_congr rfl
  intro o ho
  have hn : (multiplicity owner o:ℝ)≠0 := by exact_mod_cast (mult_pos owner ho).ne'
  rw [nsmul_eq_mul]
  field_simp [hn]

theorem repeated_count (one : Fintype.card I≤(used owner).card+1) :
    (∑ i : I,if multiplicity owner (owner i)=2 then (1:ℝ) else 0)=
      2*((Fintype.card I:ℝ)-((used owner).card:ℝ)) := by
  rw [group owner (fun o => if multiplicity owner o=2 then (1:ℝ) else 0)]
  have repl (o : O) (ho : o∈used owner) :
      multiplicity owner o • (if multiplicity owner o=2 then (1:ℝ) else 0)=
      2*((multiplicity owner o:ℝ)-1) := by
    rcases mult_le_two owner one ho with h|h <;> norm_num [h]
  rw [Finset.sum_congr rfl repl,←Finset.mul_sum,Finset.sum_sub_distrib]
  have real_sum : (∑ o∈used owner,(multiplicity owner o:ℝ))=(Fintype.card I:ℝ) := by
    exact_mod_cast summed_mult owner
  simp [real_sum]

end
end DiskCovering.N26.Lower.Residual.Star
