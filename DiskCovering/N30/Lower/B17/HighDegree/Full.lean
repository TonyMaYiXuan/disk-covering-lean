module

public import DiskCovering.N30.Lower.B17.HighDegree.Domain
public import DiskCovering.N30.Lower.B17.Ordered.Arcs.ShortPaths

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree
open Geometry.Basic (sqNorm)

open scoped BigOperators
open Ordered.Arcs (Allows RatedRods UnitLifts)

noncomputable def turnGap (x : Fin 17→ℝ) (i : Fin 17) :=
  x (i+1)-x i+(if i+1 < i then 1 else 0)

private theorem gap_sum (x : Fin 17→ℝ) : ∑ i,turnGap x i=1 := by
  have hp : ∑ i : Fin 17,x (i+1)=∑ i,x i := Equiv.sum_comp (Equiv.addRight (1 : Fin 17)) x
  have he : (∑ i : Fin 17,if i+1 < i then (1:ℕ) else 0)=1 := by decide +kernel
  have hr : (∑ i : Fin 17,if i+1 < i then (1:ℝ) else 0)=1 := by exact_mod_cast he
  simp only [turnGap,Finset.sum_add_distrib,Finset.sum_sub_distrib,hp,sub_self,zero_add,hr]

private theorem gap_limits (x : Fin 17→ℝ)
    (hg : ∀ i,0≤turnGap x i ∧ turnGap x i ≤ 69966142/10^9) :
    Allows Ordered.Arcs.gapLimits x := by
  intro u hu
  obtain ⟨i,_,he⟩ := List.mem_flatMap.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  have hb:=hg i
  rcases he with rfl|rfl <;> by_cases hi : i+1 < i <;>
    norm_num [turnGap,Ordered.Arcs.Limit.Holds,Ordered.Arcs.Limit.cost,Ordered.Arcs.turn,hi] at hb ⊢ <;> linarith

/-- The 26+37+28 canonical high-degree input markings all contradict the
same-cover 157 radius legs, 17 ordered unit anchors and their true gap cap. -/
theorem complete_exit (key : Nat) (hk : key∈family) (z : Fin 88→Point) (x : Fin 17→ℝ)
    (hrod : RatedRods key z) (hu : UnitLifts z x)
    (hg : ∀ i,0≤turnGap x i ∧ turnGap x i≤69966142/10^9) : False := by
  rcases classification key hk with ⟨i,hi⟩|ep|et
  · have hsource := entry_rods i
    rw [hi] at hsource
    have rods (e) (he : e∈(entry i).system.rods) :
        sqDist (z e.1.1) (z e.1.2) ≤ (radiusCap : ℝ)^2 := by
      have hm : (e.1.1.val,e.1.2.val)∈(sourceEdges key).getD [] := by
        rw [hsource]
        exact List.mem_map_of_mem he
      simpa [DiskCovering.N30.Lower.B17.Ordered.lab,Nat.mod_eq_of_lt e.1.1.isLt,Nat.mod_eq_of_lt e.1.2.isLt,DiskCovering.N30.Lower.B17.Ordered.radius,radiusCap]
        using hrod _ hm
    have hq (j : Fin 17) : z (anchor j)=(Real.cos (2*Real.pi*x j),Real.sin (2*Real.pi*x j)) := by
      simpa [anchor,DiskCovering.N30.Lower.B17.Ordered.lab,Nat.mod_eq_of_lt (show j.val<88 by omega),Geometry.Wheel.PolarChordDistance.polarPoint] using hu j
    have hunit (e) (he : e∈(entry i).system.prices) : sqNorm (z e.1)=1 := by
      have hh := (checkRow_facts (entry i) (table.property (i.cast table_size.symm))).2.1
      obtain ⟨_,_,_,hh,_⟩ := of_decide_eq_true hh
      have hj : e.1.val<17 := of_decide_eq_true (List.all_eq_true.mp hh e he)
      let j : Fin 17 := ⟨e.1.val,hj⟩
      have hsite : anchor j=e.1 := Fin.ext rfl
      rw [← hsite,hq]
      exact Real.cos_sq_add_sin_sq _
    apply exclude_angles _ (entry_excludes i) z (fun j => 2*Real.pi*x j)
      (fun j => 2*Real.pi*turnGap x j) rods hunit hq
    · intro j
      by_cases hj : j+1<j
      · simp only [turnGap,ite_eq_left hj,next]
        rw [show 2*Real.pi*(x (j+1)-x j+1) = (2*Real.pi*x (j+1)-2*Real.pi*x j)+2*Real.pi by ring,
          Real.sin_add_two_pi]
      · simp [turnGap,next,hj,mul_sub]
    · intro j
      constructor
      · exact mul_nonneg (by positivity) (hg j).1
      · nlinarith only [mul_le_mul_of_nonneg_left (hg j).2 Real.pi_pos.le]
    · rw [← Finset.mul_sum,gap_sum,mul_one]
  · subst key
    exact Ordered.Arcs.path_physical_exit z x hrod hu (gap_limits x hg)
  · subst key
    exact Ordered.Arcs.triangle_physical_exit z x hrod hu (gap_limits x hg)

end DiskCovering.N30.Lower.B17.HighDegree
