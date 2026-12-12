module

public import DiskCovering.N24.Lower.B15.Rings.StrideGeometry

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.StrideGeometry
open scoped BigOperators
noncomputable section

def phasePrefix {K : ℕ} (g : Fin K→ℝ) (j : ℕ) := ∑ k∈Finset.univ.filter (fun k : Fin K=>k.val<j),g k
def excess {K : ℕ} (c : Fin K→ℝ) := (∑ k,c k)-1

/-- Column j of the h-th frozen root-simplex vertex, in turns. -/
def vertex {K : ℕ} (c : Fin K→ℝ) (h : Fin K) (j : ℕ) :=
  phasePrefix c j-if h.val<j then excess c else 0

/-- The zero-excess boundary is included. Both an angular bound and a
Bernstein subdivision may use this exact same coordinate vector. -/
theorem simplex {K : ℕ} (pos : 0<K) (c g : Fin K→ℝ) (paid : ∀ j,g j≤c j) (winding : ∑ j,g j=1) :
    0≤excess c ∧ ∃ x : Fin K→ℝ,(∀ h,0≤x h) ∧ (∑ h,x h)=1 ∧
      (∀ j,g j=c j-excess c*x j) ∧
      ∀ j : ℕ,phasePrefix g j=∑ h,x h*vertex c h j := by
  classical
  have diff : (∑ j, (c j - g j))=excess c := by rw [Finset.sum_sub_distrib,winding,excess]
  have nonneg (j : Fin K) : 0≤c j-g j := sub_nonneg.mpr (paid j)
  have slack : 0≤excess c := diff ▸ Finset.sum_nonneg (fun j _=>nonneg j)
  let first : Fin K:=⟨0,pos⟩
  let x (j : Fin K):=if excess c=0 then (if j=first then (1:ℝ) else 0) else (c j-g j)/excess c
  have facts : (∀ j,0≤x j) ∧ (∑ j,x j)=1 ∧ ∀ j,g j=c j-excess c*x j := by
    by_cases z : excess c=0
    · have same (j : Fin K) := Finset.single_le_sum (s:=Finset.univ) (f:=fun k=>c k-g k)
        (fun k _=>nonneg k) (Finset.mem_univ j)
      simp only [diff,z] at same
      exact ⟨fun j=>by simp only [x,ite_eq_left z];split <;> norm_num,by simp [x,z],fun j=>by rw [z,zero_mul,sub_zero];linarith [same j,paid j]⟩
    · refine ⟨fun j=>by simpa [x,z] using div_nonneg (nonneg j) slack,?_,?_⟩
      · simp only [x,ite_eq_right z,←Finset.sum_div,diff,div_self z]
      · intro j;dsimp only [x];rw [ite_eq_right z];field_simp [z];ring
  obtain ⟨nn,total,coord⟩:=facts
  refine ⟨slack,x,nn,total,coord,?_⟩
  intro j
  let A:=Finset.univ.filter (fun k : Fin K=>k.val<j)
  have pay : (∑ k∈A,g k)=phasePrefix c j-excess c*(∑ k∈A,x k) := by
    conv_lhs => enter [2,k];rw [coord k]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum];rfl
  have weighted : (∑ h,x h*(if h.val<j then excess c else 0))=(∑ h∈A,x h)*excess c := by
    rw [Finset.sum_mul,Finset.sum_filter];apply Finset.sum_congr rfl;intro h _
    split_ifs <;> simp
  change (∑ k∈A,g k)=_
  rw [pay]
  simp only [vertex,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,total,one_mul,weighted,mul_comm (excess c)]

end
end DiskCovering.N24.Lower.B15.Rings.StrideGeometry
