module

public import DiskCovering.N24.Lower.B15.Circle.Angular
meta import DiskCovering.N24.Lower.B15.Circle.Angular

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open DiskCovering.Geometry.Basic (length)
open scoped BigOperators

def score (m : Model) (v : Index) : Int := ∑ p : Pair,(stiffness m p:Int)*chord p (count v p)
def bound : ℚ := (245301651/509396698)^2+1/10000
def scoreTest (m : Model) (v : Index) : Bool :=
  decide (bound*(massScale:ℚ)*(coeffScale:ℚ)≤(score m v:ℚ))

def sorted {b : ℕ} [NeZero b] (v : Fin 5 → Fin b) : Fin 5 → Fin b := fun i =>
  ((List.ofFn v).mergeSort (fun a b => decide (a ≤ b))).getD i.val 0

theorem sorted_perm {b : ℕ} [NeZero b] : ∀ v : Fin 5 → Fin b, (List.ofFn v).Perm (List.ofFn (sorted v)) := by
  intro v
  let L := (List.ofFn v).mergeSort (fun a b => decide (a ≤ b))
  have hh : L.Perm (List.ofFn v) := List.mergeSort_perm _ _
  have len : L.length=5 := hh.length_eq.trans (by simp)
  have heq : List.ofFn (sorted v)=L := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      change L.getD n 0 = L[n]
      rw [List.getD_eq_getElem?_getD,getElem?_pos L n h₂,Option.getD_some]
  rw [heq]
  exact hh.symm

theorem sorted_order {b : ℕ} [NeZero b] (v : Fin 5 → Fin b) :
    sorted v 0 ≤ sorted v 1 ∧ sorted v 1 ≤ sorted v 2 ∧
    sorted v 2 ≤ sorted v 3 ∧ sorted v 3 ≤ sorted v 4 := by
  let L := (List.ofFn v).mergeSort (fun a b => decide (a≤b))
  have len : L.length=5 := (List.mergeSort_perm _ _).length_eq.trans (by simp)
  have hL : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have inc (a b : Fin 5) (hab : a<b) : sorted v a ≤ sorted v b := by
    have ha : a.val<L.length := by omega
    have hb : b.val<L.length := by omega
    change L.getD a.val 0 ≤ L.getD b.val 0
    simpa [List.getD_eq_getElem?_getD,ha,hb] using (List.pairwise_iff_getElem.mp hL _ _ ha hb hab)
  exact ⟨inc 0 1 (by decide),inc 1 2 (by decide),inc 2 3 (by decide),inc 3 4 (by decide)⟩


private theorem sorted_cases : ∀ (m : Model) (a b c d e : Port),
    a≤b → b≤c → c≤d → d≤e → scoreTest m (tuple a b c d e)=true := by native_decide

theorem scoreTests (m : Model) (v : Index) : scoreTest m v=true := by
  obtain ⟨ab,bc,cd,de⟩:=sorted_order v
  have t:=sorted_cases m _ _ _ _ _ ab bc cd de
  have eq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4)=sorted v := by
    funext j; fin_cases j <;> rfl
  rw [eq] at t
  have cnt : count (sorted v)=count v := by
    funext p
    exact ((sorted_perm v).filter _).length_eq.symm
  simpa [scoreTest,score,cnt] using t

end DiskCovering.N24.Lower.B15.Circle
