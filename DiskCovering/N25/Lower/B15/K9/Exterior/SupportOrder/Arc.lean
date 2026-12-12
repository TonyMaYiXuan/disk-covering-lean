module

public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc

def point {n : Nat} (a : Fin n) (j : Nat) : Fin n :=
  ⟨(a.val+j)%n,Nat.mod_lt _ (by have := a.isLt; omega)⟩
def position {n : Nat} (a b : Fin n) : Nat := (b.val+n-a.val)%n
def endpoint {n : Nat} (a b : Fin n) : Fin n :=
  ⟨position a b,Nat.mod_lt _ (by have := a.isLt; omega)⟩

@[simp] theorem point_zero {n : Nat} (a : Fin n) : point a 0 = a := by
  apply Fin.ext
  exact (by simpa only [point,Fin.val_mk,Nat.add_zero] using Nat.mod_eq_of_lt a.isLt)

theorem point_succ {n : Nat} (a : Fin n) (j : Nat) :
    point a (j+1) = finRotate n (point a j) := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  exact (by simp [point,Nat.mod_add_mod,Nat.add_assoc])

theorem point_position {n : Nat} (a b : Fin n) : point a (position a b) = b := by
  apply Fin.ext
  change (a.val+(b.val+n-a.val)%n)%n=b.val
  rw [Nat.add_mod_mod]
  have he : a.val+(b.val+n-a.val)=b.val+n := by have := a.isLt; omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

theorem point_injective {n : Nat} (a : Fin n) : Function.Injective (fun j : Fin n => point a j.val) := by
  intro i j h
  have hv := congrArg Fin.val h
  change (a.val+i.val)%n=(a.val+j.val)%n at hv
  have modval (k : Fin n) :
      (a.val+k.val)%n=if a.val+k.val<n then a.val+k.val else a.val+k.val-n := by
    by_cases hl : a.val+k.val<n
    · rw [ite_eq_left hl,Nat.mod_eq_of_lt hl]
    · rw [ite_eq_right hl,Nat.mod_eq_sub_mod (Nat.le_of_not_gt hl),
        Nat.mod_eq_of_lt (by have := a.isLt; have := k.isLt; omega)]
  rw [modval,modval] at hv
  apply Fin.ext
  have := a.isLt
  have := i.isLt
  have := j.isLt
  split_ifs at hv <;> omega

theorem position_point {n : Nat} (a j : Fin n) : position a (point a j.val)=j.val := by
  have he : endpoint a (point a j.val)=j := point_injective a (point_position a (point a j.val))
  exact congrArg Fin.val he

def pairEq {n : Nat} (a b u v : Fin n) : Prop := (a=u ∧ b=v) ∨ (a=v ∧ b=u)

instance {n : Nat} (a b u v : Fin n) : Decidable (pairEq a b u v) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def pathCoefficient {n : Nat} (a u v : Fin n) : Nat → ZMod 2
  | 0 => 0
  | j+1 => pathCoefficient a u v j +
      if pairEq (point a j) (point a (j+1)) u v then 1 else 0

theorem path_boundary_coefficient {n : Nat} (hn : 3≤n) (a v : Fin n) (l : Nat) (hl : l<n) :
    pathCoefficient a v (finRotate n v) l =
      if position a v < l then (1 : ZMod 2) else 0 := by
  induction l with
  | zero => simp [pathCoefficient]
  | succ l ih =>
    have hlt : l<n := by omega
    have hh : pairEq (point a l) (point a (l+1)) v (finRotate n v) ↔ position a v=l := by
      rw [point_succ]
      constructor
      · intro h
        have he := Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective hn (Sym2.eq_iff.mpr h)
        rw [←he]
        exact position_point a ⟨l,hlt⟩
      · intro h
        have he : point a l=v := h ▸ point_position a v
        rw [he]
        exact Or.inl ⟨rfl,rfl⟩
    rw [pathCoefficient,ih hlt]
    by_cases he : position a v=l
    · rw [ite_eq_left (hh.mpr he),ite_eq_right (by omega),ite_eq_left (by omega),zero_add]
    · rw [ite_eq_right (fun h => he (hh.mp h)),add_zero]
      by_cases h : position a v < l
      · rw [ite_eq_left h,ite_eq_left (by omega)]
      · rw [ite_eq_right h,ite_eq_right (by omega)]

end DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.NineExterior.Arc
