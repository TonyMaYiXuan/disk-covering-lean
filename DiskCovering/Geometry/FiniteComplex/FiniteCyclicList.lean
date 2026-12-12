module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FinitePathInner
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! An indexed form of a complete finite cyclic list.  The explicit
last-to-first edge is kept, so a subsequent annular-word cut cannot lose
the closing face or an ear crossing that cut. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

open DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open SimpleGraph

variable {V : Type*}

theorem rotate_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  rw [finRotate_val] at he
  by_cases hi : i.val+1<n
  · rw [Nat.mod_eq_of_lt hi] at he
    omega
  · have hi' : i.val+1=n := by have := i.isLt; omega
    rw [hi',Nat.mod_self] at he
    omega

theorem rotate_twice_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  rw [finRotate_val,finRotate_val,Nat.mod_add_mod] at he
  by_cases hi : i.val+1+1<n
  · rw [Nat.mod_eq_of_lt hi] at he
    omega
  · have hlow : n ≤ i.val+1+1 := by omega
    have hhigh : i.val+1+1-n<n := by have := i.isLt; omega
    rw [Nat.mod_eq_sub_mod hlow,Nat.mod_eq_of_lt hhigh] at he
    have := i.isLt
    omega

theorem pair_index_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (fun i : Fin n => s(i,finRotate n i)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h₀,_⟩ | ⟨h₀,h₁⟩
  · exact h₀
  · exact False.elim (rotate_twice_ne hn j (by rw [←h₀,h₁]))

theorem cyclePairs_mem_iff (xs : List V) (hn : 0 < xs.length) (a b : V) :
    (a,b) ∈ cyclePairs xs ↔
      ∃ i : Fin xs.length, xs.get i = a ∧ xs.get (finRotate xs.length i) = b := by
  have hne : xs ≠ [] := by intro h; simp [h] at hn
  have hhead : xs.head? = some (xs[0]'hn) := by
    simp [List.head?_eq_getElem?,List.getElem?_eq_getElem hn]
  have hlast : xs.getLast? = some (xs[xs.length-1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem]
  constructor
  · intro h
    have h' : (a,b) ∈ xs.zip xs.tail ∨
        (a,b) = (xs[xs.length-1]'(by omega),xs[0]'hn) := by
      simpa only [cyclePairs,closingPair,hhead,hlast,List.mem_append,List.mem_singleton] using h
    rcases h' with hzip | hclose
    · obtain ⟨k,hk,h₀,h₁⟩ :=
        DiskCovering.Geometry.FiniteComplex.FinitePathInner.index_of_consecutive_pair xs a b hzip
      let i : Fin xs.length := ⟨k,by omega⟩
      have hnext : finRotate xs.length i = ⟨k+1,hk⟩ := by
        apply Fin.ext
        rw [finRotate_val]
        change (k+1) % xs.length = k+1
        exact Nat.mod_eq_of_lt hk
      exact ⟨i,h₀,by rw [hnext]; exact h₁⟩
    · let i : Fin xs.length := ⟨xs.length-1,by omega⟩
      have hnext : finRotate xs.length i = ⟨0,hn⟩ := by
        apply Fin.ext
        rw [finRotate_val]
        simp [i,show xs.length-1+1=xs.length by omega]
      refine ⟨i,(congrArg Prod.fst hclose).symm,?_⟩
      rw [hnext]
      exact (congrArg Prod.snd hclose).symm
  · rintro ⟨i,rfl,rfl⟩
    by_cases hi : i.val+1 < xs.length
    · have hnext : finRotate xs.length i = ⟨i.val+1,hi⟩ := by
        apply Fin.ext
        rw [finRotate_val,Nat.mod_eq_of_lt hi]
      rw [hnext]
      exact List.mem_append.mpr (Or.inl
        (DiskCovering.Geometry.FiniteComplex.FinitePathInner.consecutive_pair_at_index xs i.val hi))
    · have hi' : i.val=xs.length-1 := by have := i.isLt; omega
      have hnext : finRotate xs.length i = ⟨0,hn⟩ := by
        apply Fin.ext
        rw [finRotate_val,show i.val+1=xs.length by omega,Nat.mod_self]
      rw [hnext]
      simp only [cyclePairs,List.mem_append,closingPair,hhead,hlast,List.mem_singleton]
      refine Or.inr ?_
      have hindex : i = ⟨xs.length-1, by omega⟩ := Fin.ext hi'
      have hget : xs.get i = xs[xs.length-1]'(by omega) := by
        simpa only [List.get_eq_getElem] using congrArg xs.get hindex
      exact Prod.ext hget rfl

structure Enumeration (G : SimpleGraph V) where
  length : ℕ
  length_ge_three : 3 ≤ length
  vertex : Fin length → V
  bijective : Function.Bijective vertex
  edges : ∀ a b, G.Adj a b ↔
    ∃ i : Fin length, s(vertex i,vertex (finRotate length i)) = s(a,b)

namespace Enumeration

variable {G : SimpleGraph V} (C : Enumeration G)

theorem vertex_injective : Function.Injective C.vertex := C.bijective.1
theorem vertex_surjective : Function.Surjective C.vertex := C.bijective.2

theorem edge_injective : Function.Injective
    (fun i : Fin C.length => s(C.vertex i,C.vertex (finRotate C.length i))) := by
  intro i j h
  apply pair_index_injective C.length_ge_three
  rcases Sym2.eq_iff.mp h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨C.vertex_injective h₀,C.vertex_injective h₁⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨C.vertex_injective h₀,C.vertex_injective h₁⟩)

theorem adjacent (i : Fin C.length) :
    G.Adj (C.vertex i) (C.vertex (finRotate C.length i)) :=
  (C.edges _ _).mpr ⟨i,rfl⟩

end Enumeration

theorem enumeration_of_list (G : SimpleGraph V) (xs : List V)
    (hnd : xs.Nodup) (hlen : 3 ≤ xs.length) (hfull : ∀ v,v ∈ xs)
    (hedges : ∀ a b,G.Adj a b ↔
      s(a,b) ∈ (cyclePairs xs).map (fun ab => s(ab.1,ab.2))) :
    Nonempty (Enumeration G) := by
  classical
  let vertex : Fin xs.length → V := fun i => xs.get i
  have hinj : Function.Injective vertex := by
    intro i j h
    apply Fin.ext
    exact hnd.getElem_inj_iff.mp h
  have hsurj : Function.Surjective vertex := by
    intro v
    obtain ⟨i,hi⟩ := List.get_of_mem (hfull v)
    exact ⟨i,hi⟩
  refine ⟨⟨xs.length,hlen,vertex,⟨hinj,hsurj⟩,?_⟩⟩
  intro a b
  rw [hedges]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := List.mem_map.mp h
    obtain ⟨i,hi,hj⟩ := (cyclePairs_mem_iff xs (by omega) x y).mp hxy
    exact ⟨i,by simpa only [vertex,hi,hj] using he⟩
  · rintro ⟨i,hi⟩
    exact List.mem_map.mpr ⟨(vertex i,vertex (finRotate xs.length i)),
      (cyclePairs_mem_iff xs (by omega) _ _).mpr ⟨i,rfl,rfl⟩,hi⟩

end DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
