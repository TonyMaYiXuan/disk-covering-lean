module

public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-!
A finite path with its actual vertex order.  Unlike a list plus a
surjectivity assertion, this interface retains an equivalence between
positions and original vertices.  Cutting a star at a selected neighbour
can consequently use ordinary comparisons of the same position indices.
-/

namespace DiskCovering.Geometry.FiniteComplex.FinitePathOrder

open scoped Classical
noncomputable section

theorem list_get_injective {V : Type*} (xs : List V) (hn : xs.Nodup) :
    Function.Injective (fun i : Fin xs.length => xs[i]) := by
  revert hn
  induction xs with
  | nil => intro hn i; exact Fin.elim0 i
  | cons a xs ih =>
    intro hn
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases (by intro; rfl) (fun j => ?_) j
      intro he
      have he' : a = xs[j] := by simpa using he
      exact False.elim (ha (he'.symm ▸ List.getElem_mem j.isLt))
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro he
        have he' : xs[i] = a := by simpa using he
        exact False.elim (ha (he' ▸ List.getElem_mem i.isLt))
      · intro he
        exact congrArg Fin.succ (ih ht (by simpa using he))

def listEquiv {V : Type*} (xs : List V) (hn : xs.Nodup) (hf : ∀ x, x ∈ xs) :
    Fin xs.length ≃ V :=
  Equiv.ofBijective (fun i => xs[i]) ⟨list_get_injective xs hn, by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hf x)
    exact ⟨i, by simpa using hi⟩⟩

theorem zip_tail_iff {V : Type*} (xs : List V) (a b : V) :
    (a,b) ∈ xs.zip xs.tail ↔
      ∃ i : Fin (xs.length-1),
        xs[i.val]'(by have hi := i.isLt; omega) = a ∧
        xs[i.val+1]'(by have hi := i.isLt; omega) = b := by
  have hlen : (xs.zip xs.tail).length = xs.length-1 := by
    simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]
  constructor
  · intro hab
    obtain ⟨j, hjlt, hj⟩ := List.mem_iff_getElem.mp hab
    have hjlt' : j < xs.length-1 := by simpa only [hlen] using hjlt
    refine ⟨⟨j, hjlt'⟩, ?_, ?_⟩
    · have he := congrArg Prod.fst hj
      simpa only [List.getElem_zip] using he
    · have he := congrArg Prod.snd hj
      simpa only [List.getElem_zip, List.getElem_tail] using he
  · rintro ⟨i, ha, hb⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val, by rw [hlen]; exact i.isLt, ?_⟩
    rw [List.getElem_zip, List.getElem_tail]
    exact Prod.ext ha hb

structure Data {V : Type*} (G : SimpleGraph V) (first last : V) where
  length : ℕ
  length_ge_two : 2 ≤ length
  vertex : Fin length ≃ V
  first_eq : vertex ⟨0, by omega⟩ = first
  last_eq : vertex ⟨length-1, by omega⟩ = last
  adjacent : ∀ i j : Fin length,
    G.Adj (vertex i) (vertex j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val

def Data.position {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (x : V) : Fin P.length := P.vertex.symm x

@[simp] theorem Data.vertex_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (x : V) : P.vertex (P.position x) = x := P.vertex.apply_symm_apply x

@[simp] theorem Data.position_vertex {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (i : Fin P.length) : P.position (P.vertex i) = i :=
  P.vertex.symm_apply_apply i

theorem Data.adjacent_iff {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (x y : V) : G.Adj x y ↔
      (P.position x).val+1 = (P.position y).val ∨
      (P.position y).val+1 = (P.position x).val := by
  simpa only [P.vertex_position] using P.adjacent (P.position x) (P.position y)

theorem Data.position_first {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) : (P.position a).val = 0 := by
  have he := congrArg P.vertex.symm P.first_eq
  simpa only [Equiv.symm_apply_apply, position] using (congrArg Fin.val he).symm

theorem Data.position_last {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) : (P.position b).val = P.length-1 := by
  have he := congrArg P.vertex.symm P.last_eq
  simpa only [Equiv.symm_apply_apply, position] using (congrArg Fin.val he).symm

theorem exists_data {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : a ≠ b)
    (hconn : G.Connected) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hother : ∀ x, x ≠ a → x ≠ b → G.degree x = 2) : Nonempty (Data G a b) := by
  obtain ⟨xs, hn, hl, hh, ht, hf, he⟩ :=
    DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees G a b hab hconn ha hb hother
  let e := listEquiv xs hn hf
  have hget (i : Fin xs.length) : e i = xs[i] := rfl
  refine ⟨{
    length := xs.length
    length_ge_two := hl
    vertex := e
    first_eq := ?_
    last_eq := ?_
    adjacent := ?_ }⟩
  · cases xs with
    | nil => simp only [List.length_nil] at hl; omega
    | cons x₀ xs' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simpa [e, listEquiv] using hh
  · cases xs using List.reverseRecOn with
    | nil => simp only [List.length_nil] at hl; omega
    | append_singleton ys x₀ =>
      simp only [List.getLast?_concat, Option.some.injEq] at ht
      simpa [e, listEquiv] using ht
  · intro i j
    rw [he]
    constructor
    · intro hij
      obtain ⟨⟨u,v⟩, huv, huvij⟩ := List.mem_map.mp hij
      obtain ⟨k, hku, hkv⟩ := (zip_tail_iff xs u v).mp huv
      have hp : (u = e i ∧ v = e j) ∨ (u = e j ∧ v = e i) := by
        simpa only [Sym2.eq_iff] using huvij
      have hek₀ : e ⟨k.val, by have hk := k.isLt; omega⟩ = u := hku
      have hek₁ : e ⟨k.val+1, by have hk := k.isLt; omega⟩ = v := hkv
      rcases hp with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · have hi := congrArg Fin.val (e.injective (hek₀.trans hu))
        have hj := congrArg Fin.val (e.injective (hek₁.trans hv))
        dsimp at hi hj
        exact Or.inl (by omega)
      · have hj := congrArg Fin.val (e.injective (hek₀.trans hu))
        have hi := congrArg Fin.val (e.injective (hek₁.trans hv))
        dsimp at hi hj
        exact Or.inr (by omega)
    · rintro (hij | hji)
      · have hi : i.val < xs.length-1 := by have hj := j.isLt; omega
        apply List.mem_map.mpr
        refine ⟨(e i,e j), (zip_tail_iff xs (e i) (e j)).mpr ?_, rfl⟩
        refine ⟨⟨i.val, hi⟩, rfl, ?_⟩
        simpa only [← hij, Fin.getElem_fin] using (hget j).symm
      · have hj : j.val < xs.length-1 := by have hi := i.isLt; omega
        apply List.mem_map.mpr
        refine ⟨(e j,e i), (zip_tail_iff xs (e j) (e i)).mpr ?_, ?_⟩
        · refine ⟨⟨j.val, hj⟩, rfl, ?_⟩
          simpa only [← hji, Fin.getElem_fin] using (hget i).symm
        · exact Sym2.eq_swap

def of_endpoint_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (hab : a ≠ b)
    (hconn : G.Connected) (ha : G.degree a = 1) (hb : G.degree b = 1)
    (hother : ∀ x, x ≠ a → x ≠ b → G.degree x = 2) : Data G a b :=
  Classical.choice (exists_data G a b hab hconn ha hb hother)

/-- Away from the selected cut vertex, the two vertices of a path edge
are on the same side of the cut. -/
theorem Data.side_constant {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (cut x y : V) (hx : x ≠ cut) (hy : y ≠ cut)
    (hxy : G.Adj x y) :
    ((P.position x).val < (P.position cut).val ↔
      (P.position y).val < (P.position cut).val) := by
  have hx' : (P.position x).val ≠ (P.position cut).val := by
    intro he
    exact hx (P.vertex.symm.injective (Fin.ext he))
  have hy' : (P.position y).val ≠ (P.position cut).val := by
    intro he
    exact hy (P.vertex.symm.injective (Fin.ext he))
  rcases (P.adjacent_iff x y).mp hxy with he | he <;> omega

/-- A coherent orientation of the edges of a path is determined by its
initial endpoint.  Uniqueness of an incoming edge propagates the first
direction through every consecutive pair. -/
theorem Data.forward {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : Data G a b) (R : V → V → Prop)
    (hedge : ∀ x y, G.Adj x y → R x y ∨ R y x)
    (hin : ∀ x y z, R x z → R y z → x = y)
    (hfirst : ∀ x, ¬ R x a) :
    ∀ k : ℕ, ∀ hk : k+1 < P.length,
      R (P.vertex ⟨k, by omega⟩) (P.vertex ⟨k+1, hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hadj := (P.adjacent ⟨0, by omega⟩ ⟨1, hk⟩).mpr (Or.inl rfl)
    rcases hedge _ _ hadj with hf | hb
    · exact hf
    · rw [P.first_eq] at hb
      exact False.elim (hfirst _ hb)
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hadj := (P.adjacent ⟨k+1, by omega⟩ ⟨k+2, hk⟩).mpr (Or.inl rfl)
    rcases hedge _ _ hadj with hf | hb
    · exact hf
    · have he := P.vertex.injective (hin _ _ _ hprev hb)
      have hv := congrArg Fin.val he
      dsimp at hv
      omega


end
end DiskCovering.Geometry.FiniteComplex.FinitePathOrder
