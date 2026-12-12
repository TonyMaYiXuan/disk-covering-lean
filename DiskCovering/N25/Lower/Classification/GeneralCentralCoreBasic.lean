module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-! Finite labels shared by the actual one- and two-deep central cores.
The shell occupies the first `s` labels and the actual deep sites the next
`d` labels.  Nat labels are range checked, never reduced modulo a vertex
count.  Only the cyclic shell successor uses a modulus. -/

namespace DiskCovering.N25.Lower.Classification.GeneralCentralCore

abbrev Edge := Nat × Nat
abbrev Face := Nat × Nat × Nat

def faceVertices (f : Face) : Finset Nat := {f.1,f.2.1,f.2.2}
def sortedEdge (a b : Nat) : Edge := (min a b,max a b)

def shellVertex {s d : Nat} (v : Fin s) : Fin (s+d) :=
  ⟨v.val,by have := v.isLt; omega⟩

def deepVertex {s d : Nat} (z : Fin d) : Fin (s+d) :=
  ⟨s+z.val,by have := z.isLt; omega⟩

def rimEdge (s : Nat) {n : Nat} (a b : Fin n) : Prop :=
  a.val<s ∧ b.val<s ∧ ((a.val+1)%s=b.val ∨ (b.val+1)%s=a.val)

instance (s : Nat) {n : Nat} (a b : Fin n) : Decidable (rimEdge s a b) := by
  unfold rimEdge; infer_instance

def localVertices {n : Nat} (f : Finset Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val∈f)

@[simp] theorem mem_localVertices {n : Nat} (v : Fin n) (f : Finset Nat) :
    v∈localVertices f ↔ v.val∈f := by
  simp only [localVertices,Finset.mem_filter,Finset.mem_univ,true_and]

theorem localVertices_image {n : Nat} {f : Finset Nat}
    (hf : f⊆Finset.range n) :
    ((localVertices f : Finset (Fin n)).image Fin.val)=f := by
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact (mem_localVertices v f).mp hv
  · intro hi
    let v : Fin n := ⟨i,Finset.mem_range.mp (hf hi)⟩
    exact Finset.mem_image.mpr ⟨v,(mem_localVertices v f).mpr hi,rfl⟩

theorem localVertices_card {n : Nat} {f : Finset Nat}
    (hf : f⊆Finset.range n) : (localVertices f : Finset (Fin n)).card=f.card := by
  calc
    (localVertices f : Finset (Fin n)).card=
        ((localVertices f : Finset (Fin n)).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _=f.card := congrArg Finset.card (localVertices_image hf)

theorem localVertices_pair {n : Nat} (a b : Fin n) :
    (localVertices {a.val,b.val} : Finset (Fin n))={a,b} := by
  ext v
  simp only [mem_localVertices,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun h => h.elim (fun hh => Or.inl (Fin.ext hh))
    (fun hh => Or.inr (Fin.ext hh)),
    fun h => h.elim (fun hh => Or.inl (congrArg Fin.val hh))
      (fun hh => Or.inr (congrArg Fin.val hh))⟩

theorem localVertices_triple {n : Nat} (a b c : Fin n) :
    (localVertices {a.val,b.val,c.val} : Finset (Fin n))={a,b,c} := by
  ext v
  simp only [mem_localVertices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  · rintro (rfl | rfl | rfl) <;> simp

theorem sortedEdge_pair (a b : Nat) :
    ({(sortedEdge a b).1,(sortedEdge a b).2} : Finset Nat)={a,b} := by
  rcases le_total a b with h | h
  · simp only [sortedEdge,min_eq_left h,max_eq_right h]
  · simp only [sortedEdge,min_eq_right h,max_eq_left h,Finset.pair_comm]

theorem pair_code_injective {e f : Edge}
    (he : e.1<e.2) (hf : f.1<f.2)
    (h : ({e.1,e.2} : Finset Nat)={f.1,f.2}) : e=f := by
  have h1 : e.1=f.1 ∨ e.1=f.2 := by
    have hm : e.1∈({f.1,f.2} : Finset Nat) := by rw [←h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have h2 : e.2=f.1 ∨ e.2=f.2 := by
    have hm : e.2∈({f.1,f.2} : Finset Nat) := by rw [←h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have h3 : f.1=e.1 ∨ f.1=e.2 := by
    have hm : f.1∈({e.1,e.2} : Finset Nat) := by rw [h]; simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  apply Prod.ext <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

end DiskCovering.N25.Lower.Classification.GeneralCentralCore
