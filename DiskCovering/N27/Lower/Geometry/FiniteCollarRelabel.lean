module

public import DiskCovering.N27.Lower.Geometry.FiniteRingColors

@[expose] public section

/-! Relabeling a finite collar preserves its color-boundary gate and its
complete OI adjacency relation.  Vertex and edge maps are kept distinct;
in a reflected circle an edge is indexed at the opposite endpoint. -/
namespace DiskCovering.FiniteDirectedCycles
open Function
open scoped BigOperators

structure RingRelabel (n m : ℕ) where
  vertex : Fin n ≃ Fin m
  edge : Fin n ≃ Fin m
  pair : ∀ i,s(vertex i,vertex (finRotate n i))=s(edge i,finRotate m (edge i))

namespace RingRelabel

noncomputable def ofEdge {n m : ℕ} (hn : 3≤n) (v : Fin n ≃ Fin m) (e : Fin n → Fin m)
    (hp : ∀ i,s(v i,v (finRotate n i))=s(e i,finRotate m (e i))) : RingRelabel n m := by
  have hinj : Function.Injective e := by
    intro i j he
    apply FiniteCyclicList.pair_index_injective hn
    have hpair : s(v i,v (finRotate n i))=s(v j,v (finRotate n j)) := by
      rw [hp,hp,he]
    simpa only [Sym2.eq_iff,v.injective.eq_iff] using hpair
  have hsurj : Function.Surjective e := by
    have hi : Function.Injective (fun x : Fin m => e (v.symm x)) := hinj.comp v.symm.injective
    have hs := Finite.surjective_of_injective hi
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨v.symm x,hx⟩
  exact ⟨v,Equiv.ofBijective e ⟨hinj,hsurj⟩,hp⟩

theorem mem_pair {n m : ℕ} (r : RingRelabel n m) (i a : Fin n) :
    (i=a ∨ finRotate n i=a) ↔
      r.edge i=r.vertex a ∨ finRotate m (r.edge i)=r.vertex a := by
  have he : r.vertex a∈s(r.vertex i,r.vertex (finRotate n i)) ↔
      r.vertex a∈s(r.edge i,finRotate m (r.edge i)) := by rw [r.pair]
  simpa only [Sym2.mem_iff,r.vertex.injective.eq_iff,eq_comm] using he

theorem color_boundary {n m : ℕ} {A : Type*} [DecidableEq A]
    (r : RingRelabel n m) (hn : 2≤n) (hm : 2≤m)
    (f : Fin m → A) (a : Fin n) (c : A) :
    colorBoundary (fun i => f (r.edge i)) a c=colorBoundary f (r.vertex a) c := by
  rw [← sum_pair_color hn,← sum_pair_color hm]
  calc
    (∑ i : Fin n,if (i=a ∨ finRotate n i=a) ∧ f (r.edge i)=c then (1 : ZMod 2) else 0)=
      ∑ i : Fin n,if (r.edge i=r.vertex a ∨ finRotate m (r.edge i)=r.vertex a) ∧
        f (r.edge i)=c then (1 : ZMod 2) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [r.mem_pair i a]
    _ = _ := Equiv.sum_comp r.edge (fun x =>
          if (x=r.vertex a ∨ finRotate m x=r.vertex a) ∧ f x=c then (1 : ZMod 2) else 0)

end RingRelabel

def collarRelated {b k : ℕ} (support : Fin k → Fin b) (color : Fin b → Fin k)
    (a : Fin b) (j : Fin k) : Prop :=
  (∃ i,(i=a ∨ finRotate b i=a) ∧ color i=j) ∨
  (∃ q,(q=j ∨ finRotate k q=j) ∧ support q=a)

instance {b k : ℕ} (support : Fin k → Fin b) (color : Fin b → Fin k)
    (a : Fin b) (j : Fin k) : Decidable (collarRelated support color a j) := by
  unfold collarRelated
  infer_instance

theorem image_card_relabel {b k B K : ℕ}
    (o : Fin b ≃ Fin B) (s : Fin k ≃ Fin K)
    (u : Fin k → Fin b) (v : Fin K → Fin B)
    (hu : ∀ j,v (s j)=o (u j)) :
    (Finset.univ.image v).card=(Finset.univ.image u).card := by
  have h₀ := image_precomp_equiv s v
  have h₁ : Finset.univ.image (fun j => v (s j))=
      (Finset.univ.image u).image o := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro j _
    exact hu j
  rw [← h₀,h₁,Finset.card_image_of_injective _ o.injective]

theorem collar_check_relabel {b k B K : ℕ}
    (o : RingRelabel b B) (s : RingRelabel k K)
    (hb : 2≤b) (hk : 2≤k) (hB : 2≤B) (hK : 2≤K)
    (u : Fin k → Fin b) (v : Fin K → Fin B)
    (c : Fin b → Fin k) (d : Fin B → Fin K)
    (hu : ∀ j,v (s.edge j)=o.vertex (u j))
    (hc : ∀ i,d (o.edge i)=s.vertex (c i))
    (hcheck : collarBoundaryCheck u c=true) : collarBoundaryCheck v d=true := by
  have hh := of_decide_eq_true hcheck
  apply decide_eq_true
  refine ⟨?_,?_⟩
  · have h₀ := image_precomp_equiv o.edge d
    have h₁ : Finset.univ.image (fun i => d (o.edge i))=
        (Finset.univ.image c).image s.vertex := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro i _
      exact hc i
    rw [← h₀,h₁,Finset.card_image_of_injective _ s.vertex.injective]
    exact hh.1
  · intro a j
    obtain ⟨a,rfl⟩ := o.vertex.surjective a
    obtain ⟨j,rfl⟩ := s.vertex.surjective j
    calc
      colorBoundary d (o.vertex a) (s.vertex j)=
          colorBoundary (fun i => d (o.edge i)) a (s.vertex j) :=
        (o.color_boundary hb hB d a (s.vertex j)).symm
      _ = colorBoundary (fun i => s.vertex (c i)) a (s.vertex j) := by
        rw [show (fun i => d (o.edge i))=(fun i => s.vertex (c i)) from funext hc]
      _ = colorBoundary c a j := colorBoundary_map s.vertex s.vertex.injective c a j
      _ = colorBoundary u j a := hh.2 a j
      _ = colorBoundary (fun q => o.vertex (u q)) j (o.vertex a) :=
        (colorBoundary_map o.vertex o.vertex.injective u j a).symm
      _ = colorBoundary (fun q => v (s.edge q)) j (o.vertex a) := by
        rw [show (fun q => v (s.edge q))=(fun q => o.vertex (u q)) from funext hu]
      _ = colorBoundary v (s.vertex j) (o.vertex a) :=
        s.color_boundary hk hK v j (o.vertex a)

theorem collar_related_relabel {b k B K : ℕ}
    (o : RingRelabel b B) (s : RingRelabel k K)
    (u : Fin k → Fin b) (v : Fin K → Fin B)
    (c : Fin b → Fin k) (d : Fin B → Fin K)
    (hu : ∀ j,v (s.edge j)=o.vertex (u j))
    (hc : ∀ i,d (o.edge i)=s.vertex (c i))
    (a : Fin b) (j : Fin k) :
    collarRelated u c a j ↔ collarRelated v d (o.vertex a) (s.vertex j) := by
  constructor
  · rintro (⟨i,hi,hij⟩|⟨q,hq,hqa⟩)
    · exact Or.inl ⟨o.edge i,(o.mem_pair i a).mp hi,by rw [hc,hij]⟩
    · exact Or.inr ⟨s.edge q,(s.mem_pair q j).mp hq,by rw [hu,hqa]⟩
  · rintro (⟨i,hi,hij⟩|⟨q,hq,hqa⟩)
    · obtain ⟨i,rfl⟩ := o.edge.surjective i
      exact Or.inl ⟨i,(o.mem_pair i a).mpr hi,s.vertex.injective ((hc i).symm.trans hij)⟩
    · obtain ⟨q,rfl⟩ := s.edge.surjective q
      exact Or.inr ⟨q,(s.mem_pair q j).mpr hq,o.vertex.injective ((hu q).symm.trans hqa)⟩


end DiskCovering.FiniteDirectedCycles
