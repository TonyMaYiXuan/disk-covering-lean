module

public import DiskCovering.N29.Lower.Residual.Bridge.Trace
meta import DiskCovering.N29.Lower.Residual.Bridge.Trace

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

def spoke (x : Small) (k : Slot) : Finset Site := {DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner x,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k}
def bits (a b x : Small) := (if a=x then 1 else 0)+(if b=x then 1 else 0 : ℕ)
def cuts (T : Frame) (x : Small) (k : Slot) :=
  ∑ u : Fin 9 ⊕ Bool,if spoke x k⊆vertices T (.inr u) then 1 else (0:ℕ)
def Balanced (T : Frame) := ∀ x k,(cuts T x k+bits (T.side (prevOwner k)) (T.side k) x)%2=0

private theorem scopeSide : ∀ (a x : Small) (u k : Slot),
    spoke x k⊆({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner a,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner u)}:Finset Site) ↔
      (u=prevOwner k ∨ u=k) ∧ a=x := by native_decide
private theorem shape_spoke : ∀ (x : Small) (k : Slot),(spoke x k).card=2 := by decide
private theorem edge_not_rim : ∀ x k t,spoke x k≠({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer t,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner t)}:Finset Site) := by native_decide

theorem sideTerm (s : Slot→Small) (x : Small) (k u : Slot) :
    (if spoke x k⊆({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (s u),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner u)}:Finset Site) then 1 else (0:ℕ))=
      (if u=prevOwner k then (if s (prevOwner k)=x then 1 else 0) else 0)+
      (if u=k then (if s k=x then 1 else 0) else 0) := by
  simp only [scopeSide]
  have diff := (by decide : ∀ k : Slot,prevOwner k≠k) k
  by_cases h : u=k
  · subst u
    simp [Ne.symm diff]
  · by_cases p : u=prevOwner k
    · subst u
      simp [diff]
    · simp [h, p]

private theorem count (T : Frame) (x : Small) (k : Slot) :
    (Finset.univ.filter (fun a : Row => spoke x k⊆vertices T a)).card=
      cuts T x k+bits (T.side (prevOwner k)) (T.side k) x := by
  have rows : (∑ a : Row,if spoke x k⊆vertices T a then 1 else (0:ℕ))=
      (Finset.univ.filter (fun a : Row => spoke x k⊆vertices T a)).card := by
    rw [←Finset.sum_filter]; simp
  rw [←rows,Fintype.sum_sum_type]
  have «local» := sideTerm T.side x k
  change (∑ u : Slot,if spoke x k⊆({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (T.side u),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer u,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner u)}:Finset Site) then 1 else (0:ℕ))+_=_
  simp_rw [«local»]
  simp [cuts,bits,Finset.sum_add_distrib,add_comm,add_assoc]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {Q : Finset (Fin n)}

/-- Every original mixed spoke has even outer-face incidence, for any
injective enumeration of the real exterior rows of the same disk. -/
theorem even_exterior {R : Type*} [Fintype R] [DecidableEq R] (V : R→Finset Site)
    (Y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb (Finset.univ.image V)) (one : Function.Injective V)
    (dis : Disjoint Q (positiveOwners d))
    (F : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : R,(V a).image Y.l=f)
    (x : Small) (k : Slot) :
    (Finset.univ.filter (fun a : R => spoke x k⊆V a)).card%2=0 := by
  let e := (spoke x k).image Y.l
  let f := fun a : R => (V a).image Y.l
  let A := Finset.univ.filter (fun a : R => spoke x k⊆V a)
  let G := D.labels.1.filter (fun r => e⊆r)
  have fi : Function.Injective f := (Finset.image_injective Y.l.injective).comp one
  have eq : G=A.image f := by
    ext u
    constructor
    · intro h
      obtain ⟨hu,eu⟩ := Finset.mem_filter.mp h
      rcases (F u).mp hu with block|⟨a,rfl⟩
      · have o := eu (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k))))
        have own : ownerAt D hb k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
        exact (Finset.disjoint_left.mp dis ((Finset.mem_filter.mp block).2 o) (by rwa [Y.rim])).elim
      · refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        intro s hs
        obtain ⟨t,ht,e⟩ := Finset.mem_image.mp (eu (Finset.mem_image_of_mem _ hs))
        exact Y.l.injective e ▸ ht
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Y.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
        Finset.image_subset_image (Finset.mem_filter.mp ha).2⟩
  have notrim : e∉rimEdges D.labels.2 := by
    intro hh
    rw [(rim17 D hb).2.2,rimEdges,Finset.image_image] at hh
    obtain ⟨t,_,h⟩ := Finset.mem_image.mp hh
    have map : ({DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer t,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (nextOwner t)}:Finset Site).image Y.l=e := by
      simpa only [Finset.image_insert,Finset.image_singleton,Y.rim,Function.comp_apply,ownerAt] using h
    exact edge_not_rim _ _ _ ((Finset.image_injective Y.l.injective) map.symm)
  have even : G.card%2=0 := by
    by_cases ex : G.Nonempty
    · obtain ⟨u,hu⟩ := ex
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hu
      have card : e.card=2 := by rw [Finset.card_image_of_injective _ Y.l.injective,shape_spoke]
      have inc := D.incidences.recurs.edge_incidence mem sub card
      change G.card=(if e∈rimEdges D.labels.2 then 1 else 2) at inc
      simp [inc,notrim]
    · simp [Finset.not_nonempty_iff_eq_empty.mp ex]
  rw [eq,Finset.card_image_of_injective _ fi] at even
  exact even

/-- Every mixed spoke has zero or two true incident outer faces.
Consequently the eleven switch rows and one true leaf SOO determine all
seventeen SOO labels. -/
theorem actual_balance {T : Frame} (Y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Realization D hb (rows T)) (w : 2≤T.width.val)
    (dis : Disjoint Q (positiveOwners d))
    (F : ∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices T a).image Y.l=f) : Balanced T := by
  intro x k
  have num := (shape T w).1
  have one : Function.Injective (vertices T) := by
    have ass : (Finset.univ.image (vertices T)).card=(Finset.univ : Finset Row).card := by
      rw [show (Finset.univ : Finset Row).card=28 by decide]; exact num
    have inj := Finset.card_image_iff.mp ass
    exact fun i j eq => inj (Finset.mem_univ _) (Finset.mem_univ _) eq
  have even := even_exterior (vertices T) Y one dis F x k
  simpa only [count] using even

theorem propagate (p : Slot→Prop) (jump : ∀ k,p (prevOwner k) ↔ p k) (u v : Slot) : p u ↔ p v := by
  have fromZero (n : ℕ) (hn : n<17) : p 0 ↔ p ⟨n,hn⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : prevOwner (⟨n+1,hn⟩ : Slot)=⟨n,by omega⟩ := by
        apply Fin.ext
        simp only [prevOwner,Fin.sub_def,Fin.val_mk]
        omega
      exact (ih (by omega)).trans (by simpa only [e] using jump ⟨n+1,hn⟩)
  exact (fromZero u.val u.isLt).symm.trans (fromZero v.val v.isLt)

/-- No free side-map matching remains once the nine original support
indices and the endpoints of the excursion have been specified. -/
theorem side_unique (T U : Frame) (bt : Balanced T) (bu : Balanced U)
    (agree : ∀ x k,cuts T x k=cuts U x k) (k₀ : Slot) (start : T.side k₀=U.side k₀) :
    T.side=U.side := by
  funext k
  let x := T.side k
  have atStart : T.side k₀=x ↔ U.side k₀=x := by rw [start]
  have step (k : Slot) : (T.side (prevOwner k)=x ↔ U.side (prevOwner k)=x) ↔ (T.side k=x ↔ U.side k=x) := by
    have t := bt x k
    have u := bu x k
    rw [agree x k] at t
    by_cases a : T.side (prevOwner k)=x <;> by_cases b : U.side (prevOwner k)=x <;>
      by_cases c : T.side k=x <;> by_cases d : U.side k=x <;> simp [bits,a,b,c,d] at t u ⊢ <;> omega
  exact (((propagate (fun i => T.side i=x ↔ U.side i=x) step k₀ k).mp atStart).mp rfl).symm

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace
