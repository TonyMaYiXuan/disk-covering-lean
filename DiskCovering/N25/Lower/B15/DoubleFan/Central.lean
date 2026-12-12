module

public import DiskCovering.N25.Lower.Classification.CentralCountAlternatives
public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreCodeTransport
meta import DiskCovering.N25.Lower.Classification.CentralCountAlternatives
meta import DiskCovering.N25.Lower.Classification.GeneralCentralCoreCodeTransport

@[expose] public section

/-! Recover the two shared DDS caps from a chordless original eight-shell
patch. Local incidence is measured on the very same ten vertices. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Central

open DiskCovering.N25.Lower.Classification Classification.GeneralCentralCore DiskCovering.Geometry.UnitDiskVoronoi

abbrev V := Fin 10
abbrev S := Fin 8

def shell (i : S) : V := ⟨i.val, by have := i.isLt; omega⟩
def near (i j : S) : Prop := rimEdge 8 (shell i) (shell j)
instance (i j : S) : Decidable (near i j) := inferInstanceAs (Decidable (rimEdge 8 _ _))

private theorem rim_step : ∀ i : S, near i (i+1) := by decide +kernel
private theorem rim_neighbors : ∀ i j : S, near i j ↔ j=i-1 ∨ j=i+1 := by decide +kernel
private theorem rim_disjoint : ∀ i j : S, ¬(near i j ∧ near (i+1) j) := by decide +kernel
private theorem three_distinct : ∀ i : S, shell (i-1) ≠ shell (i+1) ∧
    shell (i-1) ≠ 8 ∧ shell (i-1) ≠ 9 ∧ shell (i+1) ≠ 8 ∧ shell (i+1) ≠ 9 := by
  decide +kernel

theorem split_vertex (v : V) : (∃ i : S, v = shell i) ∨ v=8 ∨ v=9 := by
  by_cases h : v.val < 8
  · exact Or.inl ⟨⟨_,h⟩,Fin.ext rfl⟩
  · have hv := v.isLt
    rcases (show v.val=8 ∨ v.val=9 by omega) with hh | hh
    · exact Or.inr (Or.inl (Fin.ext hh))
    · exact Or.inr (Or.inr (Fin.ext hh))

def switches (c : S → Bool) : Finset S := Finset.univ.filter fun i => c (i-1) ≠ c i

def touches (c : S → Bool) (v : Bool) : Finset S :=
  Finset.univ.filter fun i => c (i-1) = v ∨ c i = v

def fixedWord (mid : Fin 6 → Bool) (i : S) : Bool :=
  if i.val = 0 then true else if h : i.val < 7 then mid ⟨i.val-1,by omega⟩ else false

private theorem normalized_table :
    ∀ mid : Fin 6 → Bool,
      (switches (fixedWord mid)).card=2 → 3≤(touches (fixedWord mid) true).card →
      3≤(touches (fixedWord mid) false).card →
      ∃ l : Fin 5, ∀ i : S, fixedWord mid i = decide (i.val < l.val+2) := by native_decide

/-- A fixed rising cut leaves six free bits. Neither rotations nor reflections
occur in the finite gate. The two deep degree bounds remove lengths 1 and 7. -/
theorem normalized_shape (u : S → Bool) (h0 : u 0 = true) (h7 : u 7 = false)
    (hs : (switches u).card=2) (ht : 3≤(touches u true).card)
    (hf : 3≤(touches u false).card) : ∃ l : Fin 5, ∀ i : S, u i = decide (i.val < l.val+2) := by
  let mid (i : Fin 6) := u ⟨i.val+1,by have := i.isLt; omega⟩
  have he : fixedWord mid = u := by
    funext i
    by_cases hz : i.val=0
    · have hn : i=0 := Fin.ext hz
      simpa [fixedWord,hz,hn] using h0.symm
    by_cases h : i.val < 7
    · simp only [fixedWord,ite_eq_right hz,dite_eq_left h,mid]
      congr 1
      apply Fin.ext
      change i.val-1+1=i.val
      omega
    · have hn : i=7 := Fin.ext (by have := i.isLt; omega)
      simpa [fixedWord,hz,h,hn] using h7.symm
  have h := normalized_table mid
  rw [he] at h
  exact h hs ht hf

private theorem shift_count (k : S) (a : S → Prop) [DecidablePred a] :
    (Finset.univ.filter (fun i : S => a (k+i))).card = (Finset.univ.filter a).card := by
  classical
  let t := Finset.univ.filter (fun i : S => a (k+i))
  have he : t.image (fun i => k+i) = Finset.univ.filter a := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    · intro h
      have hi : k+(i-k)=i := by abel
      refine Finset.mem_image.mpr ⟨i-k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
      rw [hi]
      exact (Finset.mem_filter.mp h).2
  change t.card = _
  rw [← he,Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]

noncomputable section
open scoped Classical

structure Patch where
  graph : V → V → Prop
  symm : ∀ a b, graph a b → graph b a
  loopless : ∀ a, ¬ graph a a
  shellEdges : ∀ i j, graph (shell i) (shell j) ↔ near i j
  incidence : ∀ a b, graph a b →
    (Finset.univ.filter (fun v : V => graph a v ∧ graph b v)).card =
      if rimEdge 8 a b then 1 else 2
  degree : ∀ z : Fin 2, 4 ≤
    (Finset.univ.filter (fun v : V => graph (deepVertex (s:=8) z) v)).card

namespace Patch

def adjacent (P : Patch) (a b : V) : Finset V :=
  Finset.univ.filter (fun v => P.graph a v ∧ P.graph b v)

def both (P : Patch) (i : S) (z : V) : Prop :=
  P.graph (shell i) z ∧ P.graph (shell (i+1)) z

theorem rim_third (P : Patch) (i : S) :
    (P.both i 8 ∨ P.both i 9) ∧ ¬(P.both i 8 ∧ P.both i 9) := by
  have h := P.incidence _ _ ((P.shellEdges _ _).mpr (rim_step i))
  have count : (P.adjacent (shell i) (shell (i+1))).card = 1 := by
    have step : rimEdge 8 (shell i) (shell (i+1)) := rim_step i
    simpa only [adjacent, ite_eq_left step] using h
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp count
  have mem (v : V) : P.both i v ↔ v=z := by
    change (_ ∧ _) ↔ _
    rw [←Finset.mem_singleton,←hz]
    simp [adjacent]
  constructor
  · rcases split_vertex z with ⟨j,rfl⟩ | h8 | h9
    · obtain ⟨h0,h1⟩ := (mem (shell j)).mpr rfl
      exact False.elim (rim_disjoint i j ⟨(P.shellEdges _ _).mp h0,(P.shellEdges _ _).mp h1⟩)
    · exact Or.inl ((mem 8).mpr h8.symm)
    · exact Or.inr ((mem 9).mpr h9.symm)
  · rintro ⟨a,b⟩
    have he : (8 : V) = 9 := ((mem 8).mp a).trans ((mem 9).mp b).symm
    exact (by decide : (8 : V) ≠ 9) he

theorem spoke_card (P : Patch) (i : S) (z w : V) (hz : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8))
    (hiz : P.graph (shell i) z) :
    (P.adjacent (shell i) z).card = 2 ∧
    P.adjacent (shell i) z ⊆ {shell (i-1),shell (i+1),w} := by
  have hn : ¬ rimEdge 8 (shell i) z := by rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [rimEdge]
  refine ⟨by simpa only [adjacent, ite_eq_right hn] using P.incidence _ _ hiz,?_⟩
  intro v hv
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hv
  rcases split_vertex v with ⟨k,rfl⟩ | he | he
  · rcases (rim_neighbors _ _).mp ((P.shellEdges i k).mp ha) with rfl | rfl <;> simp
  · rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> subst v
    · exact False.elim (P.loopless _ hb)
    · simp
  · rcases hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> subst v
    · simp
    · exact False.elim (P.loopless _ hb)

/-- Every genuine spoke supplies one of the two adjoining shell triangles
with that very deep site. The joint by itself has capacity for one third. -/
theorem spoke_on_rim (P : Patch) (i : S) (z w : V) (hz : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8))
    (hiz : P.graph (shell i) z) : P.both (i-1) z ∨ P.both i z := by
  by_contra! h
  obtain ⟨hc,hs⟩ := P.spoke_card i z w hz hiz
  have small : P.adjacent (shell i) z ⊆ {w} := by
    intro v hv
    obtain ⟨_,_,hd⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_insert.mp (hs hv) with rfl | ht
    · exact False.elim (h.1 ⟨P.symm _ _ hd,by simpa using hiz⟩)
    · rcases Finset.mem_insert.mp ht with rfl | hh
      · exact False.elim (h.2 ⟨hiz,P.symm _ _ hd⟩)
      · exact hh
  have hh := Finset.card_le_card small
  rw [Finset.card_singleton,hc] at hh
  omega

/-- On a shell site meeting both deep sites, absence of their joint would
force both neighbors to meet both deep sites, contradicting the rim edge. -/
theorem joint_of_shared (P : Patch) {i : S}
    (ha : P.graph (shell i) 8) (hb : P.graph (shell i) 9) : P.graph 8 9 := by
  by_contra hj
  have force (z w : V) (hw : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8)) (hiz : P.graph (shell i) z)
      (hn : ¬ P.graph z w) : P.graph (shell (i+1)) z := by
    obtain ⟨hc,hs⟩ := P.spoke_card i z w hw hiz
    have small : P.adjacent (shell i) z ⊆ {shell (i-1),shell (i+1)} := by
      intro v hv
      have hx := hs hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      rcases hx with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hn (Finset.mem_filter.mp hv).2.2)
    have eqs := Finset.eq_of_subset_of_card_le small (by
      rw [hc]
      simp [(three_distinct i).1])
    have hm : shell (i+1) ∈ P.adjacent (shell i) z := by rw [eqs]; simp
    exact P.symm _ _ (Finset.mem_filter.mp hm).2.2
  exact (P.rim_third i).2 ⟨⟨ha,force 8 9 (Or.inl ⟨rfl,rfl⟩) ha hj⟩,
    ⟨hb,force 9 8 (Or.inr ⟨rfl,rfl⟩) hb (fun h => hj (P.symm _ _ h))⟩⟩

theorem has_spoke (P : Patch) (z w : V) (hw : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8)) :
    ∃ i : S, P.graph (shell i) z := by
  by_contra! h
  have hc : 4 ≤ (Finset.univ.filter (P.graph z)).card := by
    rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact P.degree 0
    · exact P.degree 1
  have hs : (Finset.univ.filter (P.graph z)) ⊆ {w} := by
    intro v hv
    have hg := (Finset.mem_filter.mp hv).2
    rcases split_vertex v with ⟨i,rfl⟩ | rfl | rfl
    · exact False.elim (h i (P.symm _ _ hg))
    · rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact False.elim (P.loopless _ hg)
      · simp
    · rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp
      · exact False.elim (P.loopless _ hg)
  have hs' := Finset.card_le_card hs
  rw [Finset.card_singleton] at hs'
  omega

def color (P : Patch) (i : S) : Bool := decide (P.both i 8)

theorem color_zero (P : Patch) (i : S) : P.color i = false ↔ P.both i 9 := by
  have hh := P.rim_third i
  by_cases h : P.both i 8
  · simp [color,h,show ¬ P.both i 9 from fun h9 => hh.2 ⟨h,h9⟩]
  · simp [color,h,hh.1.resolve_left h]

theorem color_one (P : Patch) (i : S) : P.color i = true ↔ P.both i 8 := by simp [color]

theorem colors_present (P : Patch) : (∃ i, P.color i = true) ∧ (∃ i, P.color i = false) := by
  obtain ⟨a,ha⟩ := P.has_spoke 8 9 (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨b,hb⟩ := P.has_spoke 9 8 (Or.inr ⟨rfl,rfl⟩)
  constructor
  · rcases P.spoke_on_rim a 8 9 (Or.inl ⟨rfl,rfl⟩) ha with h | h
    · exact ⟨a-1,(P.color_one _).mpr h⟩
    · exact ⟨a,(P.color_one _).mpr h⟩
  · rcases P.spoke_on_rim b 9 8 (Or.inr ⟨rfl,rfl⟩) hb with h | h
    · exact ⟨b-1,(P.color_zero _).mpr h⟩
    · exact ⟨b,(P.color_zero _).mpr h⟩

theorem boundary_change (P : Patch) : ∃ i : S, P.color (i-1) ≠ P.color i := by
  by_contra! same
  have chain : ∀ n : Nat, P.color (Fin.ofNat 8 n) = P.color 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have step : Fin.ofNat 8 (n + 1) = Fin.ofNat 8 n + 1 := by
        exact (Fin.ofNat_add n (1 : Fin 8)).symm
      have he := same (Fin.ofNat 8 n + 1)
      simp only [add_sub_cancel_right] at he
      rw [step]
      exact he.symm.trans ih
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := P.colors_present
  have ea := chain a.val
  have eb := chain b.val
  have ca : Fin.ofNat 8 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have cb : Fin.ofNat 8 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  rw [ca,ha] at ea
  rw [cb,hb,←ea] at eb
  cases eb

theorem shared_iff (P : Patch) (i : S) :
    P.graph (shell i) 8 ∧ P.graph (shell i) 9 ↔ P.color (i-1) ≠ P.color i := by
  have endpoints (z w : V) (hz : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8)) :
      P.graph (shell i) z ↔ P.both (i-1) z ∨ P.both i z := by
    refine ⟨P.spoke_on_rim i z w hz,?_⟩
    rintro (h | h)
    · simpa only [sub_add_cancel] using h.2
    · exact h.1
  rw [endpoints 8 9 (Or.inl ⟨rfl,rfl⟩),endpoints 9 8 (Or.inr ⟨rfl,rfl⟩)]
  simp only [←P.color_one,←P.color_zero]
  cases P.color (i-1) <;> cases P.color i <;> decide

def caps (P : Patch) : Finset S := Finset.univ.filter fun i => P.color (i-1) ≠ P.color i

theorem joint (P : Patch) : P.graph 8 9 := by
  obtain ⟨i,hi⟩ := P.boundary_change
  have hh := (P.shared_iff i).mpr hi
  exact P.joint_of_shared hh.1 hh.2

theorem caps_card (P : Patch) : P.caps.card = 2 := by
  have he : P.caps.image shell = P.adjacent 8 9 := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      have hh := (P.shared_iff i).mpr (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.symm _ _ hh.1,P.symm _ _ hh.2⟩
    · intro hv
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hv
      rcases split_vertex v with ⟨i,rfl⟩ | rfl | rfl
      · have hi := (P.shared_iff i).mp ⟨P.symm _ _ ha,P.symm _ _ hb⟩
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
      · exact False.elim (P.loopless 8 ha)
      · exact False.elim (P.loopless 9 hb)
  have hc := P.incidence 8 9 P.joint
  have hnr : ¬ rimEdge 8 (8:V) 9 := by decide
  rw [ite_eq_right hnr] at hc
  have hinj : Function.Injective shell := fun _ _ h => Fin.ext (congrArg (fun v : V => v.val) h)
  rw [← Finset.card_image_of_injective P.caps hinj,he]
  exact hc

theorem touch_count (P : Patch) (v : Bool) : 3 ≤ (touches P.color v).card := by
  let z : V := if v then 8 else 9
  let w : V := if v then 9 else 8
  have hw : (z=8 ∧ w=9) ∨ (z=9 ∧ w=8) := by cases v <;> simp [z,w]
  have hc : 4 ≤ (Finset.univ.filter (P.graph z)).card := by
    cases v
    · exact P.degree 1
    · exact P.degree 0
  have hs : (Finset.univ.filter (P.graph z)) ⊆ (touches P.color v).image shell ∪ {w} := by
    intro x hx
    have hg := (Finset.mem_filter.mp hx).2
    rcases split_vertex x with ⟨i,rfl⟩ | rfl | rfl
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      have h := P.spoke_on_rim i z w hw (P.symm _ _ hg)
      cases v
      · exact h.imp (P.color_zero _).mpr (P.color_zero _).mpr
      · exact h.imp (P.color_one _).mpr (P.color_one _).mpr
    · rcases hw with ⟨hz,hw⟩ | ⟨hz,hw⟩
      · exact False.elim (P.loopless _ (hz ▸ hg))
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hw.symm)
    · rcases hw with ⟨hz,hw⟩ | ⟨hz,hw⟩
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hw.symm)
      · exact False.elim (P.loopless _ (hz ▸ hg))
  have ht := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_singleton] at ht
  have hinj : Function.Injective shell := fun _ _ h => Fin.ext (congrArg (fun v : V => v.val) h)
  rw [Finset.card_image_of_injective _ hinj] at ht
  omega

def rel (v b : Bool) : Bool := decide (b=v)

private theorem rel_ne (v a b : Bool) : rel v a ≠ rel v b ↔ a ≠ b := by
  cases v <;> cases a <;> cases b <;> decide

private theorem rel_is (v b : Bool) : rel v b = true ↔ b=v := by simp [rel]
private theorem rel_is_not (v b : Bool) : rel v b = false ↔ b=(!v) := by
  cases v <;> cases b <;> decide

/-- Both deep fans are entire consecutive intervals of the original rim.
The starting label and the name of the first deep site are recovered. -/
theorem two_runs (P : Patch) : ∃ k : S, ∃ l : Fin 5, ∀ i : S,
    (P.color (k+i) = P.color k ↔ i.val < l.val+2) := by
  obtain ⟨k,hk⟩ := P.boundary_change
  let v := P.color k
  let u (i : S) := rel v (P.color (k+i))
  have h0 : u 0 = true := by simp [u,rel,v]
  have step (i : S) : k+(i-1) = k+i-1 := by abel
  have e7 : k+7 = k-1 := by
    have each : ∀ j : S, j+7=j-1 := by decide +kernel
    exact each k
  have h7 : u 7 = false := by simp [u,rel,v,e7,hk]
  have hs : (switches u).card=2 := by
    change (Finset.univ.filter (fun i : S => rel v (P.color (k+(i-1))) ≠ rel v (P.color (k+i)))).card=2
    simp only [step,rel_ne]
    exact (shift_count k (fun j => P.color (j-1) ≠ P.color j)).trans P.caps_card
  have ht : 3≤(touches u true).card := by
    change 3≤(Finset.univ.filter (fun i : S =>
      rel v (P.color (k+(i-1)))=true ∨ rel v (P.color (k+i))=true)).card
    simp only [step,rel_is]
    exact (P.touch_count v).trans_eq (shift_count k (fun j => P.color (j-1)=v ∨ P.color j=v)).symm
  have hf : 3≤(touches u false).card := by
    change 3≤(Finset.univ.filter (fun i : S =>
      rel v (P.color (k+(i-1)))=false ∨ rel v (P.color (k+i))=false)).card
    simp only [step,rel_is_not]
    exact (P.touch_count (!v)).trans_eq
      (shift_count k (fun j => P.color (j-1)=(!v) ∨ P.color j=(!v))).symm
  obtain ⟨l,hl⟩ := normalized_shape u h0 h7 hs ht hf
  refine ⟨k,l,?_⟩
  intro i
  constructor
  · intro he
    have hh : u i = true := (rel_is _ _).mpr he
    exact of_decide_eq_true ((hl i).symm.trans hh)
  · intro h
    exact (rel_is _ _).mp ((hl i).trans (decide_eq_true h))

end Patch

theorem parameters {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) : Classification.GeneralCentralCoreActual.Parameters C 8 2 :=
  ⟨(C.b15_two_deep_full hB hd).2.2,hd⟩

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2)

abbrev original (a b : V) : Prop :=
  Classification.GeneralCentralCoreActual.graph C C.centralBoundary (parameters C hB hd) a b

def Chord : Prop := ∃ i j : S, original C hB hd (shell i) (shell j) ∧ ¬near i j

def chordless (hn : ¬Chord C hB hd) : Patch where
  graph := original C hB hd
  symm := Classification.GeneralCentralCoreActual.graph_symm C C.centralBoundary (parameters C hB hd)
  loopless := Classification.GeneralCentralCoreActual.graph_loop C C.centralBoundary (parameters C hB hd)
  shellEdges := by
    intro i j
    refine ⟨fun h => ?_,?_⟩
    · by_contra x
      exact hn ⟨i,j,h,x⟩
    · exact Classification.GeneralCentralCoreActual.graph_rim C C.centralBoundary (parameters C hB hd) _ _
  incidence := Classification.GeneralCentralCoreActual.graph_face_incidence C C.centralBoundary (parameters C hB hd)
  degree := Classification.GeneralCentralCoreActual.graph_deep_degree C C.centralBoundary (parameters C hB hd)

theorem true_caps (hn : ¬Chord C hB hd) :
    original C hB hd 8 9 ∧ (chordless C hB hd hn).caps.card = 2 :=
  ⟨(chordless C hB hd hn).joint,(chordless C hB hd hn).caps_card⟩

abbrev site : V ↪ Fin C.m :=
  Classification.GeneralCentralCoreActual.label C C.centralBoundary (parameters C hB hd)

def faceEnds (a b z : V) : Prop := ∃ f : VoronoiFace C.center,
  f.val = {site C hB hd a, site C hB hd b, site C hB hd z}

def FaceRows (k : S) (l : Fin 5) (first : Bool) : Prop :=
  (∀ j : S, faceEnds C hB hd (shell (k+j)) (shell (k+j+1))
       (if (if j.val < l.val+2 then first else !first) then 8 else 9)) ∧
  (∀ j : S, j=0 ∨ j.val=l.val+2 → faceEnds C hB hd (shell (k+j)) 8 9)

private theorem normalized_cuts : ∀ (j : S) (l : Fin 5),
    (decide ((j-1).val < l.val+2) != decide (j.val < l.val+2)) = true ↔
      j=0 ∨ j.val=l.val+2 := by decide +kernel

theorem physical_fan (hn : ¬Chord C hB hd) :
    ∃ (k : S) (l : Fin 5) (first : Bool), FaceRows C hB hd k l first ∧
      (Classification.GeneralCentralCoreActual.actualFaces C C.centralBoundary (parameters C hB hd)).card=10 := by
  let P := chordless C hB hd hn
  obtain ⟨k,l,hr⟩ := P.two_runs
  let v := P.color k
  have table (j : S) : Patch.rel v (P.color (k+j)) = decide (j.val < l.val+2) := by
    simp only [Patch.rel,v,propext (hr j)]
  have selected (j : S) : P.color (k+j) = if j.val < l.val+2 then v else !v := by
    by_cases h : j.val < l.val+2
    · rw [ite_eq_left h]
      exact (hr j).mpr h
    · rw [ite_eq_right h]
      apply (Patch.rel_is_not _ _).mp
      rw [table]
      simp [h]
  have face (a b z : V) (hab : P.graph a b) (hbz : P.graph b z) (hza : P.graph z a) :
      faceEnds C hB hd a b z :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face C.normalizedCover C.private_points
      hab hbz hza
  refine ⟨k,l,v,⟨?_,?_⟩,?_⟩
  · intro j
    rw [←selected]
    have he := (P.shellEdges (k+j) (k+j+1)).mpr (rim_step _)
    cases hc : P.color (k+j)
    · have ht := (P.color_zero _).mp hc
      exact face _ _ 9 he ht.2 (P.symm _ _ ht.1)
    · have ht := (P.color_one _).mp hc
      exact face _ _ 8 he ht.2 (P.symm _ _ ht.1)
  · intro j hj
    have hp := (normalized_cuts j l).mpr hj
    have hdif : P.color (k+j-1) ≠ P.color (k+j) := by
      intro eqc
      rw [←table,←table,show k+(j-1)=k+j-1 by abel,eqc] at hp
      simp at hp
    have hs := (P.shared_iff _).mpr hdif
    exact face _ _ _ hs.1 P.joint (P.symm _ _ hs.2)
  · have hc := Classification.GeneralCentralCoreActual.actual_faces_count C C.centralBoundary (parameters C hB hd)
    omega

end
end DiskCovering.N25.Lower.B15.DoubleFan.Central
