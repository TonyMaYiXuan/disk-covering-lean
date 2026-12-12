module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleOrientation
public import Mathlib.Data.Finset.Sort
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWordComplete
public import Mathlib.Data.ZMod.Basic
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
public import DiskCovering.Geometry.FiniteComplex.FiniteIncidenceCycle
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic
public import DiskCovering.Geometry.Circle.EmptyQuadrilateral
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Geometry.Basic.PlanePointAvoidance

@[expose] public section

section
/-! Consecutive members of an ordered subset of a finite circle.  The
definition retains the wrap from the largest label to the smallest. -/
namespace DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)

def cyclicBetween {b : ℕ} (a b' c : Fin b) : Prop :=
  (a<c ∧ c<b') ∨ (b'≤a ∧ (a<c ∨ c<b'))

instance {b : ℕ} (a b' c : Fin b) : Decidable (cyclicBetween a b' c) := by
  unfold cyclicBetween
  infer_instance

/-- If an oriented arc contains no member of an ordered subset in its
strict interior, its endpoints are consecutive in that subset's own
cyclic order. -/
theorem next_of_no_between {m b : ℕ} (v : Fin m ↪o Fin b)
    (i j : Fin m) (_hij : i≠j)
    (hgap : ∀ k : Fin m,¬cyclicBetween (v i) (v j) (v k)) :
    finRotate m i=j := by
  by_cases hi : i.val+1<m
  · let k : Fin m := ⟨i.val+1,hi⟩
    have hik : i<k := by change i.val< i.val+1; omega
    have hrot : finRotate m i=k := by
      apply Fin.ext
      rw [finRotate_val,Nat.mod_eq_of_lt hi]
    by_cases hkj : k=j
    · exact hrot.trans hkj
    · exfalso
      apply hgap k
      by_cases hij' : i<j
      · have hkj' : k<j := by
          have hkval : k.val≠j.val := fun h => hkj (Fin.ext h)
          change i.val<j.val at hij'
          change k.val<j.val
          dsimp [k] at hkval ⊢
          omega
        exact Or.inl ⟨v.strictMono hik,v.strictMono hkj'⟩
      · exact Or.inr ⟨v.monotone (le_of_not_gt hij'),Or.inl (v.strictMono hik)⟩
  · have hm : 0<m := Nat.zero_lt_of_lt i.isLt
    let z : Fin m := ⟨0,hm⟩
    have hlast : i.val+1=m := by have := i.isLt; omega
    have hrot : finRotate m i=z := by
      apply Fin.ext
      rw [finRotate_val,hlast,Nat.mod_self]
    by_cases hz : z=j
    · exact hrot.trans hz
    · exfalso
      apply hgap z
      have hzj : z<j := by
        have hzval : j.val≠0 := by intro he; exact hz (Fin.ext he.symm)
        change 0<j.val
        omega
      have hji : j≤ i := by change j.val≤ i.val; have := j.isLt; omega
      exact Or.inr ⟨v.monotone hji,Or.inr (v.strictMono hzj)⟩

theorem no_between_next {m b : ℕ} (v : Fin m ↪o Fin b)
    (i j : Fin m) : ¬cyclicBetween (v i) (v (finRotate m i)) (v j) := by
  intro h
  by_cases hi : i.val+1<m
  · have hnext : (finRotate m i).val=i.val+1 := by
      rw [finRotate_val,Nat.mod_eq_of_lt hi]
    have hlt : i<finRotate m i := by change i.val<_ ; omega
    have hvlt := v.strictMono hlt
    rcases h with ⟨hij,hjn⟩|⟨hni,_⟩
    · have hij' : i<j := v.lt_iff_lt.mp hij
      have hjn' : j<finRotate m i := v.lt_iff_lt.mp hjn
      change i.val<j.val at hij'
      change j.val<(finRotate m i).val at hjn'
      omega
    · exact not_le_of_gt hvlt hni
  · have hlast : i.val+1=m := by have := i.isLt; omega
    have hnext : (finRotate m i).val=0 := by rw [finRotate_val,hlast,Nat.mod_self]
    have hji : j≤ i := by change j.val≤ i.val; have := j.isLt; omega
    have hnj : finRotate m i≤j := by change _≤j.val; rw [hnext]; omega
    have hvji := v.monotone hji
    have hvnj := v.monotone hnj
    rcases h with ⟨hij,_⟩|⟨_,hij|hjn⟩
    · exact not_lt_of_ge hvji hij
    · exact not_lt_of_ge hvji hij
    · exact not_lt_of_ge hvnj hjn

end DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
end

section
/-!
# A ring edge coloring is determined by its F₂ vertex boundary

There is one precisely described exception: a nonzero constant change
can exchange two colors when those are the only colors present.  Three
distinct colors exclude that exception.  The theorem is independent of
geometry and of any chosen direction of the ring.
-/
namespace DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (rotate_predicate_complete)

open Function
open scoped BigOperators

def colorIndicator {A : Type*} [DecidableEq A] (a c : A) : ZMod 2 :=
  if a=c then 1 else 0

def colorBoundary {n : ℕ} {A : Type*} [DecidableEq A]
    (f : Fin n → A) (i : Fin n) (c : A) : ZMod 2 :=
  colorIndicator (f ((finRotate n).symm i)) c+colorIndicator (f i) c

theorem sum_pair_color {n : ℕ} {A : Type*} [DecidableEq A]
    (hn : 2≤n) (f : Fin n → A) (a : Fin n) (c : A) :
    (∑ i : Fin n,if (i=a ∨ finRotate n i=a) ∧ f i=c then (1 : ZMod 2) else 0)=
      colorBoundary f a c := by
  have hsplit (i : Fin n) :
      (if (i=a ∨ finRotate n i=a) ∧ f i=c then (1 : ZMod 2) else 0)=
        (if i=a then colorIndicator (f i) c else 0)+
        (if i=(finRotate n).symm a then colorIndicator (f i) c else 0) := by
    have hne : a≠(finRotate n).symm a := by
      intro h
      have hh := congrArg (finRotate n) h
      rw [Equiv.apply_symm_apply] at hh
      exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne hn a hh
    by_cases hia : i=a
    · have hne' : i≠(finRotate n).symm a := hia ▸ hne
      by_cases hic : f i=c
      · rw [ite_eq_left ⟨Or.inl hia, hic⟩, ite_eq_left hia, ite_eq_right hne', add_zero]
        simp only [colorIndicator, ite_eq_left hic]
      · rw [ite_eq_right (fun h => hic h.2), ite_eq_left hia, ite_eq_right hne', add_zero]
        simp only [colorIndicator, ite_eq_right hic]
    · by_cases hip : i=(finRotate n).symm a
      · have hrot : finRotate n i=a := by rw [hip, Equiv.apply_symm_apply]
        by_cases hic : f i=c
        · rw [ite_eq_left ⟨Or.inr hrot, hic⟩, ite_eq_right hia, ite_eq_left hip, zero_add]
          simp only [colorIndicator, ite_eq_left hic]
        · rw [ite_eq_right (fun h => hic h.2), ite_eq_right hia, ite_eq_left hip, zero_add]
          simp only [colorIndicator, ite_eq_right hic]
      · have hrot : finRotate n i≠a := fun h =>
          hip ((Equiv.symm_apply_apply _ i).symm.trans (congrArg (finRotate n).symm h))
        rw [ite_eq_right (fun h => h.1.elim hia hrot), ite_eq_right hia, ite_eq_right hip, add_zero]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,colorBoundary]
  exact add_comm _ _

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul]
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  rw [h2, zero_mul]

theorem color_eq_of_add_zero {a b : ZMod 2} (h : a+b=0) : a=b := by
  calc a = a + (b + b) := by rw [zmod2_add_self, add_zero]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

theorem colorBoundary_map {n : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A → B) (he : Function.Injective e) (f : Fin n → A) (i : Fin n) (c : A) :
    colorBoundary (fun j => e (f j)) i (e c)=colorBoundary f i c := by
  simp only [colorBoundary,colorIndicator,he.eq_iff]

theorem colorBoundary_precomp {n m : ℕ} {A : Type*} [DecidableEq A]
    (e : Fin n ≃ Fin m) (he : ∀ i,e (finRotate n i)=finRotate m (e i))
    (f : Fin m → A) (i : Fin n) (c : A) :
    colorBoundary (fun j => f (e j)) i c=colorBoundary f (e i) c := by
  have hp : e ((finRotate n).symm i)=(finRotate m).symm (e i) := by
    apply (finRotate m).injective
    rw [← he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [colorBoundary,hp]

theorem image_precomp_equiv {n m : ℕ} {A : Type*} [DecidableEq A]
    (e : Fin n ≃ Fin m) (f : Fin m → A) :
    Finset.univ.image (fun j => f (e j))=Finset.univ.image f := by
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩; exact ⟨e j,hj⟩
  · rintro ⟨j,hj⟩; exact ⟨e.symm j,by rw [Equiv.apply_symm_apply]; exact hj⟩

private theorem toggle_of_sum {a b c d : ZMod 2} (h : a+b=c+d) : a+c=b+d := by
  apply color_eq_of_add_zero
  calc (a + c) + (b + d) = (a + b) + (c + d) := by abel
    _ = (c + d) + (c + d) := by rw [h]
    _ = 0 := zmod2_add_self _

private theorem indicator_toggle_support {A : Type*} [DecidableEq A]
    {a b x y : A} (hab : a≠b)
    (h : ∀ c,colorIndicator a c+colorIndicator b c=
      colorIndicator x c+colorIndicator y c) : x=a ∨ x=b := by
  by_cases hxa : x=a
  · exact Or.inl hxa
  by_cases hxb : x=b
  · exact Or.inr hxb
  have hax : a≠x := Ne.symm hxa
  have hbx : b≠x := Ne.symm hxb
  have hxy : y=x := by
    by_contra hyx
    have hh := h x
    norm_num [colorIndicator,hax,hbx,hyx] at hh
  have hh := h a
  norm_num [colorIndicator,hab,Ne.symm hab,hxa,hxy] at hh

/-- Equal boundaries force the difference between the two one-color
vectors to be constant all the way around the original ring. -/
theorem color_toggle_constant {n : ℕ} {A : Type*} [DecidableEq A]
    (f g : Fin n → A)
    (hboundary : ∀ i c,colorBoundary f i c=colorBoundary g i c)
    (i j : Fin n) (c : A) :
    colorIndicator (f i) c+colorIndicator (g i) c=
      colorIndicator (f j) c+colorIndicator (g j) c := by
  have hstep (p : Fin n) :
      colorIndicator (f p) c+colorIndicator (g p) c=
        colorIndicator (f (finRotate n p)) c+colorIndicator (g (finRotate n p)) c := by
    have h := hboundary (finRotate n p) c
    simp only [colorBoundary,Equiv.symm_apply_apply] at h
    exact toggle_of_sum h
  have hprop := rotate_predicate_complete
    (fun p => colorIndicator (f i) c+colorIndicator (g i) c=
      colorIndicator (f p) c+colorIndicator (g p) c)
    (fun p hp => hp.trans (hstep p)) i rfl j
  exact hprop

/-- Three colors make the boundary representation injective.  In collar
applications the colors are original physical shell labels; this proves
all OOI faces at once from the actual OI pair equations. -/
theorem color_eq_of_boundary {n : ℕ} {A : Type*} [DecidableEq A]
    (f g : Fin n → A)
    (hthree : 3≤(Finset.univ.image f).card)
    (hboundary : ∀ i c,colorBoundary f i c=colorBoundary g i c) : f=g := by
  funext i
  by_contra hne
  have hsub : Finset.univ.image f⊆{f i,g i} := by
    intro x hx
    obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp hx
    have hs := indicator_toggle_support hne
      (fun c => color_toggle_constant f g hboundary i j c)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hs
  have hc := Finset.card_le_card hsub
  have hp : ({f i,g i} : Finset A).card=2 := by simp [hne]
  rw [hp] at hc
  omega

/-- The finite gate supplied by a generated outer-graph family.  It does
not assert source coverage or any continuous inequality. -/
def collarBoundaryCheck {n k : ℕ}
    (support : Fin k → Fin n) (color : Fin n → Fin k) : Bool :=
  decide (3≤(Finset.univ.image color).card ∧
    ∀ i j,colorBoundary color i j=colorBoundary support j i)

theorem collarBoundaryCheck_sound {n k : ℕ}
    (support : Fin k → Fin n) (color actual : Fin n → Fin k)
    (hc : collarBoundaryCheck support color=true)
    (ha : ∀ i j,colorBoundary actual i j=colorBoundary support j i) :
    color=actual := by
  have hh := of_decide_eq_true hc
  exact color_eq_of_boundary color actual hh.1
    (fun i j => (hh.2 i j).trans (ha i j).symm)


end DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
end

section
/-! Computable ranks in an ordered finite subset.  A proof of membership
only supplies the bound; the rank itself is the literal number of smaller
selected labels.  The inverse identities bind it to the sorted embedding.
-/
namespace DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (before_orderEmb)

def subsetOrder {b : ℕ} (S : Finset (Fin b)) : Fin S.card ↪o Fin b :=
  S.orderEmbOfFin rfl

theorem subsetOrder_mem {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) : subsetOrder S i∈S :=
  S.orderEmbOfFin_mem rfl i

theorem subsetOrder_image {b : ℕ} (S : Finset (Fin b)) :
    Finset.univ.image (subsetOrder S)=S := by
  rw [subsetOrder,Finset.image_orderEmbOfFin_univ]

def subsetRank {b : ℕ} (S : Finset (Fin b)) (a : Fin b) (ha : a∈S) : Fin S.card :=
  ⟨(S.filter (fun i => i.val<a.val)).card,by
    have hsub : S.filter (fun i => i.val<a.val)⊆S.erase a := by
      intro i hi
      have hh := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => by subst i; exact lt_irrefl _ hh.2,hh.1⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha] at h
    have hp : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
    change (S.filter (fun i => i.val<a.val)).card<S.card
    omega⟩

theorem subsetRank_order {b : ℕ} (S : Finset (Fin b)) (i : Fin S.card) :
    subsetRank S (subsetOrder S i) (subsetOrder_mem S i)=i := by
  apply Fin.ext
  exact before_orderEmb S rfl i

theorem subsetOrder_rank {b : ℕ} (S : Finset (Fin b)) (a : Fin b) (ha : a∈S) :
    subsetOrder S (subsetRank S a ha)=a := by
  have hm := ha
  rw [← subsetOrder_image S] at hm
  obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.mp hm
  rw [subsetRank_order]

end DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
end

section
/-! Restriction of a finite two-by-two incidence system to one complete
face component.  The restricted edges are exactly the original edges
incident to that component.  Both faces at such an edge remain in the
component, so its complete cyclic enumeration loses no transition. -/
namespace DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System
open DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence.System (edge_enumeration graph transitionEquiv transpose)
open DiskCovering.Geometry.FiniteComplex.FiniteTwoIncidence (System)
open DiskCovering.Geometry.Basic (length)

open SimpleGraph
open scoped Classical
noncomputable section

variable {F E : Type*} [Fintype F] [DecidableEq F]
  [Fintype E] [DecidableEq E] (S : System F E) (root : F)

abbrev ComponentFace := {f : F // S.graph.Reachable root f}
abbrev ComponentEdge := {e : E // ∃ f : (ComponentFace S) root, e∈S.incident f.val}

instance (priority := 1100) componentFaceFintype : Fintype ((ComponentFace S) root) :=
  @Subtype.fintype F _ (fun _ => Classical.propDecidable _) _

instance (priority := 1100) componentEdgeFintype : Fintype ((ComponentEdge S) root) :=
  @Subtype.fintype E _ (fun _ => Classical.propDecidable _) _

theorem component_edge_reachable (e : (ComponentEdge S) root) {g : F}
    (hg : e.val∈S.incident g) : S.graph.Reachable root g := by
  obtain ⟨f,hf⟩ := e.property
  by_cases hfg : f.val=g
  · exact hfg ▸ f.property
  · exact f.property.trans (show S.graph.Adj f.val g from ⟨hfg,e.val,hf,hg⟩).reachable

def componentIncident (f : (ComponentFace S) root) : Finset ((ComponentEdge S) root) :=
  Finset.univ.filter (fun e => e.val∈S.incident f.val)

@[simp] theorem mem_componentIncident (f : (ComponentFace S) root)
    (e : (ComponentEdge S) root) :
    e∈(componentIncident S) root f ↔ e.val∈S.incident f.val := by
  simp only [componentIncident,Finset.mem_filter,Finset.mem_univ,true_and]

theorem component_face_two (f : (ComponentFace S) root) :
    ((componentIncident S) root f).card=2 := by
  let eqv : {e : (ComponentEdge S) root // e∈(componentIncident S) root f} ≃
      {e : E // e∈S.incident f.val} := {
    toFun := fun e => ⟨e.val.val,((mem_componentIncident S) root f e.val).mp e.property⟩
    invFun := fun e => ⟨⟨e.val,⟨f,e.property⟩⟩,
      ((mem_componentIncident S) root f _).mpr e.property⟩
    left_inv := by intro e; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro e; apply Subtype.ext; rfl }
  have h := Fintype.card_congr eqv
  simp only [Fintype.card_coe] at h
  exact h.trans (S.face_two f.val)

theorem component_edge_two (e : (ComponentEdge S) root) :
    (Finset.univ.filter (fun f : (ComponentFace S) root =>
      e∈(componentIncident S) root f)).card=2 := by
  let A := Finset.univ.filter (fun f : (ComponentFace S) root =>
    e∈(componentIncident S) root f)
  let B := Finset.univ.filter (fun f : F => e.val∈S.incident f)
  let eqv : ↥A ≃ ↥B := {
    toFun := fun f => ⟨f.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((mem_componentIncident S) root f.val e).mp (Finset.mem_filter.mp f.property).2⟩⟩
    invFun := fun f => ⟨⟨f.val,(component_edge_reachable S) root e
      (Finset.mem_filter.mp f.property).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((mem_componentIncident S) root _ e).mpr (Finset.mem_filter.mp f.property).2⟩⟩
    left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := by intro f; apply Subtype.ext; rfl }
  have h := Fintype.card_congr eqv
  simp only [Fintype.card_coe] at h
  exact h.trans (S.edge_two e.val)

def componentSystem : System ((ComponentFace S) root) ((ComponentEdge S) root) where
  incident := (componentIncident S) root
  face_two := (component_face_two S) root
  edge_two := (component_edge_two S) root
  one_shared := by
    intro f g hfg e hef heg d hdf hdg
    apply Subtype.ext
    exact S.one_shared f.val g.val (fun h => hfg (Subtype.ext h)) e.val
      (((mem_componentIncident S) root f e).mp hef)
      (((mem_componentIncident S) root g e).mp heg) d.val
      (((mem_componentIncident S) root f d).mp hdf)
      (((mem_componentIncident S) root g d).mp hdg)

theorem component_adj (f g : (ComponentFace S) root) :
    ((componentSystem S) root).graph.Adj f g ↔ S.graph.Adj f.val g.val := by
  constructor
  · rintro ⟨hne,e,hef,heg⟩
    exact ⟨fun h => hne (Subtype.ext h),e.val,
      ((mem_componentIncident S) root f e).mp hef,
      ((mem_componentIncident S) root g e).mp heg⟩
  · rintro ⟨hne,e,hef,heg⟩
    let ee : (ComponentEdge S) root := ⟨e,⟨f,hef⟩⟩
    exact ⟨fun h => hne (congrArg Subtype.val h),ee,
      ((mem_componentIncident S) root f ee).mpr hef,
      ((mem_componentIncident S) root g ee).mpr heg⟩

theorem component_reachable {a b : F} (p : S.graph.Walk a b) :
    ∀ (ha : S.graph.Reachable root a) (hb : S.graph.Reachable root b),
      ((componentSystem S) root).graph.Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => intro ha hb; exact SimpleGraph.Reachable.rfl
  | @cons a c b hac p ih =>
      intro ha hb
      have hc : S.graph.Reachable root c := ha.trans hac.reachable
      exact (((component_adj S) root ⟨a,ha⟩ ⟨c,hc⟩).mpr hac).reachable.trans (ih hc hb)

theorem component_connected : ((componentSystem S) root).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root,SimpleGraph.Reachable.rfl⟩,?_⟩
  intro f
  obtain ⟨p⟩ := f.property
  exact (component_reachable S) root p SimpleGraph.Reachable.rfl f.property

def componentCycle : DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.Enumeration ((componentSystem S) root).transpose.graph :=
  Classical.choice (((componentSystem S) root).edge_enumeration ((component_connected S) root))

def componentFaceEquiv : Fin ((componentCycle S) root).length ≃ (ComponentFace S) root :=
  ((componentSystem S) root).transitionEquiv ((componentCycle S) root)

end
end DiskCovering.N27.Lower.Geometry.FiniteTwoIncidence.System
end

section
/-! Two simultaneous capacity bounds for each physical owner.

The same actual direction belongs to an edge cap and to its owner's
common cap.  Intersecting these sets and grouping by the original owner
label proves any nonnegative convex mixture of the two bounds.  Repeated
supports need not be consecutive and no oriented shell order is assumed. -/
namespace DiskCovering.N27.Lower.Geometry.MixedCircularCaps
open Set MeasureTheory DiskCovering.Geometry.FiniteComplex.FiniteCircularCaps
open scoped BigOperators
noncomputable section

theorem mixed_budget {Edge Owner : Type*} [DecidableEq Owner]
    (edges : Finset Edge) (owner : Edge → Owner)
    (edgeCenter edgeWidth : Edge → ℝ) (ownerCenter ownerWidth mix : Owner → ℝ)
    (hec : ∀ i ∈ edges, edgeCenter i ∈ Icc (0 : ℝ) 1)
    (hew : ∀ i ∈ edges, edgeWidth i ∈ Icc (0 : ℝ) 1)
    (hoc : ∀ o ∈ edges.image owner, ownerCenter o ∈ Icc (0 : ℝ) 1)
    (how : ∀ o ∈ edges.image owner, ownerWidth o ∈ Icc (0 : ℝ) 1)
    (hmix : ∀ o ∈ edges.image owner, mix o ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ x ∈ Icc (0 : ℝ) 1, ∃ i ∈ edges,
      PeriodicCap (edgeCenter i) (edgeWidth i) x ∧
        PeriodicCap (ownerCenter (owner i)) (ownerWidth (owner i)) x) :
    1 ≤ ∑ o ∈ edges.image owner,
      ((1 - mix o) * ∑ i ∈ edges.filter (fun i => owner i = o), edgeWidth i +
        mix o * ownerWidth o) := by
  classical
  let edgeSet (o : Owner) : Set ℝ :=
    ⋃ i ∈ edges.filter (fun i => owner i = o), cap (edgeCenter i) (edgeWidth i)
  let ownerSet (o : Owner) : Set ℝ :=
    cap (ownerCenter o) (ownerWidth o) ∩ edgeSet o
  have edgeSet_sub (o : Owner) : edgeSet o ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hiMem, hiCap⟩ := mem_iUnion.mp hi
    exact cap_subset_unit _ _ hiCap
  have ownerSet_sub (o : Owner) : ownerSet o ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => cap_subset_unit _ _ hx.1
  have hfinite {S : Set ℝ} (hS : S ⊆ Icc (0 : ℝ) 1) : volume S ≠ ⊤ :=
    measure_ne_top_of_subset hS (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hwhole : Icc (0 : ℝ) 1 = ⋃ o ∈ edges.image owner, ownerSet o := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, he, ho⟩ := hcover x hx
      have hoi : owner i ∈ edges.image owner := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      refine mem_iUnion.mpr ⟨owner i, mem_iUnion.mpr ⟨hoi, ?_⟩⟩
      refine ⟨periodicCap_mem (hoc _ hoi) (how _ hoi) hx ho, ?_⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hi, rfl⟩, periodicCap_mem (hec _ hi) (hew _ hi) hx he⟩⟩
    · intro hx
      obtain ⟨o, ho⟩ := mem_iUnion.mp hx
      obtain ⟨hoMem, hx⟩ := mem_iUnion.mp ho
      exact ownerSet_sub o hx
  have howner (o : Owner) (ho : o ∈ edges.image owner) :
      volume.real (ownerSet o) ≤ ownerWidth o := by
    calc
      _ ≤ volume.real (cap (ownerCenter o) (ownerWidth o)) :=
        measureReal_mono inter_subset_left (hfinite (cap_subset_unit _ _))
      _ ≤ _ := cap_length_le (hoc o ho) (how o ho)
  have hedge (o : Owner) : volume.real (ownerSet o) ≤
      ∑ i ∈ edges.filter (fun i => owner i = o), edgeWidth i := by
    calc
      _ ≤ volume.real (edgeSet o) :=
        measureReal_mono inter_subset_right (hfinite (edgeSet_sub o))
      _ ≤ ∑ i ∈ edges.filter (fun i => owner i = o),
          volume.real (cap (edgeCenter i) (edgeWidth i)) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun i hi => cap_length_le
        (hec i (Finset.mem_filter.mp hi).1) (hew i (Finset.mem_filter.mp hi).1))
  calc
    1 = volume.real (Icc (0 : ℝ) 1) := by norm_num
    _ = volume.real (⋃ o ∈ edges.image owner, ownerSet o) := by rw [hwhole]
    _ ≤ ∑ o ∈ edges.image owner, volume.real (ownerSet o) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro o ho
      calc
        volume.real (ownerSet o) =
            (1 - mix o) * volume.real (ownerSet o) +
              mix o * volume.real (ownerSet o) := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hedge o) (by linarith [(hmix o ho).2]))
          (mul_le_mul_of_nonneg_left (howner o ho) (hmix o ho).1)

end
end DiskCovering.N27.Lower.Geometry.MixedCircularCaps
end

section
/-! A point in the middle of a long omitted interval cannot belong to
any periodically repeated cap centered in the complementary interval.
The real lifts and every integer translate are included explicitly. -/
namespace DiskCovering.N27.Lower.Geometry.PeriodicGap
open DiskCovering.Geometry.Basic (length)

theorem no_cap {period left length radius phase : ℝ}
    (hp : 0 < period) (_hr : 0 ≤ radius) (hgap : 2*radius < length)
    (hphase : left+length ≤ phase ∧ phase ≤ left+period) :
    ¬ ∃ k : ℤ, |(left+length/2)-(phase+(k : ℝ)*period)| ≤ radius := by
  rintro ⟨k,hk⟩
  have hlo := (abs_le.mp hk).1
  have hhi := (abs_le.mp hk).2
  by_cases hnonneg : 0 ≤ k
  · have hz : (0 : ℝ) ≤ k := by exact_mod_cast hnonneg
    have hm := mul_nonneg hz hp.le
    linarith [hphase.1]
  · have hz : (k : ℝ) ≤ -1 := by
      exact_mod_cast (show k ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_right hz hp.le
    linarith [hphase.2]

end DiskCovering.N27.Lower.Geometry.PeriodicGap
end

section
/-!
A genuine embedded four-cycle has an internal diagonal.  This is a small
algebraic statement, including concave quadrilaterals.  There is no convexity
assumption and no winding-number oracle.  Alternating orientation signs would
make one pair of disjoint actual edges cross in their strict interiors.
-/
namespace DiskCovering.N27.Lower.Geometry.QuadrilateralOrientation
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Basic (blend cross vadd vsmul vsub)
noncomputable section

private theorem straddle_parameter {u v : ℝ} (h : u*v<0) :
    u-v≠0 ∧ 0< -v/(u-v) ∧ -v/(u-v)<1 := by
  have hu : u≠0 := by intro he; rw [he,zero_mul] at h; exact (lt_irrefl 0 h)
  have hv : v≠0 := by intro he; rw [he,mul_zero] at h; exact (lt_irrefl 0 h)
  by_cases hp : 0<u
  · have hn : v<0 := by
      by_contra hn
      have hm := mul_nonneg hp.le (le_of_not_gt hn)
      linarith
    have hd : 0<u-v := by linarith
    refine ⟨ne_of_gt hd,div_pos (neg_pos.mpr hn) hd,?_⟩
    apply (div_lt_iff₀ hd).mpr
    linarith
  · have hn : u<0 := lt_of_le_of_ne (le_of_not_gt hp) hu
    have hvp : 0<v := by
      by_contra hh
      have hm := mul_nonneg_of_nonpos_of_nonpos hn.le (le_of_not_gt hh)
      linarith
    have hd : 0<v-u := by linarith
    have hd' : u-v≠0 := by linarith
    have he : -v/(u-v)=v/(v-u) := by field_simp; ring
    refine ⟨hd',?_,?_⟩ <;> rw [he]
    · exact div_pos hvp hd
    · apply (div_lt_iff₀ hd).mpr
      linarith

/-- Strict opposite-side tests produce one common point in both open segments.
The parameters use the repository convention `blend t a b = t*a+(1-t)*b`. -/
theorem proper_crossing {a b c d : Point}
    (hab : orient a b c*orient a b d<0)
    (hcd : orient c d a*orient c d b<0) :
    ∃ s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s a b=blend t c d := by
  have hs := straddle_parameter hcd
  have ht := straddle_parameter hab
  refine ⟨-orient c d b/(orient c d a-orient c d b),
    -orient a b d/(orient a b c-orient a b d),hs.2.1,hs.2.2,ht.2.1,ht.2.2,?_⟩
  apply Prod.ext <;> dsimp [blend,vadd,vsmul]
  · field_simp [hs.1,ht.1]
    dsimp [orient,cross,vsub]
    ring
  · field_simp [hs.1,ht.1]
    dsimp [orient,cross,vsub]
    ring

/-- Four possibilities, retaining actual labels.  The first two use diagonal
ac; the last two use diagonal bd.  Every branch orients both triangles
positively, so the existing fill-and-screen theorem applies verbatim. -/
def PositiveFrame (a b c d : Point) : Prop :=
  (0<orient a b c ∧ 0<orient a c d) ∨
  (0<orient a d c ∧ 0<orient a c b) ∨
  (0<orient b c d ∧ 0<orient b d a) ∨
  (0<orient b a d ∧ 0<orient b d c)

theorem positiveFrame_of_noncrossing {a b c d : Point}
    (ha : orient a b c≠0) (hb : orient b c d≠0)
    (hc : orient c d a≠0) (hd : orient d a b≠0)
    (habcd : ¬∃s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s a b=blend t c d)
    (hbcda : ¬∃s t : ℝ, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ blend s b c=blend t d a) :
    PositiveFrame a b c d := by
  have hca : orient a c d=orient c d a := orient_cyclic a c d
  have hdb : orient b d a=orient d a b := orient_cyclic b d a
  have hadc : orient a d c= -orient c d a := by dsimp [orient,cross,vsub]; ring
  have hacb : orient a c b= -orient a b c := by dsimp [orient,cross,vsub]; ring
  have hbad : orient b a d= -orient d a b := by dsimp [orient,cross,vsub]; ring
  have hbdc : orient b d c= -orient b c d := by dsimp [orient,cross,vsub]; ring
  have habd : orient a b d=orient d a b := (orient_cyclic a b d).trans hdb
  have hcdb : orient c d b=orient b c d := (orient_cyclic b c d).symm
  have hbca : orient b c a=orient a b c := by rw [← orient_cyclic]
  have hdac : orient d a c=orient c d a := (orient_cyclic d a c).trans hca
  unfold PositiveFrame
  rw [hca,hdb,hadc,hacb,hbad,hbdc]
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc <;>
    rcases lt_or_gt_of_ne hd with hd | hd
  all_goals first
    | exact Or.inl ⟨ha,hc⟩
    | exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hb,hd⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))
    | exact False.elim (habcd (proper_crossing
        (by rw [habd]; exact mul_neg_of_neg_of_pos ha hd)
        (by rw [hcdb]; exact mul_neg_of_pos_of_neg hc hb)))
    | exact False.elim (habcd (proper_crossing
        (by rw [habd]; exact mul_neg_of_pos_of_neg ha hd)
        (by rw [hcdb]; exact mul_neg_of_neg_of_pos hc hb)))
    | exact False.elim (hbcda (proper_crossing
        (by rw [hbca]; exact mul_neg_of_neg_of_pos hb ha)
        (by rw [hdac]; exact mul_neg_of_pos_of_neg hd hc)))
    | exact False.elim (hbcda (proper_crossing
        (by rw [hbca]; exact mul_neg_of_pos_of_neg hb ha)
        (by rw [hdac]; exact mul_neg_of_neg_of_pos hd hc)))


end
end DiskCovering.N27.Lower.Geometry.QuadrilateralOrientation
end

section
/-!
The complete frontier of a finite union of original positive triangles is
contained in the union of its uncancelled edges.  The finitely many vertex
exceptions in `triangleUnion_frontier_edge` are removed by planar finite
line avoidance; no winding or Jordan assumption enters the conclusion.
-/

namespace DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier
open DiskCovering.Geometry.Basic.VoronoiFaceFrontier (triangleUnion triangleUnion_frontier_edge triangleUnion_isCompact)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (blend)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.PlaneTriangleTopology DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.RadialNormalization
open scoped Classical
noncomputable section

def edgeTrace {m : ℕ} (centers : Fin m → Point)
    (edges : Finset (Fin m × Fin m)) : Set Point :=
  {p | ∃ e ∈ edges, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t (centers e.1) (centers e.2)}

theorem edgeTrace_isCompact {m : ℕ} (centers : Fin m → Point)
    (edges : Finset (Fin m × Fin m)) : IsCompact (edgeTrace centers edges) := by
  induction edges using Finset.induction_on with
  | empty => simp [edgeTrace]
  | @insert e edges he ih =>
    have heq : edgeTrace centers (insert e edges) =
        (fun t : ℝ => blend t (centers e.1) (centers e.2)) '' Set.Icc 0 1 ∪
          edgeTrace centers edges := by
      ext p
      constructor
      · rintro ⟨f,hf,t,ht,ht1,hp⟩
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact Or.inl ⟨t,⟨ht,ht1⟩,hp.symm⟩
        · exact Or.inr ⟨f,hf,t,ht,ht1,hp⟩
      · rintro (⟨t,ht,hp⟩ | ⟨f,hf,t,ht,ht1,hp⟩)
        · exact ⟨e,Finset.mem_insert_self _ _,t,ht.1,ht.2,hp.symm⟩
        · exact ⟨f,Finset.mem_insert_of_mem hf,t,ht,ht1,hp⟩
    rw [heq]
    exact (isCompact_Icc.image (by fun_prop [blend])).union ih

theorem triangleUnion_meets_interior_open {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (faces : Finset (VoronoiFace centers)) {V : Set Point} (hV : IsOpen V)
    {p : Point} (hpV : p ∈ V) (hp : p ∈ triangleUnion faces) :
    (interior (triangleUnion faces) ∩ V).Nonempty := by
  obtain ⟨f,hf,hpf⟩ := hp
  have harea : 0 < orient (centers ((positiveTriangle f).a)) (centers (positiveTriangle f).b)
      (centers (positiveTriangle f).c) := positiveTriangle_positive h f
  obtain ⟨q,hq,hqV⟩ := strictTriangle_meets_open harea hV hpV hpf
  exact ⟨q,strict_mem_interior harea (fun _ h => ⟨f,hf,h⟩) hq,hqV⟩

/-- Full frontier inclusion, including original sites.  All geometric
objects in this theorem use the original finite face family. -/
theorem triangleUnion_frontier_subset_trace {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (hunit : ∀ i, inUnitDisk (centers i)) (faces : Finset (VoronoiFace centers)) :
    frontier (triangleUnion faces) ⊆ edgeTrace centers (boundaryEdges faces (fun f => directedEdges (positiveTriangle f))) := by
  let K := triangleUnion faces
  let S := edgeTrace centers (boundaryEdges faces (fun f => directedEdges (positiveTriangle f)))
  have hK : IsClosed K := (triangleUnion_isCompact h hunit faces).isClosed
  have hS : IsClosed S := (edgeTrace_isCompact centers _).isClosed
  intro p hp
  by_contra hpS
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl p hpS
  let D : Set Point := Set.Ioo (p.1-ε) (p.1+ε) ×ˢ Set.Ioo (p.2-ε) (p.2+ε)
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hpD : p ∈ D := by
    change (p.1-ε < p.1 ∧ p.1 < p.1+ε) ∧ (p.2-ε < p.2 ∧ p.2 < p.2+ε)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hDsub : D ⊆ Sᶜ := by
    intro q hq
    apply hball
    change dist q p < ε
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  have hblend : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → blend t x y ∈ D := by
    intro x hx y hy t ht ht1
    have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht1
    have h1 := (convex_Ioo (p.1-ε) (p.1+ε)) hx.1 hy.1 ht h0 (by ring : t + (1-t) = 1)
    have h2 := (convex_Ioo (p.2-ε) (p.2+ε)) hx.2 hy.2 ht h0 (by ring : t + (1-t) = 1)
    exact ⟨by simpa [blend, smul_eq_mul] using h1,
      by simpa [blend, smul_eq_mul] using h2⟩
  have hpK : p ∈ K := by
    have h := hp.1
    rwa [hK.closure_eq] at h
  have hseed := triangleUnion_meets_interior_open h faces hD hpD hpK
  have hDK : D ⊆ K := by
    apply open_convex_subset_of_frontier_avoids centers hK hD hblend hseed
    intro q hq hn hqD
    obtain ⟨e,he,t,ht,ht1,hqt⟩ := triangleUnion_frontier_edge h hunit faces hq hn
    exact hDsub hqD ⟨e,he,t,ht.le,ht1.le,hqt⟩
  exact hp.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hD.mem_nhds hpD) hDK))

end
end DiskCovering.N27.Lower.Geometry.VoronoiFaceFrontier
end

section
/-! Relabeling a finite collar preserves its color-boundary gate and its
complete OI adjacency relation.  Vertex and edge maps are kept distinct;
in a reflected circle an edge is indexed at the opposite endpoint. -/
namespace DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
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
    apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.pair_index_injective hn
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


end DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles
end
