module

public import DiskCovering.N29.Lower.Residual.Annulus
meta import DiskCovering.N29.Lower.Residual.Annulus

@[expose] public section

/-! Reconstruction of the seventeen SOO triangles from the common
thirteen-face core, the nine exterior SSO faces, and incidence at actual
mixed edges. The annular side assignment is initially arbitrary. -/
namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification
open scoped BigOperators
abbrev Site := Fin 29
abbrev I := Fin 17

def prev (t : I) := t-1
def rimEdge (t : I) : Finset Site := {ownerSlot t,ownerSlot (next t)}
def spoke (x : Site) (t : I) : Finset Site := {x,ownerSlot t}
def side (a : Site) (t : I) := insert a (rimEdge t)
def allFaces (m : Mark) := Finset.univ.image (slots m)
def core (m : Mark) := (allFaces m).filter (fun f => (f.filter fun x => 12≤x.val).card≤1)

def sideShell (m : Mark) (t : I) : Site :=
  shell ⟨(((List.range 9).find? (fun j =>
    let k : Fin 9 := ⟨j%9,Nat.mod_lt _ (by decide)⟩
    decide (shellStart (assigned m) k≤t.val ∧ t.val<shellStart (assigned m) k+assigned m k))).getD 0)%9,
    Nat.mod_lt _ (by decide)⟩

def bits (a b x : Site) : ℕ := (if a=x then 1 else 0)+(if b=x then 1 else 0)

theorem side_valid : ∀ m t,(sideShell m t).val<12 := by native_decide
theorem side_table : ∀ m,allFaces m=core m∪Finset.univ.image (fun t => side (sideShell m t) t) := by
  native_decide
theorem core_size : ∀ m,(core m).card=22 := by native_decide
theorem core_spoke : ∀ m t x,x.val<12 →
    (((core m).filter (fun f => spoke x t⊆f)).card+bits (sideShell m (prev t)) (sideShell m t) x)%2=0 := by
  native_decide
theorem spread : ∀ m t, ∃ u v,sideShell m t≠sideShell m u ∧ sideShell m t≠sideShell m v ∧
    sideShell m u≠sideShell m v := by native_decide
theorem side_unique : ∀ (a b : Site) (t u : I),a.val<12 → b.val<12 →
    side a t=side b u → t=u := by native_decide
theorem side_outside : ∀ m a t,a.val<12 → side a t∉core m := by native_decide
theorem spoke_side : ∀ (x a : Site) (t u : I),x.val<12 → a.val<12 →
    (spoke x t⊆side a u ↔ (u=prev t ∨ u=t) ∧ a=x) := by native_decide
theorem different : ∀ t : I, prev t≠t := by native_decide

theorem side_count (S : I → Site) (inner : ∀ t,(S t).val<12) (x : Site) (hx : x.val<12) (t : I) :
    ((Finset.univ.image (fun u => side (S u) u)).filter (fun f => spoke x t⊆f)).card =
      bits (S (prev t)) (S t) x := by
  classical
  let E := fun u => side (S u) u
  have inj : Function.Injective E := fun i j h => side_unique _ _ _ _ (inner i) (inner j) h
  let N := (({prev t,t} : Finset I).filter (fun u => S u=x))
  have F : (Finset.univ.image E).filter (fun f => spoke x t⊆f)=N.image E := by
    ext f
    constructor
    · intro h
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨pair,eq⟩ := (spoke_side x (S u) t u hx (inner u)).mp hs
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨by simpa using pair,eq⟩,rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨pair,eq⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,
        (spoke_side x (S u) t u hx (inner u)).mpr ⟨by simpa using pair,eq⟩⟩
  change ((Finset.univ.image E).filter _).card=_
  rw [F,Finset.card_image_of_injective _ inj]
  by_cases a : S (prev t)=x <;> by_cases b : S t=x <;>
    simp [N,bits,Finset.filter_insert,Finset.filter_singleton,a,b,different t]

theorem prev_chain (p : I → Prop) (localEq : ∀ t,p (prev t) ↔ p t) (t u : I) :
    p t ↔ p u := by
  have base (k : ℕ) (hk : k<17) : p 0 ↔ p ⟨k,hk⟩ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq : prev (⟨k+1,hk⟩ : I)=⟨k,by omega⟩ := by
        apply Fin.ext
        simp only [prev,Fin.sub_def,Fin.val_mk]
        omega
      exact (ih (by omega)).trans (by simpa only [eq] using localEq (⟨k+1,hk⟩ : I))
  exact (base t.val t.isLt).symm.trans (base u.val u.isLt)

/-- Parity of every mixed spoke propagates agreement with the expected
assignment around the entire outer 17-cycle. Three distinct shell labels
exclude simultaneous complementary assignments. -/
theorem unique (m : Mark) (S : I → Site) (_inner : ∀ t,(S t).val<12)
    (even : ∀ x : Site,x.val<12 → ∀ t,
      (((core m).filter (fun f => spoke x t⊆f)).card+bits (S (prev t)) (S t) x)%2=0) :
    S=sideShell m := by
  let v := sideShell m
  have agree (x : Site) (hx : x.val<12) (t u : I) :
      (S t=x ↔ v t=x) ↔ (S u=x ↔ v u=x) := by
    refine prev_chain (fun k => S k = x ↔ v k = x) ?_ t u
    intro k
    have H := even x hx k
    have K := core_spoke m k x hx
    change (_+bits (v (prev k)) (v k) x)%2=0 at K
    by_cases a : S (prev k)=x <;> by_cases b : S k=x <;>
      by_cases c : v (prev k)=x <;> by_cases d : v k=x <;>
      simp [bits,a,b,c,d] at H K ⊢ <;> omega
  funext t
  by_contra bad
  obtain ⟨u,w,tu,tw,uw⟩ := spread m t
  have forced (k : I) (neq : v t≠v k) : S k=v t := by
    by_contra different
    have ok : S k=v t ↔ v k=v t := ⟨fun ex => (different ex).elim,fun ex => (neq ex.symm).elim⟩
    exact bad (((agree (v t) (side_valid m t) t k).mpr ok).mpr rfl)
  have su := forced u tu
  have sw := forced w tw
  have badU : S u≠v u := by simpa only [su] using tu
  have ok : S w=v u ↔ v w=v u :=
    ⟨fun ex => (tu (sw.symm.trans ex)).elim,fun ex => (uw ex.symm).elim⟩
  exact badU (((agree (v u) (side_valid m u) u w).mpr ok).mpr rfl)

/-- All remaining physical faces are forced, provided each original
boundary edge has a face with one non-owner third vertex. The caller
does not choose its shell row, give a shell order at outer faces, or
supply any of the seventeen target side triangles. -/
theorem reconstruct (m : Mark) (F : Finset (Finset Site)) (size : F.card=39)
    (known : core m⊆F)
    (boundary : ∀ t,∃ a : Site,a.val<12 ∧ side a t∈F)
    (even : ∀ x : Site,x.val<12 → ∀ t,((F.filter (fun f => spoke x t⊆f)).card)%2=0) :
    F=allFaces m := by
  classical
  choose S inner H using boundary
  let E := fun t => side (S t) t
  let T := Finset.univ.image E
  have inj : Function.Injective E := fun i j h => side_unique _ _ _ _ (inner i) (inner j) h
  have ds : Disjoint (core m) T := by
    apply Finset.disjoint_left.mpr
    intro f hf hT
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hT
    exact side_outside m (S t) t (inner t) hf
  have eq : core m ∪ T=F := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset known
      intro f hf
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hf
      exact H t
    · rw [Finset.card_union_of_disjoint ds,core_size,size]
      simp [T,Finset.card_image_of_injective _ inj]
  have force := unique m S inner (by
    intro x hx t
    have ent := even x hx t
    rw [←eq,Finset.filter_union,Finset.card_union_of_disjoint
      (ds.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at ent
    change (_+(((Finset.univ.image (fun u => side (S u) u)).filter _).card))%2=0 at ent
    rwa [side_count S inner x hx t] at ent)
  rw [←eq,side_table]
  simp only [T,E,force]

end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
