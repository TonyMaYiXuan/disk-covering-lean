module

public import DiskCovering.N30.Lower.B18.Planar.ActiveCycle
meta import DiskCovering.N30.Lower.B18.Planar.ActiveCycle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.ArcOrder
open Fin.NatCast

variable {n : Nat} [NeZero n]

def arc (A : Finset (Fin n)) (p q : Fin n) : List (Fin n) :=
  (((List.range n).map fun j : ℕ => p+(j : Fin n)).filter
    fun v => decide (v∈A ∧ DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between p q v))

def successive {α : Type} : List α → List (α × α)
  | a::b::rest => (a,b)::successive (b::rest)
  | _ => []

private def checked (A : Finset (Fin n)) : Bool := decide (∀ p q : Fin n, p∈A → q∈A → p≠q →
  (successive (arc A p q)).all (fun e=>decide (({e.1,e.2}:Finset _)∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.pairs A))=true ∧
  (∀ v : Fin n, v∈arc A p q ↔ v∈A ∧ DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between p q v))

private theorem all_checked10 : (Finset.univ : Finset (Fin 10)).powerset.checkAll checked=true := by native_decide
private theorem all_checked11 : (Finset.univ : Finset (Fin 11)).powerset.checkAll checked=true := by native_decide

private theorem all_checked (sizes : n=10 ∨ n=11) :
    (Finset.univ : Finset (Fin n)).powerset.checkAll checked=true := by
  rcases sizes with rfl|rfl
  · convert all_checked10
  · convert all_checked11

theorem walk (sizes : n=10 ∨ n=11) (A : Finset (Fin n)) (p q : Fin n) (hp : p∈A) (hq : q∈A) (ne : p≠q) :
    (∀ i j : Fin n, (i,j)∈successive (arc A p q) → ({i,j}:Finset _)∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.pairs A) ∧
    (∀ v : Fin n, v∈arc A p q ↔ v∈A ∧ DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between p q v) := by
  have all := (Finset.checkAll_eq_true _ _).mp (all_checked sizes) A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  unfold checked at all
  obtain ⟨edges,mem⟩ := of_decide_eq_true all p q hp hq ne
  exact ⟨fun i j valid => of_decide_eq_true (List.all_eq_true.mp edges (i,j) valid),mem⟩

private theorem intervals (sizes : n=10 ∨ n=11) : ∀ p q v : Fin n,p≠q →
    (DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between p q v → v≠p ∧ v≠q) ∧
    (v≠p → v≠q → DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between p q v ∨ DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.between q p v) := by
  rcases sizes with rfl|rfl <;> native_decide

private theorem constant {α : Type} (flag : α → Prop) (L : List α)
    (localEq : ∀ x y, (x,y)∈successive L → (flag x ↔ flag y)) :
    ∀ x∈L, ∀ y∈L, flag x ↔ flag y := by
  revert localEq
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b t =>
      intro step
      have tail := ih (fun x y h=>step x y (List.mem_cons_of_mem _ h))
      have ab := step a b (by simp [successive])
      have atHead (v : α) (hv : v∈a::b::t) : flag a ↔ flag v := by
        rcases List.mem_cons.mp hv with rfl|later
        · exact Iff.rfl
        · exact ab.trans (tail b (by simp) v later)
      exact fun x hx y hy => (atHead x hx).symm.trans (atHead y hy)

variable (A X Y : Finset (Fin n))

/-- After cutting the active circle at the two common shell vertices, every private
vertex on one open arc has the same deep neighbor. -/
theorem monochrome (size : n=10 ∨ n=11) {p q : Fin n} (pq : p≠q) (cover : X∪Y=A)
    (ports : X∩Y={p,q}) (colour : ∀ e∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.pairs A, e⊆X ∨ e⊆Y) :
    (∀ v∈arc A p q, v∈X) ∨ (∀ v∈arc A p q,v∈Y) := by
  have sits (v : Fin n) (h : v=p ∨ v=q) : v∈A := by
    have mem : v∈X∩Y := by rw [ports,Finset.mem_insert,Finset.mem_singleton];exact h
    exact cover ▸ Finset.mem_union_left _ (Finset.mem_inter.mp mem).1
  have W := walk size A p q (sits p (Or.inl rfl)) (sits q (Or.inr rfl)) pq
  let L := arc A p q
  have privateSite (v : Fin n) (hv : v∈L) : v∉X∩Y := by
    have away := (intervals size p q v pq).1 ((W.2 v).mp hv).2
    simpa only [ports,Finset.mem_insert,Finset.mem_singleton,not_or] using away
  have adjacent (i j : Fin n) (hs : (i,j)∈successive L) : (i∈X ↔ j∈X) := by
    have p := W.1 i j hs
    rcases colour _ p with xx|yy
    · exact ⟨fun _=>xx (by simp),fun _=>xx (by simp)⟩
    · have inList {α : Type} (l : List α) (v w : α) (h : (v,w)∈successive l) : v∈l ∧ w∈l := by
        induction l with
        | nil => simp [successive] at h
        | cons a tail ih =>
          cases tail with
          | nil => simp [successive] at h
          | cons b rest =>
            rcases List.mem_cons.mp h with eq|later
            · cases eq; simp
            · exact ⟨List.mem_cons_of_mem _ (ih later).1,List.mem_cons_of_mem _ (ih later).2⟩
      have listed := inList L i j hs
      exact ⟨fun ix => (privateSite i listed.1 (Finset.mem_inter.mpr ⟨ix,yy (by simp)⟩)).elim,
        fun jx => (privateSite j listed.2 (Finset.mem_inter.mpr ⟨jx,yy (by simp)⟩)).elim⟩
  by_cases existsX : ∃v∈L,v∈X
  · obtain ⟨i,hi,xi⟩ := existsX
    exact Or.inl (fun v hv=>(constant (fun s=>s∈X) L adjacent i hi v hv).mp xi)
  · refine Or.inr (fun v hv=>?_ )
    have av := ((W.2 v).mp hv).1
    rw [←cover,Finset.mem_union] at av
    exact av.resolve_left (fun h=>existsX ⟨v,hv,h⟩)

/-- Both private fans are nonempty. In the original orientation, the two directed
open arcs therefore belong to opposite deep vertices. -/
theorem partition (size : n=10 ∨ n=11) {p q : Fin n} (pq : p≠q) (cover : X∪Y=A)
    (ports : X∩Y={p,q}) (colour : ∀ e∈DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle.pairs A,e⊆X ∨ e⊆Y)
    (privateX : (X\Y).Nonempty) (privateY : (Y\X).Nonempty) :
    ((∀ v∈arc A p q,v∈X) ∧ (∀ v∈arc A q p,v∈Y)) ∨
     ((∀ v∈arc A p q,v∈Y) ∧ (∀ v∈arc A q p,v∈X)) := by
  have portsRev : X∩Y={q,p} := ports.trans (Finset.pair_comm p q)
  have both (v : Fin n) (h : v=p ∨ v=q) : v∈X∩Y := by
    rw [ports,Finset.mem_insert,Finset.mem_singleton];exact h
  have pa : p∈A := cover ▸ Finset.mem_union_left _ (Finset.mem_inter.mp (both p (Or.inl rfl))).1
  have qa : q∈A := cover ▸ Finset.mem_union_left _ (Finset.mem_inter.mp (both q (Or.inr rfl))).1
  have walkF := (walk size A p q pa qa pq).2
  have walkB := (walk size A q p qa pa pq.symm).2
  have side (v : Fin n) (h : v∈A) (privateV : v∉X∩Y) : v∈arc A p q ∨ v∈arc A q p := by
    have neP : v≠p := fun e=>privateV (both v (Or.inl e))
    have neQ : v≠q := fun e=>privateV (both v (Or.inr e))
    rcases (intervals size p q v pq).2 neP neQ with l|r
    · exact Or.inl ((walkF v).mpr ⟨h,l⟩)
    · exact Or.inr ((walkB v).mpr ⟨h,r⟩)
  rcases monochrome A X Y size pq cover ports colour with fx|fy <;>
    rcases monochrome A X Y size pq.symm cover portsRev colour with bx|by'
  · obtain ⟨v,mem⟩ := privateY
    obtain ⟨vy,vx⟩ := Finset.mem_sdiff.mp mem
    exact (vx ((side v (cover ▸ Finset.mem_union_right _ vy)
      (fun h=>vx (Finset.mem_inter.mp h).1)).elim (fx v) (bx v))).elim
  · exact Or.inl ⟨fx,by'⟩
  · exact Or.inr ⟨fy,bx⟩
  · obtain ⟨v,mem⟩ := privateX
    obtain ⟨vx,vy⟩ := Finset.mem_sdiff.mp mem
    exact (vy ((side v (cover ▸ Finset.mem_union_left _ vx)
      (fun h=>vy (Finset.mem_inter.mp h).2)).elim (fy v) (by' v))).elim

end DiskCovering.N30.Lower.B18.Planar.B18Actual.ArcOrder
