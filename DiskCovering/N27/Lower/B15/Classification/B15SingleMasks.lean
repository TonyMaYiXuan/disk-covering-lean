module

public import DiskCovering.N27.Lower.B15.Classification.B15SingleColumns

@[expose] public section

namespace DiskCovering.N27.Classification.B15SingleMasks

open DiskCovering.Exact B15OneDeepFinite B15HighAnnulus B15OneDeepOuter OneDeepGraph
open B15OneDeepCoverage B15SingleColumns

def allowedNear {k : Nat} (A : Array (Finset (Fin 15))) (a b : Fin k) : Bool :=
  let U := A[a.val]?.getD ∅
  let V := A[b.val]?.getD ∅
  decide (finRotate k a=b ∨ finRotate k b=a) ||
    (decide (Disjoint U V) && U.checkAll fun x => V.checkAll fun y => decide (ShortPaths.cyclicSpan x y≤5))

def linked {k : Nat} (A : Array (Finset Nat)) (j : Fin k) : Finset (Fin 15) :=
  Finset.univ.filter (fun a => 15+j.val∈neighborsOf A ⟨a.val,by have := a.isLt; omega⟩)

theorem linked_eq {k : Nat} (F : Finset (Finset Nat)) (j : Fin k) :
    linked (outerTable F) j=near F j := by
  ext a
  simp only [linked,near,Finset.mem_filter,Finset.mem_univ,true_and,outer_mem_nat]

def nearTable (k : Nat) (A : Array (Finset Nat)) := Array.ofFn (fun a : Fin k => linked A a)

theorem allowedNear_of {k : Nat} (F : Finset (Finset Nat)) (a b : Fin k) (h : Allowed F a b) :
    allowedNear (nearTable k (outerTable F)) a b=true := by
  simpa [allowedNear,nearTable,Array.getElem?_ofFn,a.isLt,b.isLt,linked_eq,
    Finset.checkAll_eq_true,Allowed] using h

def forbidden (t : Table) {k : Nat} (outer : Array (Finset Nat)) : Nat :=
  let A := nearTable k outer
  FiniteBitset.union ((List.finRange k).flatMap fun a =>
    ((List.finRange k).filter fun b => !(allowedNear A a b)).map fun b =>
      edge t (OneDeepCentralGenerator.shellLabel a) (OneDeepCentralGenerator.shellLabel b))

def weakDegree {k : Nat} (t : Table) (w : Word k) : Nat :=
  if k=10 ∧ Function.Injective (support w) then t.low else 0

def paid {k q : Nat} (t : Table) (A : Array (Finset Nat)) (clauses : Fin q → Clause)
    (ids : List (Fin q)) : Nat :=
  FiniteBitset.union (ids.map fun j => ((clauses j).need.map (payEdge (k:=k) t A)).foldr (· &&& ·) t.full)

def outerSupports (A : Array (Finset Nat)) (c : Clause) : Bool :=
  c.need.all (fun p => decide (p.1≠p.2 ∧ p.2.val∈neighborsOf A p.1))

theorem outer_supported {k : Nat} (hk : k≤11) (F : Finset (Finset Nat)) (c : Clause)
    (h : outerSupports (outerTable F) c=true) : c.supported (graph hk F ∅)=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have need := of_decide_eq_true (List.all_eq_true.mp h p hp)
  obtain ⟨f,hf,ha,hb⟩ := (outer_mem F p.1 p.2).mp need.2
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true need.1,
    Bool.or_eq_true_iff.mpr (Or.inl ((Finset.checkAny_eq_true _ _).mpr ⟨f,hf,decide_eq_true ⟨ha,hb⟩⟩))⟩

def row {k q : Nat} (t : Table) (w : Word k) (clauses : Fin q → Clause)
    (r : State k × List (Fin q)) : Bool :=
  let F := outerFaces w r.1 ∪ ownerEdges
  let A := outerTable F
  r.2.any (fun i => outerSupports A (clauses i)) ||
    decide ((forbidden (k:=k) t A ||| weakDegree t w ||| paid (k:=k) t A clauses r.2)
      &&& t.full=t.full)

def wordGate {k q : Nat} (hk0 : 0<k) (t : Table) (w : Word k)
    (clauses : Fin q → Clause) (cover : WordCover k q) : Bool :=
  let A := outerTable (supportFaces w∪ownerEdges)
  cover.direct.any (fun i => outerSupports A (clauses i)) ||
    (decide (cover.rows.map Prod.fst=states hk0 w) && cover.rows.all (row t w clauses))

private theorem meet_bit (xs : List Nat) {full i : Nat} (h : full.testBit i=true) :
    (xs.foldr (· &&& ·) full).testBit i=true ↔ ∀ m∈xs,m.testBit i=true := by
  induction xs with
  | nil => simp [h]
  | cons x xs ih =>
    simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true,ih]
    simp

theorem row_sound {k q size : Nat} (hk : k≤11) (hk12 : k≤12) (t : Table)
    (rows : ∀ s,bucketCheck hk12 t size s=true)
    (columns : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) (w : Word k) (clauses : Fin q → Clause)
    (s : State k) (ids : List (Fin q)) (gate : row t w clauses (s,ids)=true)
    (G : Graph k) (hG : G∈family k hk12) (hv : admissible w (outerFaces w s∪ownerEdges) G=true) :
    ∃ j,(clauses j).supported (graph hk (outerFaces w s∪ownerEdges) G)=true := by
  let F := outerFaces w s∪ownerEdges
  rcases Bool.or_eq_true_iff.mp gate with ho|hc
  · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp ho
    exact ⟨j,Clause.supported_mono hk (clauses j) (Finset.Subset.refl _) G (outer_supported hk _ _ hj)⟩
  obtain ⟨i,hi⟩ := represented t rows columns hG
  have head := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hi).1
  have bound : (forbidden (k:=k) t (outerTable F) ||| weakDegree t w ||| paid (k:=k) t (outerTable F) clauses ids)
      &&& t.full=t.full := of_decide_eq_true hc
  have z := congrArg (fun n : Nat => n.testBit i) bound
  simp only [Nat.testBit_and,Nat.testBit_or,head.1,Bool.and_true] at z
  rcases Bool.or_eq_true_iff.mp z with hbad|hpay
  · rcases Bool.or_eq_true_iff.mp hbad with hchord|hdegree
    · obtain ⟨m,hm,hbit⟩ := (FiniteBitset.mem_union _ _).mp hchord
      obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have present := of_decide_eq_true ((column_bit hk t G hi (OneDeepCentralGenerator.shellLabel a)
        (OneDeepCentralGenerator.shellLabel b)).symm.trans hbit)
      have hallowed := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
        (Bool.and_eq_true_iff.mp hv).2 _ present)
      have allow : Allowed F a b := hallowed a.isLt b.isLt
      have neg := (List.mem_filter.mp hb).2
      simp [allowedNear_of F a b allow] at neg
    · by_cases cond : k=10 ∧ Function.Injective (support w)
      · have hlarge := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1) cond.1 cond.2
        have hl : (neighbors G).card<9 := of_decide_eq_true (by
          simpa only [weakDegree,ite_eq_left cond,of_decide_eq_true head.2,degree_code hk] using hdegree)
        omega
      · simp [weakDegree,cond] at hdegree
  · obtain ⟨m,hm,hbit⟩ := (FiniteBitset.mem_union _ _).mp hpay
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨j,List.all_eq_true.mpr ?_⟩
    intro p hp
    apply payEdge_sound hk t G hi F p
    exact (meet_bit _ head.1).mp hbit _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem complete {k q size : Nat} (hk0 : 0<k) (hk : k≤11) (hk12 : k≤12) (t : Table)
    (rows : ∀ s,bucketCheck hk12 t size s=true)
    (columns : ∀ i : Fin size,binds t k (keyAt t i.val) i.val=true) (w : Word k) (clauses : Fin q → Clause)
    (cover : WordCover k q) (gate : wordGate hk0 t w clauses cover=true)
    (s : State k) (hs : s∈states hk0 w) (G : Graph k) (hG : G∈family k hk12)
    (hv : admissible w (outerFaces w s∪ownerEdges) G=true) :
    ∃ j,(clauses j).supported (graph hk (outerFaces w s∪ownerEdges) G)=true := by
  rcases Bool.or_eq_true_iff.mp gate with hd|hrows
  · obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hd
    exact ⟨j,Clause.supported_mono hk (clauses j)
      (Finset.union_subset_union (support_subset w s) (Finset.Subset.refl _)) G (outer_supported hk _ _ hj)⟩
  · have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hrows).1
    rw [← he] at hs
    obtain ⟨⟨s',ids⟩,hm,hs'⟩ := List.mem_map.mp hs
    change s'=s at hs'
    subst s'
    exact row_sound hk hk12 t rows columns w clauses s ids
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hrows).2 (s,ids) hm) G hG hv

end DiskCovering.N27.Classification.B15SingleMasks
