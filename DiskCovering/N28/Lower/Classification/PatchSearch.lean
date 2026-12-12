module

public import DiskCovering.N28.Lower.Classification.ActualCentral

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch
open Geometry.Basic (length)
open scoped BigOperators

/-- An edge with one missing coface is filled before the next one is
considered. The ranking changes the search order only. -/
structure Space (Face Edge : Type) where
  faces : List Face
  edges : List Edge
  incident : Edge → Face → Bool
  rim : Edge → Bool
  cap : Edge → Nat
  allowed : Finset Face → Bool

namespace Space
variable {Face Edge : Type} [DecidableEq Face] (s : Space Face Edge)

def atEdge (X : Finset Face) (e : Edge) := X.filter fun f => s.incident e f=true
def openEdges (X : Finset Face) := s.edges.filter fun e =>
  (s.rim e || decide (0<(s.atEdge X e).card)) && decide ((s.atEdge X e).card<s.cap e)
def free (X : Finset Face) := s.faces.filter fun f => decide (f∉X) && s.allowed (insert f X) &&
  s.edges.all (fun e=>!(s.incident e f) || decide ((s.atEdge X e).card<s.cap e))

def least (cost : Edge → Nat) : List Edge → Option Edge
  | [] => none
  | e::l => match least cost l with
    | none => some e
    | some a => some (if cost e≤cost a then e else a)

private theorem least_mem (w : Edge→Nat) {e : Edge} {l : List Edge} (h : least w l=some e) : e∈l := by
  induction l generalizing e with
  | nil => contradiction
  | cons a l ih =>
    cases he : least w l with
    | none => have eq : a=e := by simpa only [least,he,Option.some.injEq] using h
              simp [eq]
    | some b =>
      by_cases low : w a≤w b
      · have eq : a=e := by simpa only [least,he,low,ite_true,Option.some.injEq] using h
        simp [eq]
      · have eq : b=e := by simpa only [least,he,low,ite_false,Option.some.injEq] using h
        exact List.mem_cons_of_mem _ (eq ▸ ih he)

def next (X : Finset Face) :=
  let options:=s.free X
  match least (fun e=>(options.filter (s.incident e)).length) (s.openEdges X) with
  | none => options
  | some e => options.filter (s.incident e)

def search (finalTest : Finset Face→Bool) : Nat → Finset Face → List (Finset Face)
  | 0,X => if finalTest X then [X] else []
  | n+1,X => (s.next X).flatMap (fun f=>search finalTest n (insert f X))

structure Represents (X : Finset Face) : Prop where
  listed : ∀ f∈X,f∈s.faces
  allowed : ∀ Y⊆X,s.allowed Y=true
  limit : ∀ e∈s.edges,(s.atEdge X e).card≤s.cap e
  exact_count : ∀ e∈s.edges,s.rim e=true ∨ 0<(s.atEdge X e).card → (s.atEdge X e).card=s.cap e

def closed (X : Finset Face) := s.edges.all (fun e=>decide
  (s.rim e=true ∨ 0<(s.atEdge X e).card → (s.atEdge X e).card=s.cap e))

omit [DecidableEq Face] in
theorem closed_of_represents {X : Finset Face} (R : s.Represents X) : s.closed X=true :=
  List.all_eq_true.mpr (fun e he=>decide_eq_true (R.exact_count e he))

omit [DecidableEq Face] in
private theorem subset_at {Y X : Finset Face} (h : Y⊆X) (e : Edge) : s.atEdge Y e⊆s.atEdge X e := by
  intro q hq
  obtain ⟨hm,eq⟩:=Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨h hm,eq⟩

private theorem member_free {X Y : Finset Face} (R : s.Represents X) (h : Y⊆X) {f : Face}
    (hf : f∈X) (new : f∉Y) : f∈s.free Y := by
  apply List.mem_filter.mpr
  refine ⟨R.listed _ hf,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨new,R.allowed _ (Finset.insert_subset_iff.mpr ⟨hf,h⟩)⟩,fun e he=>?_⟩
  cases i : s.incident e f with
  | false => simp
  | true =>
    simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
    have full : f∈s.atEdge X e:=Finset.mem_filter.mpr ⟨hf,i⟩
    have absent : f∉s.atEdge Y e:=fun h=>new (Finset.mem_filter.mp h).1
    have strict : s.atEdge Y e⊂s.atEdge X e:=Finset.ssubset_iff_subset_ne.mpr
      ⟨s.subset_at h e,fun eq=>absent (eq.symm ▸ full)⟩
    exact (Finset.card_lt_card strict).trans_le (R.limit e he)

private theorem advance {X Y : Finset Face} (R : s.Represents X) (h : Y⊆X) (lt : Y.card<X.card) :
    ∃ f∈s.next Y,f∈X ∧ f∉Y := by
  let options:=s.free Y
  let rank (e : Edge):=(options.filter (s.incident e)).length
  cases sel : least rank (s.openEdges Y) with
  | none =>
    obtain ⟨f,hf,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card lt
    exact ⟨f,by simpa only [next,options,rank,sel] using s.member_free R h hf hn,hf,hn⟩
  | some e =>
    obtain ⟨he,openE⟩:=List.mem_filter.mp (least_mem rank sel)
    obtain ⟨met,below⟩:=Bool.and_eq_true_iff.mp openE
    have physical : s.rim e=true ∨ 0<(s.atEdge X e).card := by
      rcases Bool.or_eq_true_iff.mp met with m|m
      · exact Or.inl m
      · exact Or.inr ((of_decide_eq_true m).trans_le (Finset.card_le_card (s.subset_at h e)))
    have gap : (s.atEdge Y e).card<(s.atEdge X e).card := by rw [R.exact_count e he physical]; exact of_decide_eq_true below
    obtain ⟨f,hf,no⟩:=Finset.exists_mem_notMem_of_card_lt_card gap
    obtain ⟨hx,inc⟩:=Finset.mem_filter.mp hf
    have hn : f∉Y:=fun hy=>no (Finset.mem_filter.mpr ⟨hy,inc⟩)
    have yes : f∈options.filter (s.incident e):=List.mem_filter.mpr ⟨s.member_free R h hx hn,inc⟩
    exact ⟨f,by simpa only [next,options,rank,sel] using yes,hx,hn⟩

theorem complete {X : Finset Face} (R : s.Represents X) (check : Finset Face→Bool) (hx : check X=true) :
    X∈s.search check X.card ∅ := by
  have aux (n : Nat) (Y : Finset Face) (h : Y⊆X) (c : Y.card+n=X.card) : X∈s.search check n Y := by
    induction n generalizing Y with
    | zero =>
      obtain rfl:=Finset.eq_of_subset_of_card_le h (by omega)
      simp [search,hx]
    | succ n ih =>
      obtain ⟨f,hf,mem,hn⟩:=s.advance R h (by omega)
      apply List.mem_flatMap.mpr
      refine ⟨f,hf,ih (insert f Y) (Finset.insert_subset_iff.mpr ⟨mem,h⟩) ?_⟩
      simp only [Finset.card_insert_of_notMem hn]
      omega
  exact aux _ _ (Finset.empty_subset _) (by simp)

end Space
end DiskCovering.N28.Lower.Classification.OneDeepPatch
