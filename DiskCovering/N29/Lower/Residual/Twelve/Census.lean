module

public import DiskCovering.N29.Lower.Residual.Twelve.Feasible
public import DiskCovering.N29.Lower.Residual.Twelve.CensusData
meta import DiskCovering.N29.Lower.Residual.Twelve.Feasible
meta import DiskCovering.N29.Lower.Residual.Twelve.CensusData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census (I first)
open DiskCovering.N29.Lower.Residual.Receiver (Mark assigned edges)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def interleavePairs (ks vs : Array ℤ) : Array ℤ := Id.run do
  let n := min ks.size vs.size
  let mut out := Array.emptyWithCapacity (2 * n)
  for i in [:n] do
    out := out.push (ks[i]!)
    out := out.push (vs[i]!)
  return out
def routes : Array ℤ := interleavePairs ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordKeys).getD #[]) ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordVals).getD #[])
def starts : Array ℤ := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode cycleStarts).getD #[]
def hops : Array ℤ := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode cycleSteps).getD #[]

def binary (code : ℕ) : ℕ→ℕ→ℕ→Option ℤ
  | 0,_,_ => none
  | k+1,lo,hi =>
    if lo<hi then
      let m := (lo+hi)/2
      let v := routes.getD (2*m) (-1)
      if v=(code:ℤ) then some (routes.getD (2*m+1) 0)
      else if (code:ℤ)<v then binary code k lo m else binary code k (m+1) hi
    else none

def lead (g : S→ℕ) := (binary (wordKey g) 16 0 15130).getD 0
def start (c : ℕ) := (starts.getD c 0).toNat
def width (c : ℕ) := start (c+1)-start c
def label (c i : ℕ) := (hops.getD (start c+i) 0).toNat
def visit (c : ℕ) (k : Fin (width c)) : I := ((label c k.val/83:ℕ):I)
def guide (c : ℕ) (k : Fin (width c)) : Guide :=
  let b := label c k.val%83
  if b=0 then .forward else if b=1 then .backward else .rod (((b-2)/9:ℕ):S) (((b-2)%9:ℕ):S)

def reject (g : S→ℕ) (c : ℕ) := decide
  ((∀ i : Fin (width c),legal g (visit c i) (visit c (finRotate _ i)) (guide c i)) ∧
      (∑ i : Fin (width c),cost (visit c i) (visit c (finRotate _ i)) (guide c i))<0)

theorem reject_sound (g : S→ℕ) (c : ℕ) (src : reject g c=true) : ¬Feasible g := by
  unfold reject at src
  obtain ⟨edges,neg⟩ := of_decide_eq_true src
  rintro ⟨u,phys⟩
  let t := fun i : Fin (width c) => u (visit c i)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => phys _ _ _ (edges i))
  change (∑ i,(t (finRotate _ i)-t i))≤_ at all
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate _) t,sub_self] at all
  have n : ((∑ i : Fin (width c),cost (visit c i) (visit c (finRotate _ i)) (guide c i):ℚ):ℝ)<0 := by exact_mod_cast neg
  push_cast at n
  exact n.not_ge all

def checkRoute (g : S→ℕ) : Bool :=
  let d := lead g
  if d<0 then reject g (-1-d).toNat
  else if h : 0<d ∧ d.toNat≤2072 then
    let i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id := ⟨d.toNat-1,by omega⟩
    decide (∀ j,g j=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.word i j)
  else false

theorem hit_of_route {g : S→ℕ} (geom : Feasible g) (ok : checkRoute g=true) :
    ∃ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id,g=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.word i := by
  dsimp only [checkRoute] at ok
  split at ok
  · exact (reject_sound _ _ ok geom).elim
  · split at ok
    · exact ⟨_,funext (of_decide_eq_true ok)⟩
    · contradiction

/-- All bounded ordered compositions of the specified total. Symmetry
and the one-zero condition are tested after enumeration. -/
def choices : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => (List.range 6).flatMap (fun a =>
      if a≤m then (choices k (m-a)).map (a::·) else [])

private theorem has_choice (l : List ℕ) (cap : ∀ k∈l,k≤5) : l∈choices l.length l.sum := by
  induction l with
  | nil => simp [choices]
  | cons x xs ih =>
    have bound := cap x (by simp)
    have tail := ih (fun k h => cap k (by simp [h]))
    simp only [List.length_cons,List.sum_cons,choices,List.mem_flatMap]
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (show x≤x+xs.sum by omega),show x+xs.sum-x=xs.sum by omega]
    exact List.mem_map.mpr ⟨xs,tail,rfl⟩

def asWord (l : List ℕ) (j : S) : ℕ := l[j.val]?.getD 0
def inClass (g : S→ℕ) : Prop :=
  (Finset.univ.filter (fun j => g j=0)).card≤1 ∧ ∀ a : Sym,wordKey g≤wordKey (wordAt g a)
instance (g : S→ℕ) : Decidable (inClass g) := by unfold inClass; infer_instance

/-- Split by the first digit. Only a signed path of at most 17 edges is
checked for a rejected representative. No priced Schur or Gram matrix
is evaluated by any of these six finite statements. -/
def tranche (k : Fin 6) : Bool := (choices 9 17).all fun l =>
  let g := asWord l
  if g 0=k.val ∧ inClass g then checkRoute g else true

theorem dig0 : tranche 0=true := by native_decide
theorem dig1 : tranche 1=true := by native_decide
theorem dig2 : tranche 2=true := by native_decide
theorem dig3 : tranche 3=true := by native_decide
theorem dig4 : tranche 4=true := by native_decide
theorem dig5 : tranche 5=true := by native_decide

attribute [local irreducible] tranche

private theorem scanned (g : S→ℕ) (cap : ∀ j,g j≤5) (mass : ∑j,g j=17) (minim : inClass g) :
    checkRoute g=true := by
  let l := List.ofFn g
  have choose := has_choice l (fun k h => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact cap j)
  have bound : l.length=9 := by simp [l]
  have weight : l.sum=17 := by simpa only [l,List.sum_ofFn] using mass
  rw [bound,weight] at choose
  have identity : asWord l=g := by
    funext j
    unfold asWord
    have hj : j.val<l.length := by rw [bound]; exact j.isLt
    rw [getElem?_pos l _ hj, Option.getD_some]
    change (List.ofFn g)[j.val]=g j
    exact List.getElem_ofFn _
  let k : Fin 6 := ⟨g 0,by have := cap 0;omega⟩
  have tr : ∀ j : Fin 6,tranche j=true := by
    intro j; fin_cases j <;> first | exact dig0 | exact dig1 | exact dig2 | exact dig3 | exact dig4 | exact dig5
  have eq : g 0=k.val := rfl
  have passed := tr k
  unfold tranche at passed
  have all := List.all_eq_true.mp passed l choose
  change (if asWord l 0=k.val ∧ inClass (asWord l) then checkRoute (asWord l) else true)=true at all
  rw [identity,ite_eq_left ⟨eq,minim⟩] at all
  exact all

private theorem compose : ∀ a b : Sym,∃ c : Sym,∀ j : S,action a (action b j)=action c j := by decide
private theorem permutation : ∀ a : Sym,Function.Injective (action a) := by decide

/-- Every physical regular disk chooses an actual one of the 2,072
original retained rows. The 4,210 oversized words were excluded by
the physical cap; each other rejected canonical word is contradicted
by its own signed original six/eight-rod circuit. -/
theorem actual_id {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}
    (R : Regular Y) (K : CanonicalDisk A hb R.sourceWord) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id,wordAt R.sourceWord K.symmetry=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.word i := by
  obtain ⟨mass,cap,zero,_⟩ := R.source_realization
  let g := wordAt R.sourceWord K.symmetry
  have sub : (Finset.univ.filter (fun j => g j=0)).image (action K.symmetry)⊆
      Finset.univ.filter (fun j => R.sourceWord j=0) := by
    intro x hit
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (permutation _)] at count
  have canonical : inClass g := by
    refine ⟨count.trans zero,fun b => ?_⟩
    obtain ⟨c,eq⟩ := compose K.symmetry b
    have id : wordAt g b=wordAt R.sourceWord c := by funext j; exact congrArg R.sourceWord (eq j)
    rw [id]; exact K.minimal c
  exact hit_of_route (physical K cap hc hu) (scanned g (fun j => cap _) ((wordAt_mass _ _).trans mass) canonical)

private theorem categories : ∀ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id,
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=2 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=3 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=4 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=(-2) ∨
      ∃ m : DiskCovering.N29.Lower.Residual.Receiver.Mark,∀ j,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.word i j=DiskCovering.N29.Lower.Residual.Receiver.assigned m j := by native_decide

def Analytical (i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id) := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=2 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=3 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=4 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.degree i=(-2)

/-- An unmatched physical disk has an explicit non-old source identifier.
Its actual graph, handover charges and weight dispatch all belong to that identifier. -/
theorem actual_nonold {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}
    (R : Regular Y) (K : CanonicalDisk A hb R.sourceWord) (hn : n=29)
    (no : ¬DiskCovering.N29.Lower.Residual.Receiver.Fingerprint.Hit A hb) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.Id,wordAt R.sourceWord K.symmetry=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.word i ∧ i≠0 ∧ Analytical i ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.checkOne i=false := by
  obtain ⟨i,id⟩ := actual_id R K hc hu
  have nz : i≠0 := by rintro rfl; exact K.different_first hc hu (id.trans DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.first_inputs.1)
  refine ⟨i,id,nz,?_,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.actual_row K hc hu id⟩
  rcases categories i with h|h|h|h|⟨m,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (K.different_old hn no m (id.trans (funext h))).elim

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Census
