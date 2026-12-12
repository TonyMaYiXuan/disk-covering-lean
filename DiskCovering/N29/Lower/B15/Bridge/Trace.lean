module

public import DiskCovering.N29.Lower.B15.Bridge.Transport
meta import DiskCovering.N29.Lower.B15.Bridge.Transport

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Slot := Fin 15
abbrev Small := Fin 11
abbrev Site := Fin 26
def inner (s : Small) : Site := ⟨s.val,by omega⟩
def outer (i : Slot) : Site := ⟨11+i.val,by omega⟩
def prevOwner (k : Slot) := k-1
def nextOwner (k : Slot) := k+1
def finish (k : Slot) (m : Fin 6) : Slot := k+(m.val:Slot)
abbrev Row := Slot ⊕ (Fin 10 ⊕ Bool)
def shell (i : Fin 10) : Small := ⟨i.val,by omega⟩
def code (s : Small) : Fin 10 ⊕ Unit := if h : s.val<10 then .inl ⟨s.val,h⟩ else .inr ()
def slotCode (s : Site) : Small ⊕ Slot :=
  if h : s.val<11 then .inl ⟨s.val,h⟩ else .inr ⟨s.val-11,by omega⟩

private theorem in_code : ∀ i,code (shell i)=.inl i := by decide
private theorem out_code : code 10=.inr () := by decide
private theorem domain : ∀ s : Small,s=10 ∨ ∃ i,s=shell i := by decide
private theorem inside : ∀ i,slotCode (inner i)=.inl i := by decide
private theorem outside : ∀ i,slotCode (outer i)=.inr i := by decide
private theorem parts : ∀ s : Site,(∃ i,s=inner i) ∨ (∃ i,s=outer i) := by decide

/-- Every one of the 15+10+2 exterior triangle rows is represented with
the same 26 site identifiers. Shell label zero is the true bridge parent
and label ten is its external leaf. -/
structure Frame where
  side : Slot→Small
  support : Fin 10→Slot
  first : Slot

def vertices (T : Frame) : Row→Finset Site
  | .inl t => {inner (T.side t),outer t,outer (nextOwner t)}
  | .inr (.inl j) => {inner (shell j),inner (shell (j+1)),outer (T.support j)}
  | .inr (.inr b) => {inner 10,inner 0,outer (if b then finish T.first (2:Fin 6) else T.first)}

def rows (T : Frame) := Finset.univ.image (vertices T)

def identify (f : Finset Site) : Option (Slot ⊕ (Fin 10 ⊕ Slot)) := do
  if let some t := (List.finRange 15).find? (fun k => decide (outer k∈f ∧ outer (nextOwner k)∈f)) then
    return .inl t
  if let some u := (List.finRange 10).find? (fun k => decide (inner (shell k)∈f ∧ inner (shell (k+1))∈f)) then
    return .inr (.inl u)
  let t ← (List.finRange 15).find? (fun k => decide (outer k∈f))
  return .inr (.inr t)

private theorem sideId : ∀ (s : Small) (t : Slot),
    let f : Finset Site := {inner s,outer t,outer (nextOwner t)}
    identify f=some (.inl t) ∧ f.card=3 := by native_decide
private theorem supportId : ∀ (j : Fin 10) (t : Slot),
    let f : Finset Site := {inner (shell j),inner (shell (j+1)),outer t}
    identify f=some (.inr (.inl j)) ∧ f.card=3 := by native_decide
private theorem bridgeId : ∀ t : Slot,
    let f : Finset Site := {inner 10,inner 0,outer t}
    identify f=some (.inr (.inr t)) ∧ f.card=3 := by native_decide
private def key (T : Frame) : Row→Slot ⊕ (Fin 10 ⊕ Slot)
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr b) => .inr (.inr (if b then finish T.first (2:Fin 6) else T.first))

theorem shape (T : Frame) :
    (rows T).card=27 ∧ ∀ a,(vertices T a).card=3 := by
  have ok (a : Row) : identify (vertices T a)=some (key T a) ∧ (vertices T a).card=3 := by
    rcases a with t|(j|b)
    · exact sideId _ _
    · exact supportId _ _
    · exact bridgeId _
  have diff := (by decide : ∀ j : Slot,finish j 2≠j) T.first
  have inj : Function.Injective (vertices T) := by
    intro a b eq
    have k := Option.some.inj ((ok a).1.symm.trans ((congrArg identify eq).trans (ok b).1))
    rcases a with a|(a|a) <;> rcases b with b|(b|b) <;>
      simp only [key, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at k ⊢
    all_goals first | exact k | (cases a <;> cases b <;> simp_all [Ne.symm diff])
  exact ⟨by rw [rows,Finset.card_image_of_injective _ inj,Finset.card_univ]; decide,fun a => (ok a).2⟩

theorem rotate_cast {b : ℕ} (h : b=10) (j : Fin 10) :
    finRotate b (finCongr h.symm j)=finCongr h.symm (j+1) := by
  subst b
  exact (by decide : ∀ j : Fin 10,finRotate 10 j=j+1) j

theorem embedding {n : ℕ} (v : Fin 10→Fin n) (x : Fin n) (o : Slot→Fin n)
    (vi : Function.Injective v) (oi : Function.Injective o) (vx : ∀ j,v j≠x)
    (vo : ∀ j k,v j≠o k) (xo : ∀ k,x≠o k) :
    ∃ l : Site ↪ Fin n,(∀ k,l (outer k)=o k) ∧ (∀ j,l (inner (shell j))=v j) ∧
      l (inner 10)=x := by
  let valueAt := fun s : Small => (code s).elim v (fun _ => x)
  let f := fun s : Site => (slotCode s).elim valueAt o
  have I (s) : f (inner s)=valueAt s := by simp [f,inside]
  have O (s) : f (outer s)=o s := by simp [f,outside]
  have V (j) : valueAt (shell j)=v j := by simp [valueAt,in_code]
  have X : valueAt 10=x := by simp [valueAt,out_code]
  have inj : Function.Injective valueAt := by
    intro a b h
    rcases domain a with rfl|⟨j,rfl⟩ <;> rcases domain b with rfl|⟨k,rfl⟩
    · rfl
    · exact (vx _ ((V k).symm.trans (h.symm.trans X))).elim
    · exact (vx _ ((V j).symm.trans (h.trans X))).elim
    · exact congrArg shell (vi ((V j).symm.trans (h.trans (V k))))
  have sep (s k) : valueAt s≠o k := by
    rcases domain s with rfl|⟨j,rfl⟩
    · simpa only [X] using xo k
    · simpa only [V] using vo j k
  refine ⟨⟨f,?_⟩,O,fun j => (I _).trans (V j),(I _).trans X⟩
  intro a b h
  rcases parts a with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rcases parts b with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrArg inner (inj ((I _).symm.trans (h.trans (I _))))
  · exact (sep j k ((I _).symm.trans (h.trans (O _)))).elim
  · exact (sep k j ((I _).symm.trans (h.symm.trans (O _)))).elim
  · exact congrArg outer (oi ((O _).symm.trans (h.trans (O _))))

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
