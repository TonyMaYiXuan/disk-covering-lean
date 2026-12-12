module

public import DiskCovering.N25.Lower.B16.Angular.Branches

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Roles

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource

instance : NeZero Classification.B16CoreData.actual.size :=
  ⟨by rw [Classification.B16CoreData.actual_size]; decide⟩

abbrev Row := Fin Classification.B16CoreData.actual.size
abbrev Mark := Option (Fin 8)

def decodeMark (d : Fin 9) : Mark := if h : d.val<8 then some ⟨d.val,h⟩ else none

def faces (r : Row) := Classification.B16CoreModel.catalogFaces Classification.B16CoreData.actual r

def triangle (r : Row) (s : Fin 8) (a b c : Nat) : Prop :=
  {(Classification.B16CandidateSource.CatalogPlacement.offset s a).val,(Classification.B16CandidateSource.CatalogPlacement.offset s b).val,
    (Classification.B16CandidateSource.CatalogPlacement.offset s c).val}∈faces r

def long (r : Row) (s : Fin 8) : Prop :=
  (triangle r s 0 1 2 ∧ triangle r s 0 2 3) ∨
  (triangle r s 1 2 3 ∧ triangle r s 0 1 3) ∨
  (triangle r s 0 1 2 ∧ triangle r s 2 3 4 ∧ triangle r s 0 2 4)

def ear (r : Row) (i : Fin 8) : Prop :=
  {i.val,(nextShell i).val,(nextShell (nextShell i)).val}∈faces r

inductive Route where
  | pocket (s : Fin 8)
  | bypass (d : Fin 8) (f : Classification.B16CoreModel.Face)
  | angular (k : Fin 22)
  | planar
  | wheel
  deriving Repr, DecidableEq, Inhabited

structure Entry where
  shift : Fin 8
  reverse : Bool
  mark : Mark
  route : Route
  deriving Repr, DecidableEq, Inhabited

def PlaneRole (r : Row) (m : Mark) : Prop :=
  (r=17 ∧ (m=none ∨ m=some 0)) ∨ (r=20 ∧ (m=none ∨ m=some 0 ∨ m=some 3))

def Valid (r : Row) (m : Mark) : Route → Prop
  | .pocket s => long r s
  | .bypass d f => m=some d ∧ Classification.B16CoreModel.faceVertices f∈faces r ∧
      (previousShell d).val∈Classification.B16CoreModel.faceVertices f ∧ (nextShell d).val∈Classification.B16CoreModel.faceVertices f
  | .angular k => m=(DiskCovering.N25.Lower.B16.Angular.spec k).2 ∧ ∀ i∈(DiskCovering.N25.Lower.B16.Angular.spec k).1, ear r i
  | .planar => PlaneRole r m
  | .wheel => r=21

instance (r : Row) (m : Mark) (route : Route) : Decidable (Valid r m route) := by
  cases route <;> dsimp only [Valid,long,triangle,ear,PlaneRole] <;> infer_instance

def Good (r : Row) (d : Fin 9) (e : Entry) : Prop :=
  Classification.B16CandidateSource.CatalogPlacement.Stabilizes r e.shift e.reverse ∧
    e.mark.map (Classification.B16CandidateSource.CatalogPlacement.move e.shift e.reverse)=decodeMark d ∧ Valid r e.mark e.route

instance (r : Row) (d : Fin 9) (e : Entry) : Decidable (Good r d e) := by
  dsimp only [Good]
  infer_instance

/-- The five remaining plane sources and the wheel are the only actual
frames not contradicted by the local signed-turn prices. -/
def Remaining {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) : Prop :=
  (∃ m : Mark,PlaneRole P.row m ∧ P.repeats=m.toList.toFinset) ∨ P.row=21

theorem locate {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n} {frame : Classification.EightHub.Source C n}
    (P : CatalogPlacement C hB frame) (lookup : Row → Fin 9 → Entry)
    (checked : ∀ r d, Good r d (lookup r d)) : ∃ Q : CatalogPlacement C hB frame, Remaining Q := by
  classical
  have input : ∃ d : Fin 9,P.repeats=(decodeMark d).toList.toFinset := by
    rcases P.mask_alternatives with hm | ⟨i,hm⟩
    · exact ⟨8,by simpa [decodeMark] using hm⟩
    · refine ⟨⟨i.val,by have := i.isLt; omega⟩,?_⟩
      simpa [decodeMark,i.isLt] using hm
  obtain ⟨d,hm⟩ := input
  let e := lookup P.row d
  obtain ⟨hs,moved,hvalid⟩ := checked P.row d
  change Classification.B16CandidateSource.CatalogPlacement.Stabilizes P.row e.shift e.reverse at hs
  change e.mark.map (Classification.B16CandidateSource.CatalogPlacement.move e.shift e.reverse)=decodeMark d at moved
  change Valid P.row e.mark e.route at hvalid
  let Q := P.reframe e.shift e.reverse hs
  have qmark : Q.repeats=e.mark.toList.toFinset :=
    P.mask_reframe _ _ hs _ (by rw [moved]; exact hm)
  cases ht : e.route with
  | pocket s =>
    rw [ht] at hvalid
    exact (Q.long_pocket_impossible ⟨s,hvalid⟩).elim
  | bypass k f =>
    rw [ht] at hvalid
    obtain ⟨hk,hf,hl,hr⟩ := hvalid
    exact (Q.repeated_bypass_impossible k (by rw [qmark,hk]; simp) _ hf hl hr).elim
  | angular k =>
    rw [ht] at hvalid
    obtain ⟨hk,ears⟩ := hvalid
    have hp : Q.Profile (DiskCovering.N25.Lower.B16.Angular.spec k).1 (DiskCovering.N25.Lower.B16.Angular.spec k).2 := by
      refine ⟨ears,?_⟩
      rw [qmark,hk]
      cases (DiskCovering.N25.Lower.B16.Angular.spec k).2 <;> simp
    exact (DiskCovering.N25.Lower.B16.Angular.impossible Q ⟨k,hp⟩).elim
  | planar =>
    rw [ht] at hvalid
    exact ⟨Q,Or.inl ⟨_,hvalid,qmark⟩⟩
  | wheel =>
    rw [ht] at hvalid
    exact ⟨Q,Or.inr hvalid⟩

end DiskCovering.N25.Lower.B16.Roles
