module

public import DiskCovering.N20.Lower.NativeKernel
public import DiskCovering.N20.Lower.Classification.NormalForms.Streaming
public import DiskCovering.N20.Lower.Classification.NormalForms.Windows
public import DiskCovering.N20.Lower.Classification.NormalForms.Matching
public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
public import DiskCovering.N20.Lower.Classification.NormalForms.WindowNetwork

@[expose] public section

/-!
Complete finite normal-form acceptance.  Window propagation runs at each fan
chosenFans, before remaining fans, cap diagonals or core face tables are expanded.
For every surviving complete presentation the terminal gate checks literal
full-network transport to an actual forest record or the actual candidate.

The theorem `surviving_presentation_transports` explicitly keeps the geometric
window, irredundancy and common-origin filter obligations.  The pure finite
gate is not presented as a proof that arbitrary real covers satisfy them.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms
open Geometry.Basic (length)
open DiskCovering.N20.Lower.Classification.CoreEnumeration Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport

def windowCheckRows (B : ℕ) (options : List Fan) :
    ℕ → ℕ → Windows.State → FanRow → (FanRow → RawMatrix → Bool) → Bool
  | 0,remaining,state,chosenFans,accept =>
    if remaining = 0 then
      match Windows.close B state with
      | none => true
      | some M => accept chosenFans.reverse M
    else true
  | slots+1,remaining,state,chosenFans,accept =>
    options.all (fun fan =>
      if weight fan ≤ remaining then
        match Windows.child B state fan with
        | none => true
        | some next => windowCheckRows B options slots (remaining-weight fan)
            next (fan::chosenFans) accept
      else true)

theorem windowCheckRows_sound (B : ℕ) (options : List Fan)
    (slots remaining : ℕ) (state : Windows.State) (chosenFans : FanRow)
    (accept : FanRow → RawMatrix → Bool)
    (hc : windowCheckRows B options slots remaining state chosenFans accept = true)
    (row : FanRow) (hlen : row.length = slots) (hw : rowWeight row = remaining)
    (hall : ∀ fan ∈ row, fan ∈ options) (M : RawMatrix)
    (hrun : Windows.finishRows B state row = some M) :
    accept (chosenFans.reverse ++ row) M = true := by
  induction slots generalizing remaining state chosenFans row with
  | zero =>
    have hnil : row = [] := by
      cases row with
      | nil => rfl
      | cons _ _ => simp at hlen
    have hrem : remaining = 0 := by simpa [hnil,rowWeight] using hw.symm
    have hclose : Windows.close B state = some M := by simpa [hnil,Windows.finishRows] using hrun
    simpa [windowCheckRows,hrem,hclose,hnil] using hc
  | succ slots ih =>
    cases row with
    | nil => simp at hlen
    | cons fan rest =>
      have htailLen : rest.length = slots := by simpa using hlen
      have hweight : weight fan + rowWeight rest = remaining := by simpa [rowWeight] using hw
      have hbound : weight fan ≤ remaining := by omega
      have hstep := List.all_eq_true.mp hc fan (hall fan (by simp))
      cases hchild : Windows.child B state fan with
      | none => simp [Windows.finishRows,hchild] at hrun
      | some next =>
        have hnext : windowCheckRows B options slots (remaining-weight fan)
            next (fan::chosenFans) accept = true := by simpa [hbound,hchild] using hstep
        have htail : Windows.finishRows B next rest = some M := by
          simpa [Windows.finishRows,hchild] using hrun
        have h := ih (remaining := remaining-weight fan) (state := next)
          (chosenFans := fan::chosenFans) (row := rest) hnext htailLen (by omega)
          (fun f hf => hall f (by simp [hf])) htail
        simpa [List.reverse_cons,List.append_assoc] using h

/-- The full actual core may retain its original circle labelling.  All
remaining fields have exactly the original cap/fan presentation meaning. -/
structure LabelledPresentation (branch : Fin 5) (p : Parameter) : Prop where
  core : p.core ∈ cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep
  count : p.fans.length = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle
  fullCycle : rowWeight p.fans = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
  fans : ∀ fan ∈ p.fans,
    FanPresented ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-12) fan ∧
    weight fan ≤ (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-9 ∧
    ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true → fan ≠ [])
  guards : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards ≤ guards p.fans
  degree : degreeOK p.core p.fans

theorem Presentation.labelled {branch : Fin 5} {p : Parameter}
    (hp : Presentation branch p) : LabelledPresentation branch p := by
  have hc := DiskCovering.N20.Lower.Classification.CoreData.actual_check branch
  unfold DiskCovering.N20.Lower.Classification.CoreEnumeration.check at hc
  have hleft := (Bool.and_eq_true_iff.mp hc).1
  have hshape : 0 < (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle ∧
      (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary+(DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle+
        (if (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep then 1 else 0)=20 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hleft).1
  exact ⟨cores_complete hshape.1 (DiskCovering.N20.Lower.Classification.CoreData.representative_presentation branch hp.core),
    hp.count,hp.fullCycle,hp.fans,hp.guards,hp.degree⟩

@[noinline] def neighborTable (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Vector (Finset ℕ) 20 :=
  Vector.ofFn fun i => coreNeighbors F i.val

def neighborAt (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (table : Vector (Finset ℕ) 20) (v : ℕ) : Finset ℕ :=
  if hv : v < 20 then table.get ⟨v,hv⟩ else coreNeighbors F v

theorem neighborAt_table (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (v : ℕ) :
    neighborAt F (neighborTable F) v = coreNeighbors F v := by
  by_cases hv : v < 20
  · simpa only [neighborAt, dite_eq_left hv, neighborTable] using
      (congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn (fun i : Fin 20 => coreNeighbors F i.val)) ⟨v,hv⟩)
  · simp only [neighborAt, dite_eq_right hv]

def irredundantWith (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (table : Vector (Finset ℕ) 20) : Bool :=
  (List.range 20).all (fun v => if B ≤ v then decide (4 ≤ (neighborAt F table v).card) else true) &&
  (List.range 20).all (fun a => (neighborAt F table a).checkAll (fun b =>
    if a < b then (neighborAt F table a ∩ neighborAt F table b).checkAll (fun c =>
      if b < c then decide (triangle a b c ∈ F) else true) else true))

def irredundantCheck (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Bool :=
  irredundantWith B F (neighborTable F)

/-- The geometric irredundant-triangle theorem must supply this property of
the *actual full face complex*.  It is not true for arbitrary free-witness
networks, and is not inferred from a force-checking result. -/
structure Irredundant (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Prop where
  degree : ∀ v, v < 20 → B ≤ v → 4 ≤ (coreNeighbors F v).card
  clique : ∀ a, a < 20 → ∀ b ∈ coreNeighbors F a, a < b →
    ∀ c ∈ coreNeighbors F a ∩ coreNeighbors F b, b < c → triangle a b c ∈ F

theorem irredundantCheck_of (B : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (h : Irredundant B F) :
    irredundantCheck B F = true := by
  simp only [irredundantCheck, irredundantWith, neighborAt_table]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    by_cases hb : B ≤ v
    · simp [hb,h.degree v (List.mem_range.mp hv) hb]
    · simp [hb]
  · apply List.all_eq_true.mpr
    intro a ha
    apply (Finset.checkAll_eq_true _ _).mpr
    intro b hb
    have hb' : b ∈ coreNeighbors F a := by simpa using hb
    by_cases hab : a < b
    · simp only [ite_eq_left hab]
      apply (Finset.checkAll_eq_true _ _).mpr
      intro c hc
      have hc' : c ∈ coreNeighbors F a ∩ coreNeighbors F b := by simpa using hc
      by_cases hbc : b < c
      · simp [hbc,h.clique a (List.mem_range.mp ha) b hb' hab c hc' hbc]
      · simp [hbc]
    · simp [hab]

/-- Evaluate each finite family once before visiting its admissible fan rows. -/
@[noinline] def labelledFamilies : Vector (Finset DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) 5 :=
  Vector.ofFn fun branch => cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep

theorem labelledFamilies_get (branch : Fin 5) :
    labelledFamilies.get branch = cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep := by
  unfold labelledFamilies
  exact congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn _) branch

/-- Guard counts and origin feasibility depend only on the fan row and its closed matrix. -/
def checkFanRow (branch : Fin 5) (fans : FanRow) (M : RawMatrix) : Bool :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  if c.minimumGuards ≤ guards fans then
    if c.deep || OriginLens.originAccept c.boundary (Windows.fanNeighbors c.boundary fans) M then
      (labelledFamilies.get branch).checkAll fun core =>
        if degreeOK core fans then
          let p : Parameter := ⟨core,fans⟩
          let F := model c.boundary c.circle p
          if irredundantCheck c.boundary F then
            let row := recordOfFaces c.boundary F
            checkRecordFaces F row && Matching.check (c.boundary-1) row
          else true
        else true
    else true
  else true

private def coreDegrees (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Vector Nat 20 :=
  Vector.ofFn fun i => (coreNeighbors core i.val).card

private def degreeAt (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (degrees : Vector Nat 20) (i : Nat) : Nat :=
  if h : i < 20 then degrees.get ⟨i,h⟩ else (coreNeighbors core i).card

private theorem degreeAt_coreDegrees (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (i : Nat) :
    degreeAt core (coreDegrees core) i = (coreNeighbors core i).card := by
  by_cases h : i < 20
  · simp only [degreeAt, coreDegrees, dite_eq_left h, Exact.Certificate.FiniteTable.vector_get_ofFn]
  · simp only [degreeAt, dite_eq_right h]

private def degreeCheck (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (degrees : Vector Nat 20)
    (fans : FanRow) : Bool :=
  decide (∀ i : Fin fans.length, 4 ≤ degreeAt core degrees i.val + (fans.get i).length + 1)

private theorem degreeCheck_coreDegrees (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (fans : FanRow) :
    degreeCheck core (coreDegrees core) fans = decide (degreeOK core fans) := by
  unfold degreeCheck
  simp only [degreeAt_coreDegrees]
  rfl

private def mergeTables (left right : Vector (Finset ℕ) 20) : Vector (Finset ℕ) 20 :=
  Vector.ofFn fun i => left.get i ∪ right.get i

private theorem mergeTables_eq (F G : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) :
    mergeTables (neighborTable F) (neighborTable G) = neighborTable (F ∪ G) := by
  apply Vector.ext
  intro i hi
  change (mergeTables (neighborTable F) (neighborTable G)).get ⟨i,hi⟩ =
    (neighborTable (F ∪ G)).get ⟨i,hi⟩
  simp only [mergeTables, neighborTable, Exact.Certificate.FiniteTable.vector_get_ofFn,
    coreNeighbors, Finset.filter_union, Finset.union_biUnion, Finset.erase_union_distrib]

private theorem origin_closedEdge_eq : OriginLens.closedEdge = DiskCovering.N20.Lower.NativeKernel.closedEdge := rfl

private theorem origin_addEdges_eq (B : ℕ) (M : RawMatrix) (es : List (ℕ × ℕ × ℤ)) :
    OriginLens.addEdges B M es = DiskCovering.N20.Lower.NativeKernel.addEdges B M es := by
  induction es generalizing M with
  | nil => rfl
  | cons e rest ih =>
      rcases e with ⟨i, j, w⟩
      simp only [OriginLens.addEdges, DiskCovering.N20.Lower.NativeKernel.addEdges, Option.bind_eq_bind, origin_closedEdge_eq]
      cases DiskCovering.N20.Lower.NativeKernel.closedEdge B M i j w with
      | none => rfl
      | some next => exact ih next

private theorem origin_tighteningPairs_eq (xs : List ℕ) :
    OriginLens.tighteningPairs xs = DiskCovering.N20.Lower.NativeKernel.tighteningPairs xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [OriginLens.tighteningPairs, DiskCovering.N20.Lower.NativeKernel.tighteningPairs, ih]

private theorem origin_tighteningEdges_eq (M : RawMatrix) (caps : ℕ → ℤ) (ps : List (ℕ × ℕ)) :
    OriginLens.tighteningEdges M caps ps = DiskCovering.N20.Lower.NativeKernel.tighteningEdges M caps ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      simp only [OriginLens.tighteningEdges, DiskCovering.N20.Lower.NativeKernel.tighteningEdges, Option.bind_eq_bind]
      have hp : OriginLens.pairEdges M caps p = DiskCovering.N20.Lower.NativeKernel.pairEdges M caps p := rfl
      rw [hp]
      cases DiskCovering.N20.Lower.NativeKernel.pairEdges M caps p with
      | none => rfl
      | some first =>
          simp only [Option.bind_some, ih]

private theorem origin_tightenRound_eq (B : ℕ) (ns anchors : List ℕ) (M : RawMatrix) :
    OriginLens.tightenRound B ns anchors M = DiskCovering.N20.Lower.NativeKernel.tightenRound B ns anchors M := by
  unfold OriginLens.tightenRound DiskCovering.N20.Lower.NativeKernel.tightenRound
  have hec : OriginLens.endpointCap = DiskCovering.N20.Lower.NativeKernel.endpointCap := rfl
  have hal : OriginLens.arcLower = DiskCovering.N20.Lower.NativeKernel.arcLower := rfl
  have hecs : OriginLens.endpointCaps = DiskCovering.N20.Lower.NativeKernel.endpointCaps := rfl
  simp only [hec, hal, hecs, origin_tighteningPairs_eq, Option.bind_eq_bind]
  split_ifs with h
  · rfl
  · rw [origin_tighteningEdges_eq]
    cases DiskCovering.N20.Lower.NativeKernel.tighteningEdges M (DiskCovering.N20.Lower.NativeKernel.endpointCaps B ns M)
        (DiskCovering.N20.Lower.NativeKernel.tighteningPairs anchors) with
    | none => rfl
    | some edges => exact origin_addEdges_eq B M edges

private theorem origin_tightenRounds_eq (B : ℕ) (ns anchors : List ℕ) (k : ℕ) (M : RawMatrix) :
    OriginLens.tightenRounds B ns anchors k M = DiskCovering.N20.Lower.NativeKernel.tightenRounds B ns anchors k M := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih =>
      simp only [OriginLens.tightenRounds, DiskCovering.N20.Lower.NativeKernel.tightenRounds, Option.bind_eq_bind,
        origin_tightenRound_eq]
      cases DiskCovering.N20.Lower.NativeKernel.tightenRound B ns anchors M with
      | none => rfl
      | some next =>
          simp only [Option.bind_some]
          split_ifs
          · rfl
          · exact ih next

private theorem originAccept_eq_native (B : ℕ) (neighbors : Array (List ℕ)) (base : RawMatrix) :
    OriginLens.originAccept B neighbors base = DiskCovering.N20.Lower.NativeKernel.originAccept B neighbors base := by
  have hchoice : ∀ ns, OriginLens.originChoice B ns base = DiskCovering.N20.Lower.NativeKernel.originChoice B ns base := by
    intro ns
    unfold OriginLens.originChoice DiskCovering.N20.Lower.NativeKernel.originChoice
    have hnl : OriginLens.neighborList B ns = DiskCovering.N20.Lower.NativeKernel.neighborList B ns := rfl
    have hlg : OriginLens.longestGap B = DiskCovering.N20.Lower.NativeKernel.longestGap B := rfl
    have hal : OriginLens.anchorList B = DiskCovering.N20.Lower.NativeKernel.anchorList B := rfl
    have hpr : OriginLens.previous B = DiskCovering.N20.Lower.NativeKernel.previous B := rfl
    have hD : OriginLens.D = DiskCovering.N20.Lower.NativeKernel.D := rfl
    have hA : OriginLens.A = DiskCovering.N20.Lower.NativeKernel.A := rfl
    have hAO : OriginLens.AO = DiskCovering.N20.Lower.NativeKernel.AO := rfl
    have hpa : ∀ M xs, OriginLens.pairsAllowed B M xs = DiskCovering.N20.Lower.NativeKernel.pairsAllowed B M xs := by
      intro M xs
      unfold OriginLens.pairsAllowed DiskCovering.N20.Lower.NativeKernel.pairsAllowed
      rw [origin_tighteningPairs_eq]
      rfl
    simp only [hnl, hlg, hal, hpr, hD, hA, hAO]
    split_ifs
    · rfl
    · rfl
    · rfl
    · rw [origin_addEdges_eq]
      cases DiskCovering.N20.Lower.NativeKernel.addEdges B base _ with
      | none => rfl
      | some M =>
          dsimp only
          rw [origin_tightenRounds_eq]
          cases DiskCovering.N20.Lower.NativeKernel.tightenRounds B _ _ 12 M with
          | none => rfl
          | some final => dsimp only; exact hpa final _
  unfold OriginLens.originAccept DiskCovering.N20.Lower.NativeKernel.originAccept
  simp only [hchoice]

private def toWinState (s : Windows.State) : DiskCovering.N20.Lower.NativeKernel.WinState :=
  ⟨s.matrix, s.position, s.previous, s.first⟩

private theorem closedEdge_size {B i j : ℕ} {M M' : RawMatrix} {w : ℤ}
    (hM : M.size = B) (h : OriginLens.closedEdge B M i j w = some M') : M'.size = B := by
  unfold OriginLens.closedEdge at h
  by_cases h1 : matrixGet M i j ≤ w
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    exact h ▸ hM
  · by_cases h2 : w + matrixGet M j i < 0
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
      subst h; simp

private theorem windowsBase_size {B : ℕ} {M : RawMatrix} (h : Windows.base B = some M) :
    M.size = B := by
  unfold Windows.base at h
  by_cases h1 : (B : ℤ) * Windows.A < Windows.D
  · simp [h1] at h
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h; simp

private theorem windowsAdd_eq {B : ℕ} {M : RawMatrix} (hM : M.size = B)
    (fo : ℤ) (sp : ℕ) (cap : ℤ) :
    Windows.add B M fo sp cap = DiskCovering.N20.Lower.NativeKernel.windowsAdd B M fo sp cap := by
  unfold Windows.add DiskCovering.N20.Lower.NativeKernel.windowsAdd Windows.closedEdge
  rw [hM]
  rfl

private theorem windowsAdd_size {B : ℕ} {M M' : RawMatrix} (hM : M.size = B)
    {fo : ℤ} {sp : ℕ} {cap : ℤ} (h : Windows.add B M fo sp cap = some M') : M'.size = B := by
  unfold Windows.add at h
  by_cases hcond : 0 < B ∧ sp < B ∧ 0 ≤ cap
  · simp only [hcond, Windows.closedEdge, hM] at h
    exact closedEdge_size hM h
  · simp [hcond] at h

private theorem windowsCapStep_eq {B : ℕ} {s : Windows.State} (hM : s.matrix.size = B) (c : Cap) :
    (Windows.capStep B s c).map toWinState =
      DiskCovering.N20.Lower.NativeKernel.windowsCapStep B (toWinState s) c.removed := by
  have hC4 : Windows.C4 = DiskCovering.N20.Lower.NativeKernel.C4 := rfl
  have hC6 : Windows.C6 = DiskCovering.N20.Lower.NativeKernel.C6 := rfl
  unfold Windows.capStep DiskCovering.N20.Lower.NativeKernel.windowsCapStep toWinState
  simp only [Option.bind_eq_bind, hC4, hC6]
  by_cases hr : 0 < c.removed
  · simp only [hr, ↓reduceIte, windowsAdd_eq hM]
    cases h1 : DiskCovering.N20.Lower.NativeKernel.windowsAdd B s.matrix s.position (c.removed + 1) DiskCovering.N20.Lower.NativeKernel.C4 with
    | none => simp
    | some M1 =>
        have hM1 : M1.size = B := windowsAdd_size hM (by rw [windowsAdd_eq hM]; exact h1)
        simp only [Option.bind_some]
        by_cases hp : 0 < s.previous
        · simp only [hp, ↓reduceIte, windowsAdd_eq hM1]
          cases DiskCovering.N20.Lower.NativeKernel.windowsAdd B M1 ((s.position : ℤ) - (s.previous : ℤ))
              (s.previous + (c.removed + 1)) DiskCovering.N20.Lower.NativeKernel.C6 <;> rfl
        · simp [hp]
  · simp only [hr, ↓reduceIte, Option.bind_some]
    by_cases hp : 0 < s.previous
    · simp only [hp, ↓reduceIte, windowsAdd_eq hM]
      cases DiskCovering.N20.Lower.NativeKernel.windowsAdd B s.matrix ((s.position : ℤ) - (s.previous : ℤ))
          (s.previous + (c.removed + 1)) DiskCovering.N20.Lower.NativeKernel.C6 <;> rfl
    · simp [hp]

private theorem windowsCapStep_size {B : ℕ} {s s' : Windows.State} (hM : s.matrix.size = B)
    {c : Cap} (h : Windows.capStep B s c = some s') : s'.matrix.size = B := by
  unfold Windows.capStep at h
  simp only [Option.bind_eq_bind] at h
  have h1 : ∀ M1, (if 0 < c.removed then Windows.add B s.matrix s.position (c.removed + 1) Windows.C4
      else some s.matrix) = some M1 → M1.size = B := by
    intro M1 hm1
    split_ifs at hm1
    · exact windowsAdd_size hM hm1
    · cases hm1; exact hM
  cases hm1 : (if 0 < c.removed then Windows.add B s.matrix s.position (c.removed + 1) Windows.C4
      else some s.matrix) with
  | none => simp [hm1] at h
  | some M1 =>
      have hM1 := h1 M1 hm1
      simp only [hm1, Option.bind_some] at h
      cases hm2 : (if 0 < s.previous then Windows.add B M1 ((s.position : ℤ) - (s.previous : ℤ))
          (s.previous + (c.removed + 1)) Windows.C6 else some M1) with
      | none => simp [hm2] at h
      | some M2 =>
          simp only [hm2, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          split_ifs at hm2
          · exact windowsAdd_size hM1 hm2
          · cases hm2; exact hM1

private theorem windowsProcessCaps_eq (B : ℕ) (fan : Fan) :
    ∀ (s : Windows.State), s.matrix.size = B →
      (Windows.processCaps B s fan).map toWinState =
        DiskCovering.N20.Lower.NativeKernel.windowsProcessCaps B (toWinState s) (fan.map Cap.removed) := by
  induction fan with
  | nil => intro s _; rfl
  | cons c rest ih =>
      intro s hM
      simp only [Windows.processCaps, DiskCovering.N20.Lower.NativeKernel.windowsProcessCaps, List.map_cons,
        Option.bind_eq_bind]
      have hstep := windowsCapStep_eq hM c
      cases hc : Windows.capStep B s c with
      | none => rw [hc] at hstep; simp only [Option.map_none] at hstep; rw [← hstep]; rfl
      | some next =>
          have hnext : next.matrix.size = B := windowsCapStep_size hM hc
          rw [hc] at hstep; simp only [Option.map_some] at hstep; rw [← hstep]
          exact ih next hnext

private theorem windowsProcessCaps_size (B : ℕ) (fan : Fan) :
    ∀ (s s' : Windows.State), s.matrix.size = B →
      Windows.processCaps B s fan = some s' → s'.matrix.size = B := by
  induction fan with
  | nil => intro s s' hM h; cases h; exact hM
  | cons c rest ih =>
      intro s s' hM h
      simp only [Windows.processCaps, Option.bind_eq_bind] at h
      cases hc : Windows.capStep B s c with
      | none => simp [hc] at h
      | some next =>
          simp only [hc, Option.bind_some] at h
          exact ih next s' (windowsCapStep_size hM hc) h

private theorem windowsChild_eq {B : ℕ} {s : Windows.State} (hM : s.matrix.size = B) (fan : Fan) :
    (Windows.child B s fan).map toWinState =
      DiskCovering.N20.Lower.NativeKernel.windowsChild B (toWinState s) (weight fan) (fan.map Cap.removed) := by
  have hC6 : Windows.C6 = DiskCovering.N20.Lower.NativeKernel.C6 := rfl
  unfold Windows.child DiskCovering.N20.Lower.NativeKernel.windowsChild
  simp only [Option.bind_eq_bind, hC6]
  cases h1 : Windows.add B s.matrix s.position (weight fan) DiskCovering.N20.Lower.NativeKernel.C6 with
  | none =>
      have h1' : DiskCovering.N20.Lower.NativeKernel.windowsAdd B s.matrix s.position (weight fan) DiskCovering.N20.Lower.NativeKernel.C6 = none := by
        simpa [windowsAdd_eq hM] using h1
      simp [toWinState, h1']
  | some M1 =>
      have hM1 : M1.size = B := windowsAdd_size hM h1
      have h1' : DiskCovering.N20.Lower.NativeKernel.windowsAdd B s.matrix s.position (weight fan) DiskCovering.N20.Lower.NativeKernel.C6 = some M1 := by
        simpa [windowsAdd_eq hM] using h1
      simp only [toWinState, h1', Option.bind_some]
      exact windowsProcessCaps_eq B fan ⟨M1, s.position, s.previous, s.first⟩ hM1

private theorem windowsChild_size {B : ℕ} {s s' : Windows.State} (hM : s.matrix.size = B)
    {fan : Fan} (h : Windows.child B s fan = some s') : s'.matrix.size = B := by
  unfold Windows.child at h
  simp only [Option.bind_eq_bind] at h
  cases h1 : Windows.add B s.matrix s.position (weight fan) Windows.C6 with
  | none => simp [h1] at h
  | some M1 =>
      simp only [h1, Option.bind_some] at h
      exact windowsProcessCaps_size B fan ⟨M1, s.position, s.previous, s.first⟩ s'
        (windowsAdd_size hM h1) h

private theorem windowsClose_eq {B : ℕ} {s : Windows.State} (hM : s.matrix.size = B) :
    Windows.close B s = DiskCovering.N20.Lower.NativeKernel.windowsClose B (toWinState s) := by
  unfold Windows.close DiskCovering.N20.Lower.NativeKernel.windowsClose toWinState
  split_ifs
  · exact windowsAdd_eq hM _ _ _
  · rfl

private theorem allRangeAux_eq_true (p : ℕ → Bool) :
    ∀ n, DiskCovering.N20.Lower.NativeKernel.allRangeAux p n = true ↔ ∀ i < n, p i = true
  | 0 => by simp [DiskCovering.N20.Lower.NativeKernel.allRangeAux]
  | n + 1 => by
      simp only [DiskCovering.N20.Lower.NativeKernel.allRangeAux, Bool.and_eq_true, allRangeAux_eq_true p n]
      constructor
      · intro ⟨h1, h2⟩ i hi
        by_cases h : i = n
        · subst h; exact h2
        · exact h1 i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

private theorem windowCheckRowsNative_eq (B : ℕ) (options : List Fan)
    (accept : FanRow → RawMatrix → Bool) :
    ∀ (slots remaining : ℕ) (state : Windows.State), state.matrix.size = B →
      ∀ (chosenIdx : List ℕ),
        DiskCovering.N20.Lower.NativeKernel.windowCheckRowsNative B (options.toArray.map weight)
          (options.toArray.map fun f => f.map Cap.removed)
          (fun idxs M => accept (idxs.map fun i => options.toArray.getD i []) M)
          slots remaining (toWinState state) chosenIdx =
          windowCheckRows B options slots remaining state
            (chosenIdx.map fun i => options.toArray.getD i []) accept := by
  intro slots
  induction slots with
  | zero =>
      intro remaining state hM chosenIdx
      unfold DiskCovering.N20.Lower.NativeKernel.windowCheckRowsNative windowCheckRows
      rw [← windowsClose_eq hM, List.map_reverse]
      cases Windows.close B state <;> rfl
  | succ slots ih =>
      intro remaining state hM chosenIdx
      unfold DiskCovering.N20.Lower.NativeKernel.windowCheckRowsNative windowCheckRows DiskCovering.N20.Lower.NativeKernel.allRange
      dsimp only
      apply Bool.eq_iff_iff.mpr
      rw [allRangeAux_eq_true, List.all_eq_true]
      simp only [Array.size_map, List.size_toArray]
      have hstep : ∀ (idx : ℕ) (hidx : idx < options.length),
          (if (options.toArray.map weight).getD idx 0 ≤ remaining then
            match DiskCovering.N20.Lower.NativeKernel.windowsChild B (toWinState state)
                ((options.toArray.map weight).getD idx 0)
                ((options.toArray.map fun f => f.map Cap.removed).getD idx []) with
            | none => true
            | some next =>
                DiskCovering.N20.Lower.NativeKernel.windowCheckRowsNative B (options.toArray.map weight)
                  (options.toArray.map fun f => f.map Cap.removed)
                  (fun idxs M => accept (idxs.map fun i => options.toArray.getD i []) M)
                  slots (remaining - (options.toArray.map weight).getD idx 0) next (idx :: chosenIdx)
          else true) =
          (if weight options[idx] ≤ remaining then
            match Windows.child B state options[idx] with
            | none => true
            | some next =>
                windowCheckRows B options slots (remaining - weight options[idx]) next
                  (options[idx] :: chosenIdx.map fun i => options.toArray.getD i []) accept
          else true) := by
        intro idx hidx
        have hw : (options.toArray.map weight).getD idx 0 = weight options[idx] := by
          simp [Array.getD, hidx]
        have hr : (options.toArray.map fun f => f.map Cap.removed).getD idx [] =
            options[idx].map Cap.removed := by
          simp [Array.getD, hidx]
        have hf : options.toArray.getD idx [] = options[idx] := by
          simp [Array.getD, hidx]
        rw [hw, hr]
        by_cases hle : weight options[idx] ≤ remaining
        · simp only [hle, ↓reduceIte]
          have hch := windowsChild_eq hM options[idx]
          cases hc : Windows.child B state options[idx] with
          | none =>
              rw [hc, Option.map_none] at hch
              rw [← hch]
          | some next =>
              have hnext : next.matrix.size = B := windowsChild_size hM hc
              rw [hc, Option.map_some] at hch
              rw [← hch]
              have hrec := ih (remaining - weight options[idx]) next hnext (idx :: chosenIdx)
              rw [List.map_cons, hf] at hrec
              exact hrec
        · simp [hle]
      constructor
      · intro h fan hfan
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hfan
        rw [← hstep idx hidx]
        exact h idx hidx
      · intro h idx hidx
        have hg := h options[idx] (List.getElem_mem hidx)
        rw [← hstep idx hidx] at hg
        exact hg

private def complexAdjMask (table : Vector (Finset ℕ) 20) : Array ℕ :=
  Array.ofFn (n := 20) fun v =>
    (List.range 20).foldl (fun acc u => if u ∈ table.get v then acc ||| (1 <<< u) else acc) 0

private def complexOk20 (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (rows : Array (ℕ × ℕ × ℕ)) : Bool :=
  decide (rowsComplex rows = F ∧
    ∀ j : Fin rows.size, rows[j].1 < rows[j].2.1 ∧ rows[j].2.1 < rows[j].2.2 ∧ rows[j].2.2 < 20)

private theorem foldl_setBits_testBit (S : Finset ℕ) (xs : List ℕ) (init k : ℕ) :
    (xs.foldl (fun acc u => if u ∈ S then acc ||| (1 <<< u) else acc) init).testBit k =
      (init.testBit k || decide (k ∈ xs ∧ k ∈ S)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
      rw [List.foldl_cons, ih]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hkx : x = k
        · subst hkx; simp [hx]
        · have hne : k ≠ x := fun h => hkx h.symm
          simp [hkx, hne]
      · simp only [hx, ↓reduceIte]
        by_cases hkx : k = x
        · subst hkx; simp [hx]
        · simp [hkx]

private theorem complexAdjMask_testBit (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (v : Fin 20) (u : ℕ) :
    ((complexAdjMask (neighborTable F)).getD v.val 0).testBit u =
      decide (u < 20 ∧ u ∈ coreNeighbors F v.val) := by
  have hv : v.val < 20 := v.isLt
  have hget : (complexAdjMask (neighborTable F)).getD v.val 0 =
      (List.range 20).foldl (fun acc w => if w ∈ (neighborTable F).get v then acc ||| (1 <<< w) else acc) 0 := by
    simp [complexAdjMask, Array.getD, hv]
  rw [hget, foldl_setBits_testBit]
  have hnt : (neighborTable F).get v = coreNeighbors F v.val := by
    simpa [neighborTable] using
      (congrFun (Exact.Certificate.FiniteTable.vector_get_ofFn (fun i : Fin 20 => coreNeighbors F i.val)) v)
  simp [hnt]

private theorem neighbors_lt20_of_ok {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {rows : Array (ℕ × ℕ × ℕ)}
    (hok : complexOk20 F rows = true) (v u : ℕ) (hu : u ∈ coreNeighbors F v) : u < 20 := by
  have ⟨hrc, hlt⟩ := of_decide_eq_true hok
  rw [coreNeighbors, Finset.mem_erase, Finset.mem_biUnion] at hu
  obtain ⟨_, f, hf, huf⟩ := hu
  have hf' : f ∈ rowsComplex rows := by
    rw [hrc]; exact (Finset.mem_filter.mp hf).1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf'
  have hj := hlt j
  have huf' : u = rows[j].1 ∨ u = rows[j].2.1 ∨ u = rows[j].2.2 := by
    simpa [triangle] using huf
  rcases huf' with rfl | rfl | rfl <;> omega

private theorem popcount20Aux_eq (mask : ℕ) : ∀ r ≤ 20, ∀ acc,
    DiskCovering.N20.Lower.NativeKernel.popcount20Aux mask r acc =
      acc + ((Finset.range 20).filter (fun b => 20 - r ≤ b ∧ mask.testBit b = true)).card
  | 0, _, acc => by
      simp only [DiskCovering.N20.Lower.NativeKernel.popcount20Aux]
      have hemp : (Finset.range 20).filter (fun b => 20 ≤ b ∧ mask.testBit b = true) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro b hb
        have := Finset.mem_range.mp hb
        omega
      simp [hemp]
  | r + 1, hr, acc => by
      simp only [DiskCovering.N20.Lower.NativeKernel.popcount20Aux, popcount20Aux_eq mask r (by omega)]
      have hpart :
          (Finset.range 20).filter (fun b => 20 - (r + 1) ≤ b ∧ mask.testBit b = true) =
            (if mask.testBit (20 - (r + 1)) then {20 - (r + 1)} else ∅) ∪
              (Finset.range 20).filter (fun b => 20 - r ≤ b ∧ mask.testBit b = true) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
        by_cases hbit : mask.testBit (20 - (r + 1)) = true
        · simp only [hbit, ↓reduceIte, Finset.mem_singleton]
          constructor
          · intro ⟨hb, hle, htb⟩
            by_cases heq : b = 20 - (r + 1)
            · exact Or.inl heq
            · exact Or.inr ⟨hb, by omega, htb⟩
          · rintro (rfl | ⟨hb, hle, htb⟩)
            · exact ⟨by omega, by omega, hbit⟩
            · exact ⟨hb, by omega, htb⟩
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, false_or]
          constructor
          · intro ⟨hb, hle, htb⟩
            have hne : b ≠ 20 - (r + 1) := by intro heq; subst heq; exact hbit htb
            exact ⟨hb, by omega, htb⟩
          · intro ⟨hb, hle, htb⟩
            exact ⟨hb, by omega, htb⟩
      rw [hpart]
      by_cases hbit : mask.testBit (20 - (r + 1)) = true
      · have hnot : 20 - (r + 1) ∉ (Finset.range 20).filter
            (fun b => 20 - r ≤ b ∧ mask.testBit b = true) := by
          intro hmem
          simp only [Finset.mem_filter, Finset.mem_range] at hmem
          omega
        simp only [hbit, ↓reduceIte, Finset.singleton_union, Finset.card_insert_of_notMem hnot]
        omega
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Finset.empty_union]

private theorem tripleKey_lt {a b c : ℕ} (ha : a < 20) (hb : b < 20) (hc : c < 20) :
    DiskCovering.N20.Lower.NativeKernel.tripleKey a b c < 8000 := by
  unfold DiskCovering.N20.Lower.NativeKernel.tripleKey
  dsimp only
  rw [Nat.min_def, Nat.min_def, Nat.max_def, Nat.max_def]
  split_ifs <;> omega

private theorem tripleKey_eq {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    DiskCovering.N20.Lower.NativeKernel.tripleKey a b c = 400 * a + 20 * b + c := by
  unfold DiskCovering.N20.Lower.NativeKernel.tripleKey
  dsimp only
  rw [Nat.min_eq_left (Nat.le_of_lt hbc), Nat.min_eq_left (Nat.le_of_lt hab),
    Nat.max_eq_right (Nat.le_of_lt hbc), Nat.max_eq_right (Nat.le_of_lt (Nat.lt_trans hab hbc))]
  omega

private theorem markFaces_aux (faces : List (ℕ × ℕ × ℕ)) (init : Array Bool) (hsz : init.size = 8000) :
    let res := faces.foldl (fun arr t =>
      let (a, b, c) := t
      if a < 20 && b < 20 && c < 20 then arr.set! (DiskCovering.N20.Lower.NativeKernel.tripleKey a b c) true else arr) init
    res.size = 8000 ∧ ∀ k < 8000,
      res.getD k false = true ↔
        init.getD k false = true ∨
        ∃ t ∈ faces, t.1 < 20 ∧ t.2.1 < 20 ∧ t.2.2 < 20 ∧ DiskCovering.N20.Lower.NativeKernel.tripleKey t.1 t.2.1 t.2.2 = k := by
  induction faces generalizing init with
  | nil => simp [hsz]
  | cons t rest ih =>
      rcases t with ⟨a, b, c⟩
      simp only [List.foldl_cons]
      by_cases habc : a < 20 ∧ b < 20 ∧ c < 20
      · have hcond : (decide (a < 20) && decide (b < 20) && decide (c < 20)) = true := by
          simp [habc]
        simp only [hcond, ↓reduceIte]
        have hklt : DiskCovering.N20.Lower.NativeKernel.tripleKey a b c < 8000 :=
          tripleKey_lt habc.1 habc.2.1 habc.2.2
        have hsetSz : (init.set! (DiskCovering.N20.Lower.NativeKernel.tripleKey a b c) true).size = 8000 := by
          simp [Array.set!, hsz]
        have ⟨h1, h2⟩ := ih (init.set! (DiskCovering.N20.Lower.NativeKernel.tripleKey a b c) true) hsetSz
        refine ⟨h1, fun k hk => ?_⟩
        rw [h2 k hk]
        have hgetSet : (init.set! (DiskCovering.N20.Lower.NativeKernel.tripleKey a b c) true).getD k false =
            if DiskCovering.N20.Lower.NativeKernel.tripleKey a b c = k then true else init.getD k false := by
          have hk' : k < init.size := by omega
          have htk' : DiskCovering.N20.Lower.NativeKernel.tripleKey a b c < init.size := by omega
          simp only [Array.set!, Array.setIfInBounds, htk', ↓reduceDIte, Array.getD, Array.size_set, hk']
          by_cases hkeq : DiskCovering.N20.Lower.NativeKernel.tripleKey a b c = k
          · subst hkeq; simp
          · simp only [hkeq, ↓reduceIte]
            exact Array.getElem_set_ne htk' hk' hkeq
        rw [hgetSet]
        by_cases hkeq : DiskCovering.N20.Lower.NativeKernel.tripleKey a b c = k
        · simp only [hkeq, ↓reduceIte, true_or, true_iff]
          exact Or.inr ⟨(a, b, c), List.mem_cons_self, habc.1, habc.2.1, habc.2.2, hkeq⟩
        · simp only [hkeq, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (h | ⟨t', ht', hrest⟩)
            · exact Or.inl h
            · exact Or.inr ⟨t', Or.inr ht', hrest⟩
          · rintro (h | ⟨t', rfl | ht', hrest⟩)
            · exact Or.inl h
            · exact False.elim (hkeq hrest.2.2.2)
            · exact Or.inr ⟨t', ht', hrest⟩
      · have hcond : (decide (a < 20) && decide (b < 20) && decide (c < 20)) = false := by
          by_contra h
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
          exact habc ⟨h.1.1, h.1.2, h.2⟩
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have ⟨h1, h2⟩ := ih init hsz
        refine ⟨h1, fun k hk => ?_⟩
        rw [h2 k hk]
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨t', ht', hrest⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t', Or.inr ht', hrest⟩
        · rintro (h | ⟨t', rfl | ht', hrest⟩)
          · exact Or.inl h
          · exact False.elim (habc ⟨hrest.1, hrest.2.1, hrest.2.2.1⟩)
          · exact Or.inr ⟨t', ht', hrest⟩

private theorem markFaces_spec (faces : Array (ℕ × ℕ × ℕ)) (init : Array Bool) (hsz : init.size = 8000) :
    let res := DiskCovering.N20.Lower.NativeKernel.markFaces init faces
    res.size = 8000 ∧ ∀ k < 8000,
      res.getD k false = true ↔
        init.getD k false = true ∨
        ∃ t ∈ faces.toList, t.1 < 20 ∧ t.2.1 < 20 ∧ t.2.2 < 20 ∧ DiskCovering.N20.Lower.NativeKernel.tripleKey t.1 t.2.1 t.2.2 = k := by
  simpa [DiskCovering.N20.Lower.NativeKernel.markFaces, Array.foldl_toList] using markFaces_aux faces.toList init hsz

private theorem mem_complex_iff_tripleKey {F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex} {rows : Array (ℕ × ℕ × ℕ)}
    (hok : complexOk20 F rows = true) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < 20) :
    triangle a b c ∈ F ↔
      ∃ t ∈ rows.toList, t.1 < 20 ∧ t.2.1 < 20 ∧ t.2.2 < 20 ∧
        DiskCovering.N20.Lower.NativeKernel.tripleKey t.1 t.2.1 t.2.2 = 400 * a + 20 * b + c := by
  have ⟨hrc, hlt⟩ := of_decide_eq_true hok
  rw [← hrc]
  constructor
  · intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hord := hlt j
    have hset : ({rows[j].1, rows[j].2.1, rows[j].2.2} : Finset ℕ) = {a, b, c} := hj
    have h1 : rows[j].1 ∈ ({a, b, c} : Finset ℕ) := by rw [← hset]; simp
    have h2 : rows[j].2.1 ∈ ({a, b, c} : Finset ℕ) := by rw [← hset]; simp
    have h3 : rows[j].2.2 ∈ ({a, b, c} : Finset ℕ) := by rw [← hset]; simp
    have ha : a ∈ ({rows[j].1, rows[j].2.1, rows[j].2.2} : Finset ℕ) := by rw [hset]; simp
    have hc' : c ∈ ({rows[j].1, rows[j].2.1, rows[j].2.2} : Finset ℕ) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 ha hc'
    have heq1 : rows[j].1 = a := by omega
    have heq3 : rows[j].2.2 = c := by omega
    have heq2 : rows[j].2.1 = b := by omega
    refine ⟨rows[j], Array.mem_toList_iff.mpr (Array.getElem_mem j.isLt),
      by omega, by omega, by omega, ?_⟩
    rw [tripleKey_eq hord.1 hord.2.1]
    omega
  · rintro ⟨t, ht, _, _, _, hkey⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have hj' : j < rows.size := by simpa using hj
    have hord : rows[j].1 < rows[j].2.1 ∧ rows[j].2.1 < rows[j].2.2 ∧ rows[j].2.2 < 20 := hlt ⟨j, hj'⟩
    have hget : rows.toList[j] = rows[j] := rfl
    rw [hget, tripleKey_eq hord.1 hord.2.1] at hkey
    have heq1 : rows[j].1 = a := by omega
    have heq2 : rows[j].2.1 = b := by omega
    have heq3 : rows[j].2.2 = c := by omega
    refine Finset.mem_image.mpr ⟨⟨j, hj'⟩, Finset.mem_univ _, ?_⟩
    simp [heq1, heq2, heq3]

private theorem checkDegAux_eq (B : ℕ) (coreAdj annAdj : Array ℕ) :
    ∀ r ≤ 20, DiskCovering.N20.Lower.NativeKernel.checkDegAux B coreAdj annAdj r = true ↔
      ∀ v, 20 - r ≤ v → v < 20 → B ≤ v →
        4 ≤ DiskCovering.N20.Lower.NativeKernel.popcount20 ((coreAdj.getD v 0) ||| (annAdj.getD v 0))
  | 0, _ => by simp [DiskCovering.N20.Lower.NativeKernel.checkDegAux]; omega
  | r + 1, hr => by
      simp only [DiskCovering.N20.Lower.NativeKernel.checkDegAux, Bool.and_eq_true, checkDegAux_eq B coreAdj annAdj r (by omega)]
      constructor
      · intro ⟨h1, h2⟩ v hv1 hv2 hBv
        by_cases hveq : v = 20 - (r + 1)
        · subst hveq
          split_ifs at h1
          exact of_decide_eq_true h1
        · exact h2 v (by omega) hv2 hBv
      · intro h
        refine ⟨?_, fun v hv1 hv2 hBv => h v (by omega) hv2 hBv⟩
        split_ifs with hBv
        · exact decide_eq_true (h (20 - (r + 1)) (by omega) (by omega) hBv)
        · rfl

private theorem checkCliqueC_eq (present : Array Bool) (a b mab : ℕ) :
    ∀ r ≤ 20, DiskCovering.N20.Lower.NativeKernel.checkCliqueC present a b mab r = true ↔
      ∀ c, 20 - r ≤ c → c < 20 → b < c → mab.testBit c = true →
        present.getD (400 * a + 20 * b + c) false = true
  | 0, _ => by simp [DiskCovering.N20.Lower.NativeKernel.checkCliqueC]; omega
  | r + 1, hr => by
      simp only [DiskCovering.N20.Lower.NativeKernel.checkCliqueC, Bool.and_eq_true, checkCliqueC_eq present a b mab r (by omega)]
      constructor
      · intro ⟨h1, h2⟩ c hc1 hc2 hbc hbit
        by_cases hceq : c = 20 - (r + 1)
        · subst hceq
          split_ifs at h1 with hcond
          · exact h1
          · exact False.elim (hcond ⟨decide_eq_true hbc, hbit⟩)
        · exact h2 c (by omega) hc2 hbc hbit
      · intro h
        refine ⟨?_, fun c hc1 hc2 hbc hbit => h c (by omega) hc2 hbc hbit⟩
        split_ifs with hcond
        · exact h (20 - (r + 1)) (by omega) (by omega) (of_decide_eq_true hcond.1) hcond.2
        · rfl

private theorem checkCliqueB_eq (adj : Array ℕ) (present : Array Bool) (a ma : ℕ) :
    ∀ r ≤ 20, DiskCovering.N20.Lower.NativeKernel.checkCliqueB adj present a ma r = true ↔
      ∀ b, 20 - r ≤ b → b < 20 → a < b → ma.testBit b = true →
        ∀ c, b < c → c < 20 → (ma &&& adj.getD b 0).testBit c = true →
          present.getD (400 * a + 20 * b + c) false = true
  | 0, _ => by simp [DiskCovering.N20.Lower.NativeKernel.checkCliqueB]; omega
  | r + 1, hr => by
      simp only [DiskCovering.N20.Lower.NativeKernel.checkCliqueB, Bool.and_eq_true, checkCliqueB_eq adj present a ma r (by omega)]
      constructor
      · intro ⟨h1, h2⟩ b hb1 hb2 hab hbit c hbc hc hbitc
        by_cases hbeq : b = 20 - (r + 1)
        · subst hbeq
          have h1' : DiskCovering.N20.Lower.NativeKernel.checkCliqueC present a (20 - (r + 1))
              (ma &&& adj.getD (20 - (r + 1)) 0) (20 - (20 - (r + 1) + 1)) = true := by
            split_ifs at h1 with hcond
            · exact h1
            · exact False.elim (hcond ⟨decide_eq_true hab, hbit⟩)
          exact (checkCliqueC_eq present a (20 - (r + 1)) (ma &&& adj.getD (20 - (r + 1)) 0) _ (by omega)).mp
            h1' c (by omega) hc hbc hbitc
        · exact h2 b (by omega) hb2 hab hbit c hbc hc hbitc
      · intro h
        refine ⟨?_, fun b hb1 hb2 hab hbit c hbc hc hbitc => h b (by omega) hb2 hab hbit c hbc hc hbitc⟩
        split_ifs with hcond
        · apply (checkCliqueC_eq present a (20 - (r + 1)) (ma &&& adj.getD (20 - (r + 1)) 0) _ (by omega)).mpr
          intro c _ hc hbc hbitc
          exact h (20 - (r + 1)) (by omega) (by omega) (of_decide_eq_true hcond.1) hcond.2 c hbc hc hbitc
        · rfl

private theorem checkCliqueA_eq (adj : Array ℕ) (present : Array Bool) :
    ∀ r ≤ 20, DiskCovering.N20.Lower.NativeKernel.checkCliqueA adj present r = true ↔
      ∀ a, 20 - r ≤ a → a < 20 →
        ∀ b, a < b → b < 20 → (adj.getD a 0).testBit b = true →
          ∀ c, b < c → c < 20 → ((adj.getD a 0) &&& (adj.getD b 0)).testBit c = true →
            present.getD (400 * a + 20 * b + c) false = true
  | 0, _ => by simp [DiskCovering.N20.Lower.NativeKernel.checkCliqueA]; omega
  | r + 1, hr => by
      simp only [DiskCovering.N20.Lower.NativeKernel.checkCliqueA, Bool.and_eq_true, checkCliqueA_eq adj present r (by omega)]
      constructor
      · intro ⟨h1, h2⟩ a ha1 ha2 b hab hb hbitb c hbc hc hbitc
        by_cases haeq : a = 20 - (r + 1)
        · subst haeq
          exact (checkCliqueB_eq adj present (20 - (r + 1)) (adj.getD (20 - (r + 1)) 0) _ (by omega)).mp
            h1 b (by omega) hb hab hbitb c hbc hc hbitc
        · exact h2 a (by omega) ha2 b hab hb hbitb c hbc hc hbitc
      · intro h
        refine ⟨?_, fun a ha1 ha2 b hab hb hbitb c hbc hc hbitc => h a (by omega) ha2 b hab hb hbitb c hbc hc hbitc⟩
        apply (checkCliqueB_eq adj present (20 - (r + 1)) (adj.getD (20 - (r + 1)) 0) _ (by omega)).mpr
        intro b _ hb hab hbitb c hbc hc hbitc
        exact h (20 - (r + 1)) (by omega) (by omega) b hab hb hbitb c hbc hc hbitc

private theorem irredundantBitmask_eq (B : ℕ) (C A : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (coreRows annRows : Array (ℕ × ℕ × ℕ))
    (hcok : complexOk20 C coreRows = true) (haok : complexOk20 A annRows = true) :
    DiskCovering.N20.Lower.NativeKernel.irredundantBitmask B
      (complexAdjMask (neighborTable C)) (complexAdjMask (neighborTable A)) coreRows annRows =
      irredundantCheck B (C ∪ A) := by
  let cAdj := complexAdjMask (neighborTable C)
  let aAdj := complexAdjMask (neighborTable A)
  have hbit : ∀ (v : Fin 20) (u : ℕ),
      ((cAdj.getD v.val 0) ||| (aAdj.getD v.val 0)).testBit u = true ↔
        u ∈ coreNeighbors (C ∪ A) v.val := by
    intro v u
    rw [Nat.testBit_or, Bool.or_eq_true, complexAdjMask_testBit C v u, complexAdjMask_testBit A v u]
    simp only [decide_eq_true_eq]
    have hunion : coreNeighbors (C ∪ A) v.val = coreNeighbors C v.val ∪ coreNeighbors A v.val := by
      simp [coreNeighbors, Finset.filter_union, Finset.union_biUnion, Finset.erase_union_distrib]
    rw [hunion, Finset.mem_union]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨neighbors_lt20_of_ok hcok v.val u h, h⟩
      · exact Or.inr ⟨neighbors_lt20_of_ok haok v.val u h, h⟩
  have hcard : ∀ (v : Fin 20),
      DiskCovering.N20.Lower.NativeKernel.popcount20 ((cAdj.getD v.val 0) ||| (aAdj.getD v.val 0)) =
        (coreNeighbors (C ∪ A) v.val).card := by
    intro v
    unfold DiskCovering.N20.Lower.NativeKernel.popcount20
    rw [popcount20Aux_eq _ 20 (Nat.le_refl _) 0, Nat.zero_add]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Nat.sub_self, Nat.zero_le, true_and, hbit v u]
    constructor
    · exact fun ⟨_, hu⟩ => hu
    · intro hu
      have hunion : coreNeighbors (C ∪ A) v.val = coreNeighbors C v.val ∪ coreNeighbors A v.val := by
        simp [coreNeighbors, Finset.filter_union, Finset.union_biUnion, Finset.erase_union_distrib]
      rw [hunion, Finset.mem_union] at hu
      rcases hu with h | h
      · refine ⟨neighbors_lt20_of_ok hcok v.val u h, ?_⟩
        rw [hunion, Finset.mem_union]; exact Or.inl h
      · refine ⟨neighbors_lt20_of_ok haok v.val u h, ?_⟩
        rw [hunion, Finset.mem_union]; exact Or.inr h
  have hpresent : ∀ a b c, a < b → b < c → c < 20 →
      ((DiskCovering.N20.Lower.NativeKernel.markFaces (DiskCovering.N20.Lower.NativeKernel.markFaces (Array.replicate 8000 false) coreRows) annRows).getD
        (400 * a + 20 * b + c) false = true ↔ triangle a b c ∈ C ∪ A) := by
    intro a b c hab hbc hc
    have hk : 400 * a + 20 * b + c < 8000 := by omega
    have h1 := markFaces_spec coreRows (Array.replicate 8000 false) (by simp)
    have h2 := markFaces_spec annRows (DiskCovering.N20.Lower.NativeKernel.markFaces (Array.replicate 8000 false) coreRows) h1.1
    rw [h2.2 _ hk, h1.2 _ hk]
    have hrep : (Array.replicate 8000 false).getD (400 * a + 20 * b + c) false = false := by
      simp [Array.getD, hk]
    rw [hrep, Bool.false_eq_true, false_or, Finset.mem_union,
      mem_complex_iff_tripleKey hcok hab hbc hc, mem_complex_iff_tripleKey haok hab hbc hc]
  apply Bool.eq_iff_iff.mpr
  unfold DiskCovering.N20.Lower.NativeKernel.irredundantBitmask irredundantCheck irredundantWith
  simp only [neighborAt_table, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  have hiff_if : ∀ (p q : Bool), (if !p then false else q) = true ↔ p = true ∧ q = true := by
    intro p q; cases p <;> simp
  rw [hiff_if, checkDegAux_eq B cAdj aAdj 20 (Nat.le_refl _), checkCliqueA_eq _ _ 20 (Nat.le_refl _)]
  constructor
  · intro ⟨hdeg, hclq⟩
    refine ⟨fun v hv => ?_, fun a ha => ?_⟩
    · by_cases hBv : B ≤ v
      · simp only [hBv, ↓reduceIte, decide_eq_true_eq]
        rw [← hcard ⟨v, hv⟩]
        exact hdeg v (by omega) hv hBv
      · simp [hBv]
    · apply (Finset.checkAll_eq_true _ _).mpr
      intro b hb
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte]
        apply (Finset.checkAll_eq_true _ _).mpr
        intro c hc
        by_cases hbc : b < c
        · simp only [hbc, ↓reduceIte, decide_eq_true_eq]
          have ⟨hca, hcb⟩ := Finset.mem_inter.mp hc
          have hbLt : b < 20 := by
            have hunion : coreNeighbors (C ∪ A) a = coreNeighbors C a ∪ coreNeighbors A a := by
              simp [coreNeighbors, Finset.filter_union, Finset.union_biUnion, Finset.erase_union_distrib]
            rw [hunion, Finset.mem_union] at hb
            rcases hb with h | h
            · exact neighbors_lt20_of_ok hcok a b h
            · exact neighbors_lt20_of_ok haok a b h
          have hcLt : c < 20 := by
            have hunion : coreNeighbors (C ∪ A) a = coreNeighbors C a ∪ coreNeighbors A a := by
              simp [coreNeighbors, Finset.filter_union, Finset.union_biUnion, Finset.erase_union_distrib]
            rw [hunion, Finset.mem_union] at hca
            rcases hca with h | h
            · exact neighbors_lt20_of_ok hcok a c h
            · exact neighbors_lt20_of_ok haok a c h
          have hadja : (Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD a 0 =
              cAdj.getD a 0 ||| aAdj.getD a 0 := by simp [Array.getD, ha]
          have hadjb : (Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD b 0 =
              cAdj.getD b 0 ||| aAdj.getD b 0 := by simp [Array.getD, hbLt]
          have hbitb : ((Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD a 0).testBit b = true := by
            rw [hadja]; exact (hbit ⟨a, ha⟩ b).mpr hb
          have hbitc : (((Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD a 0) &&&
              ((Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD b 0)).testBit c = true := by
            rw [hadja, hadjb, Nat.testBit_and, (hbit ⟨a, ha⟩ c).mpr hca, (hbit ⟨b, hbLt⟩ c).mpr hcb]
            rfl
          exact (hpresent a b c hab hbc hcLt).mp (hclq a (by omega) ha b hab hbLt hbitb c hbc hcLt hbitc)
        · simp [hbc]
      · simp [hab]
  · intro ⟨hdeg, hclq⟩
    refine ⟨fun v _ hv hBv => ?_, fun a _ ha b hab hb hbitb c hbc hc hbitc => ?_⟩
    · rw [hcard ⟨v, hv⟩]
      have h := hdeg v hv
      simpa [hBv] using h
    · have hadja : (Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD a 0 =
          cAdj.getD a 0 ||| aAdj.getD a 0 := by simp [Array.getD, ha]
      have hadjb : (Array.ofFn (n := 20) fun v => cAdj.getD v.val 0 ||| aAdj.getD v.val 0).getD b 0 =
          cAdj.getD b 0 ||| aAdj.getD b 0 := by simp [Array.getD, hb]
      rw [hadja] at hbitb
      rw [hadja, hadjb, Nat.testBit_and, Bool.and_eq_true] at hbitc
      have hmemB : b ∈ coreNeighbors (C ∪ A) a := (hbit ⟨a, ha⟩ b).mp hbitb
      have hmemCA : c ∈ coreNeighbors (C ∪ A) a := (hbit ⟨a, ha⟩ c).mp hbitc.1
      have hmemCB : c ∈ coreNeighbors (C ∪ A) b := (hbit ⟨b, hb⟩ c).mp hbitc.2
      have ha' := (Finset.checkAll_eq_true _ _).mp (hclq a ha) b hmemB
      simp only [hab, ↓reduceIte] at ha'
      have hb' := (Finset.checkAll_eq_true _ _).mp ha' c (Finset.mem_inter.mpr ⟨hmemCA, hmemCB⟩)
      simp only [hbc, ↓reduceIte, decide_eq_true_eq] at hb'
      exact (hpresent a b c hab hbc hc).mpr hb'

private structure PreparedCore where
  original : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex
  degrees : Vector Nat 20
  shifted : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex
  neighbors : Vector (Finset ℕ) 20
  adj : Array ℕ
  rows : Array (ℕ × ℕ × ℕ)
  ok20 : Bool
  deriving DecidableEq

private def prepareCore (B : ℕ) (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : PreparedCore :=
  let shifted := shiftCore B core
  let nbrs := neighborTable shifted
  let rows := faceRows shifted
  ⟨core, coreDegrees core, shifted, nbrs, complexAdjMask nbrs, rows, complexOk20 shifted rows⟩

@[noinline] private def checkPrepared (B : ℕ) (annulus : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (annulusNeighbors : Vector (Finset ℕ) 20) (annAdj : Array ℕ)
    (annRows : Array (ℕ × ℕ × ℕ)) (annOk : Bool)
    (family : Finset PreparedCore)
    (matchRow : ℕ → RawRecord → Bool) (fans : FanRow) : Bool :=
  family.checkAll fun core =>
    if degreeCheck core.original core.degrees fans then
      let irred :=
        if core.ok20 && annOk then
          DiskCovering.N20.Lower.NativeKernel.irredundantBitmask B core.adj annAdj core.rows annRows
        else
          irredundantWith B (core.shifted ∪ annulus) (mergeTables core.neighbors annulusNeighbors)
      if irred then
        let F := core.shifted ∪ annulus
        let row := recordOfFaces B F
        checkRecordFaces F row && matchRow (B-1) row
      else true
    else true

private theorem checkPrepared_eq (B : ℕ) (annulus : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (family : Finset DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (matchRow : ℕ → RawRecord → Bool) (fans : FanRow) :
    let annNbrs := neighborTable annulus
    let annRows := faceRows annulus
    checkPrepared B annulus annNbrs (complexAdjMask annNbrs) annRows (complexOk20 annulus annRows)
      (family.image (prepareCore B)) matchRow fans =
    family.checkAll (fun core =>
      if degreeOK core fans then
        let F := shiftCore B core ∪ annulus
        if irredundantCheck B F then
          let row := recordOfFaces B F
          checkRecordFaces F row && matchRow (B-1) row
        else true
      else true) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [checkPrepared, Finset.checkAll_eq_true, Finset.forall_mem_image]
  have hirr_eq : ∀ core,
      (if ((prepareCore B core).ok20 && complexOk20 annulus (faceRows annulus)) = true then
        DiskCovering.N20.Lower.NativeKernel.irredundantBitmask B (prepareCore B core).adj (complexAdjMask (neighborTable annulus))
          (prepareCore B core).rows (faceRows annulus)
      else irredundantWith B (shiftCore B core ∪ annulus)
          (mergeTables (prepareCore B core).neighbors (neighborTable annulus))) =
        irredundantCheck B (shiftCore B core ∪ annulus) := by
    intro core
    split_ifs with hok
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hok
      have h1' : complexOk20 (shiftCore B core) (faceRows (shiftCore B core)) = true := h1
      exact irredundantBitmask_eq B (shiftCore B core) annulus _ _ h1' h2
    · have hm : mergeTables (prepareCore B core).neighbors (neighborTable annulus) =
          neighborTable (shiftCore B core ∪ annulus) := mergeTables_eq (shiftCore B core) annulus
      rw [hm]
      rfl
  have hdeg_eq : ∀ core, degreeCheck (prepareCore B core).original (prepareCore B core).degrees fans =
      decide (degreeOK core fans) := fun core => degreeCheck_coreDegrees core fans
  have hsh_eq : ∀ core, (prepareCore B core).shifted = shiftCore B core := fun _ => rfl
  constructor
  · intro h core hcore
    have hc := h hcore
    simp only [hdeg_eq core, decide_eq_true_eq, hsh_eq core] at hc
    simp only [hirr_eq core] at hc
    exact hc
  · intro h core hcore
    have hc := h core hcore
    simp only [hdeg_eq core, decide_eq_true_eq, hsh_eq core]
    simp only [hirr_eq core]
    exact hc

private def checkFanRowPrepared (c : Catalogue) (family : Finset PreparedCore)
    (matchRow : ℕ → RawRecord → Bool) (fans : FanRow) (M : RawMatrix) : Bool :=
  if c.minimumGuards ≤ guards fans then
    if c.deep || DiskCovering.N20.Lower.NativeKernel.originAccept c.boundary (Windows.fanNeighbors c.boundary fans) M then
      let annulus := (annulusRun c.boundary c.circle 0 0 fans).1
      let annNbrs := neighborTable annulus
      let annRows := faceRows annulus
      checkPrepared c.boundary annulus annNbrs (complexAdjMask annNbrs) annRows
        (complexOk20 annulus annRows) family matchRow fans
    else true
  else true

private theorem checkFanRowPrepared_eq (branch : Fin 5) :
    let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
    checkFanRowPrepared c ((cores c.circle c.deep).image (prepareCore c.boundary))
      (Matching.checkWithFast DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targetBounds Matching.targetFaces Matching.targets) =
      checkFanRow branch := by
  funext fans M
  unfold checkFanRowPrepared checkFanRow
  simp only [labelledFamilies_get, originAccept_eq_native, Matching.check_eq_checkWithFast,
    checkPrepared_eq, model]
  rfl

private def runBranchFrom (entries : Array Nat) (catalogue : Array RawRecord)
    (branch : Fin 5) : Option RawMatrix → Bool
  | none => true
  | some initial =>
    let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
    let family := (cores c.circle c.deep).image (prepareCore c.boundary)
    let opts := branchFans branch
    let optArr := opts.toArray
    let optWeights := optArr.map weight
    let optRemoved := optArr.map fun f => f.map Cap.removed
    let tBounds := catalogue.map RawRecord.boundary
    let tFaces := catalogue.map RawRecord.faces
    let matchRow := Matching.checkWithFast entries tBounds tFaces catalogue
    let accept := checkFanRowPrepared c family matchRow
    if initial.size = c.boundary then
      DiskCovering.N20.Lower.NativeKernel.windowCheckRowsNative c.boundary optWeights optRemoved
        (fun idxs M => accept (idxs.map fun i => optArr.getD i []) M)
        c.circle c.boundary ⟨initial, 0, 0, 0⟩ []
    else
      windowCheckRows c.boundary opts c.circle c.boundary ⟨initial, 0, 0, 0⟩ [] accept

@[no_expose, noinline] def runBranch (entries : Array Nat) (catalogue : Array RawRecord)
    (branch : Fin 5) : Bool :=
  runBranchFrom entries catalogue branch (Windows.base (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary)

def branchCheckFrom (branch : Fin 5) : Option RawMatrix → Bool
  | none => true
  | some initial =>
    let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
    windowCheckRows c.boundary (branchFans branch) c.circle c.boundary
      ⟨initial,0,0,0⟩ [] (checkFanRow branch)

def branchCheck (branch : Fin 5) : Bool :=
  branchCheckFrom branch (Windows.base (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary)

private theorem runBranchFrom_eq (branch : Fin 5) (base : Option RawMatrix) :
    runBranchFrom DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets branch base = branchCheckFrom branch base := by
  cases base with
  | none => rfl
  | some initial =>
    unfold runBranchFrom branchCheckFrom
    dsimp only
    by_cases hsz : initial.size = (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
    · simp only [hsz, ↓reduceIte]
      have hwin := windowCheckRowsNative_eq (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (branchFans branch)
        (checkFanRowPrepared (DiskCovering.N20.Lower.Classification.CoreData.actual branch)
          ((cores (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep).image
            (prepareCore (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary))
          (Matching.checkWithFast DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targetBounds Matching.targetFaces Matching.targets))
        (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary ⟨initial, 0, 0, 0⟩ hsz []
      have htb : Matching.targets.map RawRecord.boundary = Matching.targetBounds := rfl
      have htf : Matching.targets.map RawRecord.faces = Matching.targetFaces := rfl
      rw [checkFanRowPrepared_eq] at hwin
      rw [htb, htf, checkFanRowPrepared_eq]
      simpa only [toWinState, List.map_nil] using hwin
    · simp only [hsz, ↓reduceIte]
      have htb : Matching.targets.map RawRecord.boundary = Matching.targetBounds := rfl
      have htf : Matching.targets.map RawRecord.faces = Matching.targetFaces := rfl
      rw [htb, htf, checkFanRowPrepared_eq]

theorem runBranch_eq (branch : Fin 5) :
    runBranch DiskCovering.N20.Lower.Classification.NetworkIndex.entries Matching.targets branch = branchCheck branch :=
  runBranchFrom_eq branch _

end DiskCovering.N20.Lower.Classification.NormalForms
