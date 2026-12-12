module

public import DiskCovering.N27.Lower.B15.K10.Single.Data.Part00
public import DiskCovering.N27.Lower.B15.K10.Single.Data.Part01
public import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
public import DiskCovering.N27.Lower.B15.OneDeep.Data.Part01
public import DiskCovering.N27.Lower.B15.K10.AttachmentStateData

@[expose] public section

section
namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
open Data.Classification.B15SingleTen (columns0 columns1 columns10 columns11 columns12 columns13 columns14 columns15 columns16 columns17 columns2 columns3 columns4 columns5 columns6 columns7 columns8 columns9 offsets0 offsets1 offsets10 offsets11 offsets12 offsets13 offsets14 offsets15 offsets16 offsets17 offsets18 offsets19 offsets2 offsets20 offsets21 offsets22 offsets23 offsets24 offsets25 offsets26 offsets27 offsets28 offsets29 offsets3 offsets30 offsets31 offsets32 offsets33 offsets34 offsets35 offsets36 offsets37 offsets38 offsets39 offsets4 offsets40 offsets41 offsets42 offsets5 offsets6 offsets7 offsets8 offsets9 packed0 packed1 packed10 packed11 packed12 packed13 packed2 packed3 packed4 packed5 packed6 packed7 packed8 packed9)

open OneDeep.Classification.B15SingleColumns

def actual : Table := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  0x1bfdffffffdffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
  offsets0 ++ offsets1 ++ offsets2 ++ offsets3 ++ offsets4 ++ offsets5 ++ offsets6 ++ offsets7 ++ offsets8 ++ offsets9 ++ offsets10 ++ offsets11 ++ offsets12 ++ offsets13 ++ offsets14 ++ offsets15 ++ offsets16 ++ offsets17 ++ offsets18 ++ offsets19 ++ offsets20 ++ offsets21 ++ offsets22 ++ offsets23 ++ offsets24 ++ offsets25 ++ offsets26 ++ offsets27 ++ offsets28 ++ offsets29 ++ offsets30 ++ offsets31 ++ offsets32 ++ offsets33 ++ offsets34 ++ offsets35 ++ offsets36 ++ offsets37 ++ offsets38 ++ offsets39 ++ offsets40 ++ offsets41 ++ offsets42,
  packed0 ++ packed1 ++ packed2 ++ packed3 ++ packed4 ++ packed5 ++ packed6 ++ packed7 ++ packed8 ++ packed9 ++ packed10 ++ packed11 ++ packed12 ++ packed13,
  columns0 ++ columns1 ++ columns2 ++ columns3 ++ columns4 ++ columns5 ++ columns6 ++ columns7 ++ columns8 ++ columns9 ++ columns10 ++ columns11 ++ columns12 ++ columns13 ++ columns14 ++ columns15 ++ columns16 ++ columns17⟩

def atDomain (s : Fin 1024) := bucketCheck (k:=10) (by decide) actual 8008 s
def atColumn (i : Fin 8008) := binds actual 10 (keyAt actual i.val) i.val
def atWord (i : Fin 2967) := OneDeep.Classification.B15SingleMasks.wordGate (by decide) actual
  ((DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i) OneDeep.Data.Classification.B15OneDeepData.Ten.clauses (OneDeep.Data.Classification.B15OneDeepData.Ten.domains i)
def atMap (i : Fin 3709) := OneDeep.Classification.B15SingleMaps.check (OneDeep.Data.Classification.B15OneDeepData.Ten.clauses i)

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
end

section
namespace DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
open DiskCovering.Geometry.Basic (length)

def atFormat (i : Fin 2967) : Bool :=
  let w := (DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.table.word 3) i
  DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.format (by decide : 0<10) w && DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.format w

open DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus OneDeep.Classification.B15OneDeepOuter DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData (Shape shapeChain)

private def geometryOn (S : Finset (Fin 15)) (w : Word 10) : Bool :=
  if h : GoodSupport S w then
    let ranks := Vector.ofFn (rankSupport S w h)
    let colors := Vector.ofFn (color (by decide) S w)
    let owners := Vector.ofFn (subsetOrder S)
    let faces := collarFaces (by decide) S w
    let neighbors := Vector.ofFn (near (k := 10) faces)
    collarBoundaryCheck ranks.get colors.get &&
      decide (∀ a : Fin 15, ∀ j : Fin 10, a ∈ neighbors.get j ↔
        ∃ i : Fin S.card, owners.get i = a ∧ collarRelated ranks.get colors.get i j)
  else false

private theorem geometryOn_eq (S : Finset (Fin 15)) (w : Word 10) :
    geometryOn S w = geometryCheck (by decide) S w := by
  simp only [geometryOn, geometryCheck, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn]

private def annulusFormat (w : Word 10) : Bool :=
  decide (6 ≤ (Finset.univ.image (support w)).card ∧
    ∀ e : EarChoice, GoodSupport (present e) w → geometryOn (present e) w = true)

private theorem annulusFormat_eq (w : Word 10) :
    annulusFormat w = DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.format (by decide) w := by
  simp only [annulusFormat, DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.format, geometryOn_eq]

private def outsideOf (w : Word 10) (e : EarChoice) : List (Finset (Finset Nat)) :=
  ((states (by decide) w).filter fun s => decide (s.ear = e)).map (outerFaces w)

private theorem outsideOf_mem {w : Word 10} {e : EarChoice} {F : Finset (Finset Nat)} :
    F ∈ outsideOf w e ↔
      ∃ s ∈ states (by decide) w, s.ear = e ∧ outerFaces w s = F := by
  simp only [outsideOf, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

private def colorsFit (colors : List (Fin 10)) (root : Fin 10) : Bool :=
  colors.all fun c => decide (c = root)

private theorem colorsFit_eq (w : Word 10) (e : EarChoice) (p : Shape) (root : Fin 10) :
    colorsFit (((List.finRange (present e).card).filter fun i =>
      decide (DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.internal e p i)).map (color (by decide) (present e) w)) root =
      true ↔ ∀ i, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.internal e p i →
        color (by decide) (present e) w i = root := by
  simp only [colorsFit, List.all_eq_true, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h i hi
    exact h (color (by decide) (present e) w i) ⟨i, hi, rfl⟩
  · rintro h c ⟨i, hi, rfl⟩
    exact h i hi

@[noinline] private def anySubset (outsides : List (Finset (Finset Nat)))
    (permitted : Finset (Finset Nat)) : Bool :=
  outsides.any (fun F => decide (F ⊆ permitted))

@[inline] private def checkWhen (enabled : Bool) (check : Unit → Bool) : Bool :=
  if enabled then check () else true

private theorem checkWhen_eq_true (enabled : Bool) (check : Unit → Bool) :
    checkWhen enabled check = true ↔ (enabled = true → check () = true) := by
  cases enabled <;> simp [checkWhen]

private def shapeFits (w : Word 10) (e : EarChoice) (p : Shape)
    (colors : Fin (present e).card → Fin 10) (outsides : List (Finset (Finset Nat))) : Bool :=
  let len := (shapeChain e p).length
  if len = 3 ∨ len = 4 then
    let interiorColors := ((List.finRange (present e).card).filter fun i =>
      decide (DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.internal e p i)).map colors
    (List.finRange 10).all fun root =>
      checkWhen (colorsFit interiorColors root) (fun _ =>
        anySubset outsides (DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.permitted w e p root))
  else true

private theorem outsideFits (w : Word 10) (e : EarChoice) (p : Shape) (root : Fin 10) :
    anySubset (outsideOf w e) (DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.permitted w e p root) = true ↔
      ∃ s ∈ states (by decide) w, s.ear = e ∧
        outerFaces w s ⊆ DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.permitted w e p root := by
  simp only [anySubset, List.any_eq_true, decide_eq_true_eq, outsideOf_mem]
  constructor
  · rintro ⟨F, ⟨s, hs, he, rfl⟩, hF⟩
    exact ⟨s, hs, he, hF⟩
  · rintro ⟨s, hs, he, hF⟩
    exact ⟨outerFaces w s, ⟨s, hs, he, rfl⟩, hF⟩

private theorem shapeFits_eq (w : Word 10) (e : EarChoice) (p : Shape)
    (hg : GoodSupport (present e) w) :
    shapeFits w e p (color (by decide) (present e) w) (outsideOf w e) = true ↔
      ∀ root, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.Ready w e p root → ∃ s ∈ states (by decide) w,
        s.ear = e ∧ outerFaces w s ⊆ DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.permitted w e p root := by
  by_cases hl : (shapeChain e p).length = 3 ∨ (shapeChain e p).length = 4
  · simp only [shapeFits, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.Ready, hg, hl, true_and, ite_true,
      List.all_eq_true, List.mem_finRange, true_implies, checkWhen_eq_true, colorsFit_eq,
      outsideFits]
  · simp [shapeFits, hl, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.Ready]

private def checkEar (w : Word 10) (e : EarChoice) : Bool :=
  if GoodSupport (present e) w then
    let outsides := outsideOf w e
    let colors := Vector.ofFn (color (by decide) (present e) w)
    (List.finRange 15).all fun owner => (List.finRange 4).all fun width =>
      shapeFits w e (owner, width) colors.get outsides
  else true

private theorem checkEar_eq (w : Word 10) (e : EarChoice) :
    checkEar w e = true ↔ ∀ p root, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.Ready w e p root →
      ∃ s ∈ states (by decide) w, s.ear = e ∧
        outerFaces w s ⊆ DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.permitted w e p root := by
  by_cases hg : GoodSupport (present e) w
  · simp only [checkEar, ite_eq_left hg, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, List.all_eq_true,
      List.mem_finRange, true_implies, shapeFits_eq _ _ _ hg]
    exact ⟨fun h p => h p.1 p.2, fun h a b => h (a, b)⟩
  · simp [checkEar, hg, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.Ready]

private def attachmentFormat (w : Word 10) : Bool :=
  ears.all (checkEar w)

private theorem attachmentFormat_eq (w : Word 10) :
    attachmentFormat w = DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.format w := by
  apply Bool.eq_iff_iff.mpr
  have hformat : DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.format w = true ↔
      DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.FormatPass w :=
    @decide_eq_true_iff _ (DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.formatDecision w)
  rw [hformat]
  simp only [attachmentFormat, DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData.FormatPass, List.all_eq_true,
    checkEar_eq]
  have mem (e : EarChoice) : e ∈ ears := by
    cases e <;> simp [ears]
  exact ⟨fun h e => h e (mem e), fun h e _ => h e⟩

/-- Reuse the decoded word, collar geometry and attachment states within each test. -/
@[no_expose] def atFormatFast (i : Fin 2967) : Bool :=
  let code := DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.targets[i.val]!
  let digits := Vector.ofFn (DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.decode (k := 10) 3 code)
  annulusFormat digits.get && attachmentFormat digits.get

@[csimp] theorem atFormat_eq_fast : atFormat = atFormatFast := by
  funext i
  simp only [atFormat, atFormatFast, DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue.Table.word,
    DiskCovering.N27.Lower.B15.K10.Classification.B15TenOrderedSupportData.targets_binding, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    annulusFormat_eq, attachmentFormat_eq]

end DiskCovering.N27.Lower.B15.K10.Single.Classification.B15SingleTen
end
