module

public import DiskCovering.N27.Lower.B15.K10.Bundle00
public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.B15.Elimination.TenAnnulus
public import DiskCovering.N27.Lower.B15.Elimination.AdditionalOrdinary.TwoDeep.Catalog
public import DiskCovering.N27.Lower.B15.Elimination.Bundle01
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyActual
public import DiskCovering.N27.Lower.B15.K10.OneDeepProfiles
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part01
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part02
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Part03
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.TailPart00
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.TailPart01
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part00
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part01
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part02
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part03
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part04
public import DiskCovering.N27.Lower.B15.K10.SharedCoreChecks.Part05
public import DiskCovering.N27.Lower.Residual.CompactSourceMapImages
public import DiskCovering.Exact.Certificate.FiniteBitset
public import Std.Data.HashMap

@[expose] public section

section
/-! Full finite B15/k10/d2/a0 census.  Sources retain their exact scope;
literal path certificates and ordinary prices share one required-edge
interface.  TwoDeepGraph.reconstruct_exact is the only central compression.
-/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual Elimination.Residual.B15TenRelabel Elimination.Residual.B15TenAnnulus DiskCovering.Exact.Certificate.TwoDeepGraph
open DiskCovering.N27.Lower.Classification.BoundarySourceRealization
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 65536

inductive Kind (p : ℕ) where
  | legacy : Fin 574 → Kind p
  | ordinary : Fin 1118 → Kind p
  | path : Fin p → Kind p
  deriving DecidableEq, Repr

structure Source (p : ℕ) where
  kind : Kind p
  relative : Elimination.Residual.B15TenRelabel.Data
  center : Fin 27 → Fin 27
  required : List (Fin 27 × Fin 27)

def Source.data {p : ℕ} (s : Source p) (paths : Fin p → Residual.ActualPathFarkas.Certificate 15) : DiskCovering.N27.Lower.Residual.Data :=
  match s.kind with
  | .legacy i => Elimination.Ordinary.Residual.B15Ordinary.allData i
  | .ordinary i => Elimination.AdditionalOrdinary.TwoDeep.Residual.B15TwoDeep.data i
  | .path i => (paths i).data

/-- Physical face arms in source order, with one running weight address per row. -/
@[noinline] def faceArmRows (d : DiskCovering.N27.Lower.Residual.Data) : Array (List ℕ) := Id.run do
  let weights := d.weights.toArray
  let mut offset := 0
  let mut rows := #[]
  for face in d.geometry.faces do
    let active := (face.zipIdx.filter fun vi =>
      !d.positiveScope || decide (0 < (weights[offset + vi.2]?).getD 0)).map Prod.fst
    rows := rows.push active
    offset := offset + face.length
  return rows

def Source.mapping {p : ℕ} (s : Source p) (paths : Fin p → Residual.ActualPathFarkas.Certificate 15) :
    Residual.SourceGraphMap.Map 27 :=
  let rows := faceArmRows (s.data paths)
  { center := fun v => s.center (DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label v)
    image := fun f j =>
      let vs := (rows[f]?).getD []
      s.center (DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label (vs.getD j.val (vs.getD 0 0))) }
def Source.faces {p : ℕ} (s : Source p) : Finset (Finset ℕ) :=
  s.required.toFinset.image (fun p => {p.1.val,p.2.val})
def Source.check {p : ℕ} (s : Source p) (paths : Fin p → Residual.ActualPathFarkas.Certificate 15) : Bool :=
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check (s.mapping paths)
    (DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.canonical (owner s.relative) s.faces) (s.data paths)

private def toOwnerDihedral (r : Elimination.Residual.B15TenRelabel.Data) : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 10 :=
  ⟨r.ownerReverse, r.ownerBase, r.shellReverse, r.shellBase⟩

theorem Source.mapping_checked {p : ℕ} (s : Source p)
    (paths : Fin p → Residual.ActualPathFarkas.Certificate 15) (hs : s.check paths=true)
    (r : Elimination.Residual.B15TenRelabel.Data) :
    (s.mapping paths).check (faceGraph (ownerEquiv r) (frame (compose r s.relative)) s.faces)
      (s.data paths)=true :=
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check_target (s.mapping paths) (s.data paths) (owner s.relative)
    s.faces (ownerEquiv r) (toBoundary (compose r s.relative))
    (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner_compose (by decide) (toOwnerDihedral r)
      (toOwnerDihedral s.relative)) hs

def annulusAdj (w : Fin 2967) (e : EarChoice) (a b : Fin 27) : Bool :=
  decide (a≠b ∧ ∃ f∈annulus w e,a.val∈f ∧ b.val∈f)
def adjacency (w : Fin 2967) (e : EarChoice) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (a b : Fin 27) : Bool :=
  if ha : 15≤a.val then
    if hb : 15≤b.val then d.adj ⟨a.val-15,by have := a.isLt;omega⟩
      ⟨b.val-15,by have := b.isLt;omega⟩
    else annulusAdj w e a b
  else annulusAdj w e a b
def Source.supported {p : ℕ} (s : Source p) (w : Fin 2967) (e : EarChoice)
    (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) : Bool :=
  s.required.all (fun p => decide (p.1=p.2) || adjacency w e d p.1 p.2)

def shellOnly (s : Fin 10 → Fin 10 → Bool) : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10 :=
  ⟨s,fun _ => false,fun _ => false,false⟩
def rimOnly : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10 := shellOnly rim
def singleChord (a b : Fin 10) : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10 :=
  shellOnly (fun x y => rim x y || decide ((x=a ∧ y=b) ∨ (x=b ∧ y=a)))
def earIndex : EarChoice → Fin 16
  | none => 0
  | some a => ⟨a.val+1,by have := a.isLt;omega⟩

structure Table (p n m : ℕ) where
  paths : Fin p → Residual.ActualPathFarkas.Certificate 15
  source : Fin n → Source p
  wordEarly : Fin 2967 → List (Fin n)
  outerEarly : Fin 2967 → Fin 16 → List (Fin n)
  slot : Fin 2967 → Fin 16 → Option (Fin m)
  word : Fin m → Fin 2967
  ear : Fin m → EarChoice
  chordCount : Fin m → Fin 14
  chord : Fin m → Fin 13 → Fin 10 × Fin 10
  blocked : Fin m → List ((Fin 10 × Fin 10) × Fin n)
  late : Fin m → List (Fin n)

variable {p n m : ℕ}
def Table.frontCovered (t : Table p n m) (w : Fin 2967) (e : EarChoice) : Bool :=
  ((t.wordEarly w)++(t.outerEarly w (earIndex e))).any
    (fun i => (t.source i).supported w e rimOnly)
def Table.frontCheck (t : Table p n m) (w : Fin 2967) : Bool := decide (
  ∀ e : EarChoice,GoodSupport (present e) w → t.frontCovered w e=true ∨
    ∃ s : Fin m,t.slot w (earIndex e)=some s ∧ t.word s=w ∧ t.ear s=e)

def AllowedChord (w : Fin 2967) (e : EarChoice) (a b : Fin 10) : Prop :=
  a<b ∧ rim a b=false ∧ Disjoint (near w e a) (near w e b) ∧
    ∀ i∈near w e a,∀ j∈near w e b,DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j≤5
instance (w : Fin 2967) (e : EarChoice) (a b : Fin 10) : Decidable (AllowedChord w e a b) :=
  decidable_of_iff ((decide (a < b ∧ rim a b = false ∧ Disjoint (near w e a) (near w e b)) &&
    (near w e a).checkAll (fun i => (near w e b).checkAll (fun j =>
      decide (DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j ≤ 5)))) = true)
    (by simp [AllowedChord, Bool.and_eq_true, and_assoc])

def blockedChord {n : ℕ} (rows : List ((Fin 10 × Fin 10) × Fin n)) (a b : Fin 10) : Bool :=
  rows.any (fun z => decide (z.1 = (a,b)))

private theorem blockedChord_sound {n : ℕ} (rows : List ((Fin 10 × Fin 10) × Fin n))
    (a b : Fin 10) (h : blockedChord rows a b = true) : ∃ j : Fin n, ((a,b),j) ∈ rows := by
  obtain ⟨⟨pair,j⟩, hm, hpair⟩ := List.any_eq_true.mp h
  have he : pair = (a,b) := of_decide_eq_true hpair
  exact ⟨j, he ▸ hm⟩

def Table.formatAt (t : Table p n m) (s : Fin m) : Bool :=
  decide (∀ a b, AllowedChord (t.word s) (t.ear s) a b →
    (∃ i : Fin 13, i.val < (t.chordCount s).val ∧ t.chord s i = (a,b)) ∨
    blockedChord (t.blocked s) a b = true) &&
  (t.blocked s).all (fun z =>
    (t.source z.2).supported (t.word s) (t.ear s) (singleChord z.1.1 z.1.2))

def Table.formatCheck (t : Table p n m) : Bool := (List.finRange m).all t.formatAt

theorem Table.format_sound (t : Table p n m) (h : t.formatCheck = true) :
    (∀ s a b, AllowedChord (t.word s) (t.ear s) a b →
      (∃ i : Fin 13, i.val < (t.chordCount s).val ∧ t.chord s i = (a,b)) ∨
      (∃ j : Fin n, ((a,b),j) ∈ t.blocked s)) ∧
    (∀ s z, z ∈ t.blocked s →
      (t.source z.2).supported (t.word s) (t.ear s) (singleChord z.1.1 z.1.2) = true) := by
  have each (s : Fin m) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h s (List.mem_finRange s))
  constructor
  · intro s a b hc
    rcases (of_decide_eq_true (each s).1) a b hc with hl | hr
    · exact Or.inl hl
    · exact Or.inr (blockedChord_sound (t.blocked s) a b hr)
  · intro s z hz
    exact List.all_eq_true.mp (each s).2 z hz

def Table.selected (t : Table p n m) (s : Fin m) (flags : Fin 8192) (i : Fin 13) : Bool :=
  decide (i.val<(t.chordCount s).val) && mask flags i
def Table.shell (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (a b : Fin 10) : Bool :=
  rim a b || decide (∃ i : Fin 13,t.selected s flags i=true ∧
    (t.chord s i=(a,b) ∨ t.chord s i=(b,a)))
def Table.skeletonGood (t : Table p n m) (s : Fin m) (flags : Fin 8192) : Prop :=
  (∀ i j : Fin 13,t.selected s flags i=true → t.selected s flags j=true →
    ¬Crossing (t.chord s i).1 (t.chord s i).2 (t.chord s j).1 (t.chord s j).2) ∧
  (∀ a b : Fin 10,t.shell s flags a b=true →
    (thirds (t.shell s flags) a b).card≤target a b)
instance (t : Table p n m) (s : Fin m) (flags : Fin 8192) :
    Decidable (t.skeletonGood s flags) := by unfold Table.skeletonGood;infer_instance

abbrev NoSplitAt := DiskCovering.N27.Lower.B15.K10.Classification.B15TenLeftMasks.NoSplitAt

def Table.coreGood (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) : Prop :=
  IncidenceValid d ∧
  (∀ i : Fin 13,t.selected s flags i=true →
    NoSplitAt (t.chord s i) d.left ∧ NoSplitAt (t.chord s i) d.right) ∧
  4≤leftDegree d ∧ 4≤rightDegree d ∧
  (∀ j : Fin 10,4≤(near (t.word s) (t.ear s) j).card+shellDegree d j)
instance (t : Table p n m) (s : Fin m) (flags : Fin 8192)
    (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) : Decidable (t.coreGood s flags d) := by
  unfold Table.coreGood
  infer_instance
def Table.covered (t : Table p n m) (s : Fin m) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) : Bool :=
  (t.late s).any (fun i => (t.source i).supported (t.word s) (t.ear s) d)
theorem widthBound (width : Fin 14) : 2^width.val ≤ 8192 := by
  have hb : ∀ n : Fin 14, 2^n.val ≤ 8192 := by decide
  exact hb width

def widenFlags (width : Fin 14) (code : Fin (2^width.val)) : Fin 8192 :=
  ⟨code.val, lt_of_lt_of_le code.isLt (widthBound width)⟩

def restrictFlags (width : Fin 14) (f : Fin 8192) : Fin (2^width.val) :=
  encodeMask14 (k := width.val) (by have := width.isLt; omega)
    (fun j : Fin width.val => mask (k := 13) f ⟨j.val, by have := j.isLt; have := width.isLt; omega⟩)

theorem selected_restrict (t : Table p n m) (s : Fin m) (flags : Fin 8192) :
    t.selected s (widenFlags (t.chordCount s) (restrictFlags (t.chordCount s) flags)) =
      t.selected s flags := by
  funext i
  by_cases hi : i.val < (t.chordCount s).val
  · let j : Fin (t.chordCount s).val := ⟨i.val, hi⟩
    have h := congrFun (mask_encode14 (k := (t.chordCount s).val)
      (by have := (t.chordCount s).isLt; omega)
      (fun z => mask (k := 13) flags ⟨z.val, by have := z.isLt; have := (t.chordCount s).isLt; omega⟩)) j
    simp only [Table.selected, decide_eq_true hi, Bool.true_and]
    unfold mask at h ⊢
    dsimp only [widenFlags, restrictFlags, j] at h ⊢
    exact h
  · simp only [Table.selected, decide_eq_false hi, Bool.false_and]

theorem shell_congr (t : Table p n m) (s : Fin m) {u v : Fin 8192}
    (h : t.selected s u = t.selected s v) : t.shell s u = t.shell s v := by
  funext a b
  simp only [Table.shell, h]

theorem noSplitAt_of_unsplit {d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10} {x : Fin 10 → Bool}
    (hu : Unsplit d.shell x) (a b : Fin 10) (hab : d.shell a b=true) : NoSplitAt (a,b) x := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨v,hv,hx⟩⟩
  apply hu a b c v ?_ hab ⟨hc,hx⟩
  rcases hv with hva|hbv
  · exact Or.inr (Or.inr (Or.inr ⟨hva,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hbv⟩

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite
end

section
namespace DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFamilyData.Fifteen
open DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen (families)
open DiskCovering.N27.Lower.Classification.OneDeepFamily

theorem exists_certificate (i : Fin 9) : ∃ c : Certificate, c.check (families i) = true := by
  fin_cases i
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row00.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row01.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row02.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row03.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row04.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row05.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row06.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row07.exists_certificate
  · exact DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Row08.exists_certificate

end DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFamilyData.Fifteen

namespace DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.ActualCompetitor (blockDeep boundaryCycleOfBlock cycleSupportOwner endpointHalfCharge familyMix family_contribution family_total_budget interfaceShell interfaceShell_card_eq_cycle_length outsideBlock owners physicalSupportCharge priceAuxiliary priceOwner priceOwnerRadius_mem priceVertex scalar_lift_admissible scaledDeep scaledDeep_eccentricity)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length length_nonneg)
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepPriceChecker DiskCovering.N27.Lower.Classification.OneDeepMass DiskCovering.N27.Lower.Classification.OneDeepFamily
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem fifteen_ten_oneDeep_excluded (hB : C.owners.card = 15)
    (hk : C.interfaceShell.card = 10) (hdeep : C.blockDeep.card = 1)
    (haux : C.outsideBlock.card = 0) : False := by
  let owner := C.cycleSupportOwner
  have hk' : C.boundaryCycleOfBlock.length = 10 :=
    C.interfaceShell_card_eq_cycle_length.symm.trans hk
  have hscalar : scalarAdmissible 15 (used owner).card (repeated owner).card = true := by
    simpa only [hB, Nat.add_zero] using C.scalar_lift_admissible 0
  have hKM := used_add_repeated_le owner
  have hMK := repeated_le_used owner
  have hKM' : (used owner).card + (repeated owner).card ≤ 10 := hKM.trans_eq hk'
  have gate := DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.excess_check
  unfold DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.excessCheck at gate
  have hexcess : 8 ≤ (used owner).card + (repeated owner).card :=
    (of_decide_eq_true gate)
      ⟨(used owner).card, by omega⟩ ⟨(repeated owner).card, by omega⟩ hMK hKM' hscalar
  have hmax : ∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o ≤ 4 :=
    multiplicity_le_four_of_excess owner (by omega)
  let n1 := classCount owner 1
  let n2 := classCount owner 2
  let n3 := classCount owner 3
  let n4 := classCount owner 4
  have hweighted : n1 + 2 * n2 + 3 * n3 + 4 * n4 = 10 :=
    (classCount_weighted owner hmax).trans hk'
  have hK : n1 + n2 + n3 + n4 = (used owner).card := classCount_sum owner hmax
  have hM : n2 + n3 + n4 = (repeated owner).card := classCount_repeated owner hmax
  rw [← hK, ← hM] at hscalar
  obtain ⟨band, hband⟩ := DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.bands_cover
    (v := length C.scaledDeep) ⟨length_nonneg _, by
      rw [eccentricity_cast]
      exact C.scaledDeep_eccentricity hdeep⟩
  let index := DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.selected n2 n3 band
  let f := DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.families index
  have hprofile := DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.profile_sound (s := n1) (d := n2) (t := n3) (q := n4)
    (by omega) (by omega) (by omega) (by omega) band hweighted hscalar
  change (∀ i : Fin 4, 0 < counts n1 n2 n3 n4 i → f.active i = true) ∧
    f.base.low ≤ DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.bandLow band ∧
    DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.bandHigh band ≤ f.base.high ∧
    DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost f n1 n2 n3 n4 < piLower * f.base.totalMass at hprofile
  obtain ⟨hactiveProfile, hlo, hhi, hbudget⟩ := hprofile
  obtain ⟨c, hc⟩ := OneDeepFamilyData.Fifteen.exists_certificate index
  change c.check f = true at hc
  have hactive (o : Fin C.owners.card) (ho : o ∈ used owner) :
      f.active (fourSlot (DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity owner o)) = true := by
    apply hactiveProfile
    have he (i : Fin 4) : counts n1 n2 n3 n4 i = classCount owner (i.val + 1) := by
      fin_cases i <;> simp only [counts, Fin.reduceFinMk, Matrix.cons_val] <;>
        dsimp [n1, n2, n3, n4]
    rw [he]
    exact fourSlot_active_count owner o ho (hmax o)
  have hfband : length C.scaledDeep ∈ Set.Icc (f.base.low : ℝ) (f.base.high : ℝ) := by
    exact ⟨(by exact_mod_cast hlo : (f.base.low : ℝ) ≤ DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.bandLow band).trans hband.1,
      hband.2.trans (by exact_mod_cast hhi)⟩
  have hpaid := DiskCovering.N27.Lower.Classification.HalfIncidenceAccounting.paid_bound_four owner
    (finRotate C.boundaryCycleOfBlock.length)
    (C.familyMix f) C.physicalSupportCharge (C.priceOwner f.base)
    C.endpointHalfCharge (C.priceVertex f.base) (f.base.totalMass : ℝ)
    (C.priceAuxiliary f.base) f.base.outerLimit (fun i => (f.limits i : ℝ))
    (by omega) hmax (C.family_total_budget hdeep f c hc hfband hactive)
    (C.family_contribution hdeep f c hc hfband hmax hactive)
    (fun o ho => (c.outer_price hc (C.priceOwnerRadius_mem o)).le)
  have hout : C.outsideBlock = ∅ := Finset.card_eq_zero.mp haux
  have hextra : C.priceAuxiliary f.base = 0 := by simp only [priceAuxiliary, hout, Finset.sum_empty]
  have hBR : (C.owners.card : ℝ) = 15 := by exact_mod_cast hB
  rw [hBR, hextra, add_zero] at hpaid
  have hKR : (n1 : ℝ) + n2 + n3 + n4 = (used owner).card := by exact_mod_cast hK
  have hcost : (DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) =
      (n1 : ℝ) * f.limits 0 + 2 * n2 * f.limits 1 +
      3 * n3 * f.limits 2 + 4 * n4 * f.limits 3 +
      (15 - ((used owner).card : ℝ)) * f.base.outerLimit := by
    unfold DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost
    push_cast
    rw [← hKR]
    ring
  have hbad : Real.pi * (f.base.totalMass : ℝ) < DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost f n1 n2 n3 n4 := by
    rw [hcost]
    exact hpaid
  have hmass := f.base.analytic_totalMass_pos (c.base_analytic hc)
  have hupper : (DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) < Real.pi * f.base.totalMass :=
    (by exact_mod_cast hbudget : (DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen.cost f n1 n2 n3 n4 : ℝ) <
      (piLower : ℝ) * f.base.totalMass).trans
        (mul_lt_mul_of_pos_right piLower_lt hmass)
  exact (lt_asymm hbad hupper).elim

end
end DiskCovering.N27.Lower.B15.K10.Classification.ActualCompetitor
end

section
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore

def checkedRows (rows : List CoreRow) (h : rows.all CoreRow.check = true) :
    List {r : CoreRow // r.check = true} :=
  List.pmap (P := fun r => CoreRow.check r = true) (fun r checked => ⟨r, checked⟩) rows
    ((List.all_eq_true (p := CoreRow.check) (l := rows)).mp h)

def rows : List {r : CoreRow // r.check = true} :=
  ([checkedRows SharedCoreData.Classification.B15TenSharedCore.Block000.rows SharedCoreChecks.Classification.B15TenSharedCore.Block000.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block001.rows SharedCoreChecks.Classification.B15TenSharedCore.Block001.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block002.rows SharedCoreChecks.Classification.B15TenSharedCore.Block002.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block003.rows SharedCoreChecks.Classification.B15TenSharedCore.Block003.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block004.rows SharedCoreChecks.Classification.B15TenSharedCore.Block004.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block005.rows SharedCoreChecks.Classification.B15TenSharedCore.Block005.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block006.rows SharedCoreChecks.Classification.B15TenSharedCore.Block006.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block007.rows SharedCoreChecks.Classification.B15TenSharedCore.Block007.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block008.rows SharedCoreChecks.Classification.B15TenSharedCore.Block008.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block009.rows SharedCoreChecks.Classification.B15TenSharedCore.Block009.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block010.rows SharedCoreChecks.Classification.B15TenSharedCore.Block010.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block011.rows SharedCoreChecks.Classification.B15TenSharedCore.Block011.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block012.rows SharedCoreChecks.Classification.B15TenSharedCore.Block012.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block013.rows SharedCoreChecks.Classification.B15TenSharedCore.Block013.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block014.rows SharedCoreChecks.Classification.B15TenSharedCore.Block014.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block015.rows SharedCoreChecks.Classification.B15TenSharedCore.Block015.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block016.rows SharedCoreChecks.Classification.B15TenSharedCore.Block016.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block017.rows SharedCoreChecks.Classification.B15TenSharedCore.Block017.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block018.rows SharedCoreChecks.Classification.B15TenSharedCore.Block018.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block019.rows SharedCoreChecks.Classification.B15TenSharedCore.Block019.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block020.rows SharedCoreChecks.Classification.B15TenSharedCore.Block020.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block021.rows SharedCoreChecks.Classification.B15TenSharedCore.Block021.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block022.rows SharedCoreChecks.Classification.B15TenSharedCore.Block022.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block023.rows SharedCoreChecks.Classification.B15TenSharedCore.Block023.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block024.rows SharedCoreChecks.Classification.B15TenSharedCore.Block024.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block025.rows SharedCoreChecks.Classification.B15TenSharedCore.Block025.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block026.rows SharedCoreChecks.Classification.B15TenSharedCore.Block026.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block027.rows SharedCoreChecks.Classification.B15TenSharedCore.Block027.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block028.rows SharedCoreChecks.Classification.B15TenSharedCore.Block028.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block029.rows SharedCoreChecks.Classification.B15TenSharedCore.Block029.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block030.rows SharedCoreChecks.Classification.B15TenSharedCore.Block030.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block031.rows SharedCoreChecks.Classification.B15TenSharedCore.Block031.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block032.rows SharedCoreChecks.Classification.B15TenSharedCore.Block032.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block033.rows SharedCoreChecks.Classification.B15TenSharedCore.Block033.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block034.rows SharedCoreChecks.Classification.B15TenSharedCore.Block034.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block035.rows SharedCoreChecks.Classification.B15TenSharedCore.Block035.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block036.rows SharedCoreChecks.Classification.B15TenSharedCore.Block036.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block037.rows SharedCoreChecks.Classification.B15TenSharedCore.Block037.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block038.rows SharedCoreChecks.Classification.B15TenSharedCore.Block038.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block039.rows SharedCoreChecks.Classification.B15TenSharedCore.Block039.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block040.rows SharedCoreChecks.Classification.B15TenSharedCore.Block040.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block041.rows SharedCoreChecks.Classification.B15TenSharedCore.Block041.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block042.rows SharedCoreChecks.Classification.B15TenSharedCore.Block042.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block043.rows SharedCoreChecks.Classification.B15TenSharedCore.Block043.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block044.rows SharedCoreChecks.Classification.B15TenSharedCore.Block044.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block045.rows SharedCoreChecks.Classification.B15TenSharedCore.Block045.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block046.rows SharedCoreChecks.Classification.B15TenSharedCore.Block046.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block047.rows SharedCoreChecks.Classification.B15TenSharedCore.Block047.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block048.rows SharedCoreChecks.Classification.B15TenSharedCore.Block048.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block049.rows SharedCoreChecks.Classification.B15TenSharedCore.Block049.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block050.rows SharedCoreChecks.Classification.B15TenSharedCore.Block050.checked,
    checkedRows SharedCoreData.Classification.B15TenSharedCore.Block051.rows SharedCoreChecks.Classification.B15TenSharedCore.Block051.checked] : List (List {r : CoreRow // r.check = true})).flatten

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
end

section
/-! Complete compact B15 ten-shell finite table. Original source and state keys
are retained. Required physical pairs, padding and the word/ear slot table are
reconstructed from the unique source data and the same global center map.
The unchanged map/front/core predicates remain the acceptance conditions. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.CompactB15TenLayer
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite Elimination.Residual.B15TenAnnulus
open Residual.PhaseClosure.CompactSourcesCodec Residual.CompactGeneralOrdinary

abbrev Maps := 14767
abbrev States := 1832
abbrev Paths := 1167

def kind : Parser (Kind Paths) := do
  match ← nat with
  | 0 => return .legacy (← fin 574)
  | 1 => return .ordinary (← fin 1118)
  | 2 => return .path (← fin Paths)
  | _ => reject

def requiredPairs (d : DiskCovering.N27.Lower.Residual.Data) (center : Fin 27 → Fin 27) : List (Fin 27 × Fin 27) :=
  let facePairs (face : List ℕ) : List (Fin 27 × Fin 27) :=
    let vertices := (face.map fun v => center (Residual.CompactSourceMapImages.label v)).toFinset.sort (· ≤ ·)
    match vertices with
    | [a] => [(a, a)]
    | _ => vertices.flatMap fun a => vertices.filterMap fun b => if a < b then some (a, b) else none
  let withDuplicates := (DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite.faceArmRows d).foldl (fun acc f => facePairs f ++ acc) []
  ((withDuplicates.map toLex).toFinset.sort (· ≤ ·)).map ofLex

def source (paths : Fin Paths → Residual.ActualPathFarkas.Certificate 15) : Parser (Source Paths) := do
  let k ← kind
  let reverse ← bool
  let base ← fin 15
  let centers ← vector 27 (fin 27)
  let initial : Source Paths := ⟨k,⟨reverse,base,false,0⟩,centers,[]⟩
  pure { initial with required := requiredPairs (initial.data paths) centers }

structure State where
  word : Fin 2967
  ear : EarChoice
  chords : List (Fin 10 × Fin 10)
  bounded : chords.length < 14
  blocked : List ((Fin 10 × Fin 10) × Fin Maps)
  late : List (Fin Maps)

def state : Parser State := do
  let word ← fin 2967
  let ear ← option (fin 15)
  let chords ← list (pair (fin 10) (fin 10))
  if h : chords.length < 14 then
    let blocked ← list (pair (pair (fin 10) (fin 10)) (fin Maps))
    let late ← list (fin Maps)
    pure ⟨word,ear,chords,h,blocked,late⟩
  else reject

def document (paths : Fin Paths → Residual.ActualPathFarkas.Certificate 15) : Parser (Table Paths Maps States) := do
  let version ← nat
  if version ≠ 1 then reject else
    let sources ← vector Maps (source paths)
    let wordEarly ← vector 2967 (list (fin Maps))
    let sparse ← list (pair (pair (fin 2967) (fin 16)) (list (fin Maps)))
    let states ← vector States state
    let outer := sparse.foldl (fun rows r =>
      rows.modify r.1.1.val (fun row => row.set! r.1.2.val r.2))
      (Array.replicate 2967 (Array.replicate 16 ([] : List (Fin Maps))))
    let slots := (List.finRange States).foldl (fun rows i =>
      rows.modify (states i).word.val (fun row =>
        row.set! (earIndex (states i).ear).val (some i)))
      (Array.replicate 2967 (Array.replicate 16 (none : Option (Fin States))))
    pure {
      paths := paths
      source := sources
      wordEarly := wordEarly
      outerEarly := fun w e => (outer[w.val]?.getD #[])[e.val]?.getD []
      slot := fun w e => (slots[w.val]?.getD #[])[e.val]?.getD none
      word := fun i => (states i).word
      ear := fun i => (states i).ear
      chordCount := fun i => ⟨(states i).chords.length,(states i).bounded⟩
      chord := fun i j => (states i).chords.getD j.val (0,0)
      blocked := fun i => (states i).blocked
      late := fun i => (states i).late }

def empty (paths : Fin Paths → Residual.ActualPathFarkas.Certificate 15) : Table Paths Maps States := {
  paths := paths
  source := fun _ => ⟨.legacy 0,⟨false,0,false,0⟩,fun _ => 0,[]⟩
  wordEarly := fun _ => []
  outerEarly := fun _ _ => []
  slot := fun _ _ => none
  word := fun _ => 0
  ear := fun _ => none
  chordCount := fun _ => 0
  chord := fun _ _ => (0,0)
  blocked := fun _ => []
  late := fun _ => [] }

def decode (paths : Fin Paths → Residual.ActualPathFarkas.Certificate 15) (code : String) :=
  parseCompressed (document paths) code

end DiskCovering.N27.Lower.B15.K10.Classification.CompactB15TenLayer
end

section
/-! Physical edge membership masks for each shared shell, in its original completion numbering. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
open DiskCovering.Exact.Certificate.TwoDeepGraph

theorem full_bit (r : CoreRow) (h : r.check = true) (i : Fin r.count) :
    r.full.testBit i.val = true :=
  (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i))).1

theorem edge_bit (r : CoreRow) (h : r.check = true) (i : Fin r.count) (a b : Fin 12) :
    (r.edge a b).testBit i.val = (r.graph i).adj a b :=
  (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i))).2 a b

abbrev Checked := {r : CoreRow // r.check = true}

def registry : Std.HashMap Nat Checked := rows.foldl (fun m r => m.insert r.val.key r) {}

/-- Intersect variable-length physical requirements, with an explicit finite universe. -/
def meet (full : Nat) (xs : List Nat) : Nat := xs.foldr (· &&& ·) full

theorem meet_bit {full pos : Nat} (xs : List Nat) (h : full.testBit pos = true) :
    (meet full xs).testBit pos = true ↔ ∀ v ∈ xs, v.testBit pos = true := by
  induction xs with
  | nil => simp [meet,h]
  | cons a xs ih =>
      change (a &&& meet full xs).testBit pos = true ↔ _
      rw [Nat.testBit_and,Bool.and_eq_true,ih]
      simp

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore
end

section
/-! A whole family of central graphs is covered by a union of physical source masks.
The global completion index has no owner word or ear coordinate. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCoverage
open DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCore DiskCovering.N27.Lower.Residual Elimination.Residual.B15TenAnnulus DiskCovering.Exact.Certificate.TwoDeepGraph

structure Exterior where
  edges : Vector (Vector Bool 27) 27
  deriving DecidableEq, Repr

def Exterior.edge (o : Exterior) (a b : Fin 27) := (o.edges.get a).get b

@[noinline] def exterior (w : Fin 2967) (e : EarChoice) : Exterior where
  edges := (DiskCovering.Exact.Certificate.FiniteTable.materialize (annulusAdj w e)).rows

private theorem exterior_edge (w : Fin 2967) (e : EarChoice) :
    (exterior w e).edge = annulusAdj w e :=
  DiskCovering.Exact.Certificate.FiniteTable.materialize_get _

def pairMask (o : Exterior) (p : CoreRow) (a b : Fin 27) : Nat :=
  if a=b then p.full
  else if ha : 15 ≤ a.val then
    if hb : 15 ≤ b.val then p.edge ⟨a.val-15,by have := a.isLt; omega⟩ ⟨b.val-15,by have := b.isLt; omega⟩
    else if o.edge a b then p.full else 0
  else if o.edge a b then p.full else 0

private theorem pair_bit (w : Fin 2967) (e : EarChoice) (r : CoreRow) (checked : r.check = true) (i : Fin r.count) (a b : Fin 27) :
    (pairMask (exterior w e) r a b).testBit i.val =
      (decide (a=b) || adjacency w e (r.graph i) a b) := by
  by_cases hab : a=b
  · simp only [pairMask,ite_eq_left hab,full_bit r checked i,decide_eq_true hab,Bool.true_or]
  · simp only [pairMask,ite_eq_right hab,decide_eq_false hab,Bool.false_or,adjacency,exterior_edge]
    by_cases ha : 15 ≤ a.val <;> by_cases hb : 15 ≤ b.val <;>
      simp only [ha,hb,dite_eq_left,edge_bit r checked i] <;>
      cases annulusAdj w e a b <;> simp [full_bit r checked i]

def ruleMask (o : Exterior) (p : CoreRow) (need : List (Fin 27 × Fin 27)) : Nat :=
  meet p.full (need.map (fun ab => pairMask o p ab.1 ab.2))

def paid {P N M : ℕ} (t : Table P N M) (s : Fin M) (o : Exterior) (p : CoreRow) : Nat :=
  DiskCovering.Exact.Certificate.FiniteBitset.union ((t.late s).map (fun k => ruleMask o p (t.source k).required))

private theorem paid_sound {P N M : ℕ} (t : Table P N M) (s : Fin M) (r : CoreRow) (checked : r.check = true) (i : Fin r.count)
    (h : (paid t s (exterior (t.word s) (t.ear s)) r).testBit i.val = true) :
    t.covered s (r.graph i) = true := by
  obtain ⟨v,hv,hvbit⟩ := (DiskCovering.Exact.Certificate.FiniteBitset.mem_union _ _).mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  apply List.any_eq_true.mpr
  refine ⟨k,hk,List.all_eq_true.mpr ?_⟩
  intro ab hab
  have hb := (meet_bit _ (full_bit r checked i)).mp hvbit _
    (List.mem_map.mpr ⟨ab,hab,rfl⟩)
  simpa only [pair_bit _ _ r checked i] using hb

def rowGate {P N M : ℕ} (t : Table P N M) (s : Fin M) (o : Exterior) (key : Nat) : Bool :=
  match registry[key]? with
  | none => false
  | some p => decide (p.val.key = key ∧
      (p.val.full &&& paid t s o p.val) = p.val.full)

def gate {P N M : ℕ} (t : Table P N M) (s : Fin M) : Bool :=
  let o := exterior (t.word s) (t.ear s)
  (List.finRange (2^(t.chordCount s).val)).all fun code =>
    let flags := widenFlags (t.chordCount s) code
    if t.skeletonGood s flags then rowGate t s o (shellKey (t.shell s flags)) else true

theorem complete {P N M : ℕ} (t : Table P N M) (checked : ∀ s, gate t s = true)
    (s : Fin M) (flags : Fin 8192) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (hs : d.shell = t.shell s flags) (hsk : t.skeletonGood s flags) (hg : Structural d) :
    t.covered s d = true := by
  let code := restrictFlags (t.chordCount s) flags
  let f := widenFlags (t.chordCount s) code
  have hsel : t.selected s f = t.selected s flags := selected_restrict t s flags
  have hsh : t.shell s f = t.shell s flags := shell_congr t s hsel
  have hsk' : t.skeletonGood s f := by simpa only [B15TenFinite.Table.skeletonGood,hsh,hsel] using hsk
  have accepted := List.all_eq_true.mp (checked s) code (List.mem_finRange code)
  change (if t.skeletonGood s f then rowGate t s (exterior (t.word s) (t.ear s))
    (shellKey (t.shell s f)) else true) = true at accepted
  rw [ite_eq_left hsk',hsh,← hs] at accepted
  unfold rowGate at accepted
  cases hrow : registry[shellKey d.shell]? with
  | none => simp [hrow] at accepted
  | some p =>
      simp only [hrow] at accepted
      have bound := of_decide_eq_true accepted
      obtain ⟨i,he⟩ := p.val.complete p.property d (shell_of_key _ _ bound.1).symm hg
      have eqMask := congrArg (fun z : Nat => z.testBit i.val) bound.2
      rw [Nat.testBit_and] at eqMask
      rw [full_bit p.val p.property i,Bool.true_and] at eqMask
      simpa only [he] using paid_sound t s p.val p.property i eqMask

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenSharedCoverage
end
