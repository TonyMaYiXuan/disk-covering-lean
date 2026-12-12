module

public import DiskCovering.N28.Lower.Classification.PatchBitsCached
public import DiskCovering.N28.Lower.NativeKernel
import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
open Geometry.Basic (length)
open Exact.Certificate.FiniteBitset

private def pack {n : Nat} (p : Fin n → Bool) : Nat :=
  union ((List.finRange n).map fun i => if p i then 2^i.val else 0)

private theorem bit_pack {n : Nat} (p : Fin n → Bool) (i : Nat) :
    (pack p).testBit i = if h : i<n then p ⟨i,h⟩ else false := by
  apply Bool.eq_iff_iff.mpr
  change mem (pack p) i = true ↔ _
  rw [pack, mem_union]
  simp only [List.mem_map, List.mem_finRange, mem, true_and]
  constructor
  · rintro ⟨_, ⟨j,rfl⟩,bit⟩
    by_cases hit : p j = true
    · have eq : j.val=i := by simpa [hit, Nat.testBit_two_pow] using bit
      subst i
      simpa only [dite_eq_left j.isLt] using hit
    · simp [Bool.eq_false_iff.mpr hit] at bit
  · split
    · rename_i hi
      intro hit
      exact ⟨2^i, ⟨⟨i,hi⟩,by simp [hit]⟩,by simp⟩
    · simp

private theorem pack_bounded {n : Nat} (p : Fin n → Bool) : pack p < 2^n :=
  Nat.lt_pow_two_of_testBit _ (fun i hi => by simp [bit_pack, Nat.not_lt_of_ge hi])

private def dropHigh (x : Nat) : Nat := x ^^^ (2^x.log2)

private theorem bit_dropHigh (x i : Nat) :
    (dropHigh x).testBit i = (x.testBit i ^^ decide (x.log2 = i)) := by
  simp [dropHigh, Nat.testBit_xor, Nat.testBit_two_pow]

private theorem dropHigh_bounded (x : Nat) (h : x ≠ 0) : dropHigh x < 2^x.log2 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [bit_dropHigh]
  rcases hi.eq_or_lt with rfl | lt
  · simp [Nat.testBit_log2 h]
  · have hz : x.testBit i = false :=
      Nat.testBit_lt_two_pow ((Nat.lt_log2_self (n := x)).trans_le
        (Nat.pow_le_pow_right (by decide) lt))
    simp [hz, Nat.ne_of_lt lt]

private def popHigh : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x == 0 then 0 else 1+popHigh n (dropHigh x)

private theorem popHigh_eq (n width mask : Nat) (bounded : mask < 2^width) :
    popHigh n mask = min n (members width mask).card := by
  induction n generalizing mask with
  | zero => simp [popHigh]
  | succ n ih =>
    by_cases zero : mask = 0
    · subst mask
      have eq : members width 0 = ∅ := by ext i; simp [mem]
      rw [eq]
      simp [popHigh]
    have high : mask.log2 < width := by
      by_contra h
      exact (Nat.not_le_of_gt bounded)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)).trans
          (Nat.ge_two_pow_of_testBit (Nat.testBit_log2 zero)))
    let i : Fin width := ⟨mask.log2,high⟩
    have lower := (dropHigh_bounded mask zero).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt high))
    have old : i ∈ members width mask := mem_members.mpr (Nat.testBit_log2 zero)
    have rem : members width (dropHigh mask) = (members width mask).erase i := by
      ext j
      simp only [mem_members,mem,bit_dropHigh,Finset.mem_erase]
      by_cases eq : i=j
      · subst j
        simp [i,Nat.testBit_log2 zero]
      · have valNe : mask.log2 ≠ j.val := fun h => eq (Fin.ext h)
        simp [valNe,Ne.symm eq]
    rw [popHigh]
    simp only [beq_iff_eq, zero, ite_false, ih _ lower, rem, Finset.card_erase_of_mem old]
    have hpos := Finset.card_pos.mpr ⟨_, old⟩
    omega

private def allBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, mask => if mask == 0 then true else f mask.log2 && allBits f n (dropHigh mask)

private theorem allBits_eq (f : Nat → Bool) (n mask : Nat) (bounded : mask < 2^n) :
    allBits f n mask = true ↔ ∀ i, mask.testBit i = true → f i = true := by
  induction n generalizing mask with
  | zero =>
    have : mask = 0 := by simpa using bounded
    simp [this, allBits]
  | succ n ih =>
    by_cases h : mask = 0
    · simp [h, allBits]
    have largest := Nat.testBit_log2 h
    have ilt : mask.log2 < n+1 := by
      by_contra ni
      have pw : 2^(n+1) ≤ 2^mask.log2 := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.not_le_of_gt bounded) (pw.trans (Nat.ge_two_pow_of_testBit largest))
    have small : dropHigh mask < 2^n :=
      (dropHigh_bounded mask h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [allBits, beq_iff_eq, h, ite_false, Bool.and_eq_true, ih _ small, bit_dropHigh]
    constructor
    · rintro ⟨hit,rest⟩ i mem
      by_cases same : mask.log2 = i
      · simpa only [same] using hit
      · apply rest i
        simp [mem,same]
    · intro yes
      refine ⟨yes _ largest, fun i hi => yes i ?_⟩
      by_cases same : mask.log2 = i
      · simpa only [same] using largest
      · simpa [same] using hi

private def choose (opts : Nat → Nat) (free : Nat) :
    Nat → Nat → Option Nat → Nat → Option Nat
  | 0, _, best, _ => best
  | n+1, wait, best, cost =>
    if wait == 0 || cost == 0 then best else
      let i := wait.log2
      let score := pop cost (free &&& opts i)
      if score < cost then choose opts free n (dropHigh wait) (some i) score
      else choose opts free n (dropHigh wait) best cost

private theorem choose_mem (opts : Nat → Nat) (free n wait : Nat)
    (best : Option Nat) (cost i : Nat) (picked : choose opts free n wait best cost = some i) :
    best = some i ∨ wait.testBit i = true := by
  induction n generalizing wait best cost with
  | zero => exact Or.inl picked
  | succ n ih =>
    simp only [choose] at picked
    split at picked
    · exact Or.inl picked
    · rename_i notDone
      have hw : wait ≠ 0 := by
        intro h
        simp [h] at notDone
      have fromRest : (dropHigh wait).testBit i = true → wait.testBit i = true := by
        intro yes
        by_cases eq : wait.log2 = i
        · simpa only [eq] using Nat.testBit_log2 hw
        · simpa [bit_dropHigh,eq] using yes
      split at picked
      · rcases ih _ _ _ picked with core | rest
        · have eq := Option.some.inj core
          exact Or.inr (eq ▸ Nat.testBit_log2 hw)
        · exact Or.inr (fromRest rest)
      · exact (ih _ _ _ picked).imp_right fromRest

variable {v : Nat}
variable (s : Space (Tile v) (Tile v))

private abbrev F := Fin s.faces.length
private abbrev E := Fin s.edges.length

private def faceAt (i : F s) : Tile v := s.faces.get i
private def edgeAt (e : E s) : Tile v := s.edges.get e
private def hit (e : E s) (i : F s) : Bool := s.incident (edgeAt s e) (faceAt s i)
private def rimAt (e : E s) : Bool := s.rim (edgeAt s e)
private def capacity (e : E s) : Nat := s.cap (edgeAt s e)
private def degree (X : Finset (Tile v)) (e : E s) : Nat :=
  (s.atEdge X (edgeAt s e)).card

private def regular : Prop := ∀ e : E s, capacity s e = if rimAt s e then 1 else 2

private instance : Decidable (regular s) := by unfold regular; infer_instance

private def fits (X : Finset (Tile v)) (i : F s) : Prop :=
  faceAt s i ∉ X ∧ ∀ e : E s, hit s e i = true → degree s X e < capacity s e

private instance (X : Finset (Tile v)) (i : F s) : Decidable (fits s X i) := by
  unfold fits
  infer_instance

private def incidentIndices (f : Tile v) : Finset (E s) :=
  Finset.univ.filter (fun e => s.incident (edgeAt s e) f = true)

private def triangular : Prop := ∀ i : F s, (incidentIndices s (faceAt s i)).card ≤ 3

private instance : Decidable (triangular s) := by unfold triangular; infer_instance

private def waiting (X : Finset (Tile v)) (e : E s) : Bool :=
  decide (degree s X e + 1 = capacity s e)

private def incidentFaces (e : E s) : Nat := pack (hit s e)

private structure Move (v e : Nat) where
  face : Tile v
  edges : List (Fin e)
  edgeMask : Nat
  deriving Inhabited

private def makeMove (i : F s) : Move v s.edges.length :=
  ⟨faceAt s i, (List.finRange s.edges.length).filter (fun e => hit s e i),
    pack (fun e => hit s e i)⟩

private def blocked (table : E s → Nat) (wait : Nat) (es : List (E s)) : Nat :=
  union (es.map (fun e => if wait.testBit e.val then table e else 0))

private theorem blocked_bit (wait : Nat) (i f : F s) :
    (blocked s (incidentFaces s) wait (makeMove s i).edges).testBit f.val = true ↔
      ∃ e : E s, hit s e i = true ∧ wait.testBit e.val = true ∧ hit s e f = true := by
  change mem (blocked s (incidentFaces s) wait (makeMove s i).edges) f.val = true ↔ _
  rw [blocked, mem_union]
  simp only [makeMove, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_,⟨e,ei,rfl⟩,yes⟩
    by_cases hw : wait.testBit e.val = true
    · exact ⟨e,ei,hw,by simpa [hw, mem, incidentFaces, bit_pack, f.isLt] using yes⟩
    · simp [Bool.eq_false_iff.mpr hw, mem] at yes
  · rintro ⟨e,ei,hw,ef⟩
    exact ⟨incidentFaces s e, ⟨e,ei,by simp [hw]⟩, by
      simpa [mem, incidentFaces, bit_pack, f.isLt] using ef⟩

private theorem degree_insert {X : Finset (Tile v)} {i : F s} (new : faceAt s i ∉ X)
    (e : E s) : degree s (insert (faceAt s i) X) e =
      degree s X e + if hit s e i then 1 else 0 := by
  unfold degree DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge
  rw [Finset.filter_insert]
  by_cases h : hit s e i = true
  · have no : faceAt s i ∉ X.filter (fun f => s.incident (edgeAt s e) f = true) :=
      fun mem => new (Finset.mem_filter.mp mem).1
    have inc : s.incident (edgeAt s e) (faceAt s i) = true := h
    rw [ite_eq_left inc, Finset.card_insert_of_notMem no]
    simp [h]
  · have inc : ¬s.incident (edgeAt s e) (faceAt s i) = true := h
    rw [ite_eq_right inc]
    simp [Bool.eq_false_iff.mpr h]

private theorem waiting_cap (law : regular s) (X : Finset (Tile v)) (e : E s) :
    waiting s X e = ((rimAt s e || decide (0 < degree s X e)) &&
      decide (degree s X e < capacity s e)) := by
  rw [Bool.eq_iff_iff]
  simp only [waiting, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, law e]
  cases rimAt s e
  · simp; omega
  · simp

private theorem wait_update (law : regular s) {X : Finset (Tile v)} {i : F s}
    (fitsI : fits s X i) :
    pack (waiting s X) ^^^ (makeMove s i).edgeMask =
      pack (waiting s (insert (faceAt s i) X)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases b : k < s.edges.length
  · let e : E s := ⟨k,b⟩
    change _ = (pack (waiting s (insert (faceAt s i) X))).testBit e.val
    rw [Nat.testBit_xor]
    change ((pack (waiting s X)).testBit e.val ^^
      (pack (fun e => hit s e i)).testBit e.val) = _
    simp only [bit_pack, e.isLt, dite_eq_left]
    rw [Bool.eq_iff_iff]
    simp only [waiting, decide_eq_true_eq, degree_insert s fitsI.1]
    cases he : hit s e i
    · simp
    · have lt := fitsI.2 e he
      have cap := law e
      cases hr : rimAt s e <;> simp [hr] at cap <;> simp [he,cap] at * <;> omega
  · rw [Nat.testBit_xor]
    simp [makeMove, bit_pack, b]

private theorem fit_update {X : Finset (Tile v)} {i : F s}
    (fitsI : fits s X i) (f : F s) :
    fits s (insert (faceAt s i) X) f ↔
      (fits s X f ∧ faceAt s f ≠ faceAt s i) ∧
      ¬∃ e : E s, hit s e i = true ∧ waiting s X e = true ∧ hit s e f = true := by
  unfold fits
  constructor
  · rintro ⟨fresh,good⟩
    simp only [Finset.mem_insert, not_or] at fresh
    obtain ⟨diff,absent⟩ := fresh
    refine ⟨⟨⟨absent,fun e ef => ?_⟩,diff⟩,?_⟩
    · have lt := good e ef
      rw [degree_insert s fitsI.1] at lt
      omega
    · rintro ⟨e,ei,last,ef⟩
      have lt : degree s X e + 1 < capacity s e := by
        simpa [degree_insert s fitsI.1, ei] using good e ef
      exact (Nat.ne_of_lt lt) (of_decide_eq_true last)
  · rintro ⟨⟨⟨absent,good⟩,diff⟩,no⟩
    refine ⟨by simpa only [Finset.mem_insert, not_or] using And.intro diff absent,fun e ef => ?_⟩
    rw [degree_insert s fitsI.1]
    have lt := good e ef
    cases ei : hit s e i
    · simpa [ei] using lt
    · have notLast : degree s X e + 1 ≠ capacity s e := fun eq =>
        no ⟨e,ei,decide_eq_true eq,ef⟩
      simp only [ite_true]
      omega

private theorem free_update (unique : s.faces.Nodup)
    {X : Finset (Tile v)} {i : F s} (fitsI : fits s X i) :
    clear (pack (fun f => decide (fits s X f)))
      (2^i.val ||| blocked s (incidentFaces s) (pack (waiting s X)) (makeMove s i).edges) =
    pack (fun f => decide (fits s (insert (faceAt s i) X) f)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [clear, Nat.testBit_xor, Nat.testBit_and]
  by_cases b : k < s.faces.length
  · let f : F s := ⟨k,b⟩
    have face_eq : faceAt s f = faceAt s i ↔ i.val = f.val := by
      constructor
      · intro eq
        have h := unique.eq_of_getElem_eq f.isLt i.isLt eq
        exact h.symm
      · intro eq
        exact congrArg (faceAt s) (Fin.ext eq.symm)
    change ((pack (fun f => decide (fits s X f))).testBit f.val ^^
      ((pack (fun f => decide (fits s X f))).testBit f.val &&
        (2^i.val ||| blocked s (incidentFaces s) (pack (waiting s X)) (makeMove s i).edges).testBit f.val)) =
      (pack (fun f => decide (fits s (insert (faceAt s i) X) f))).testBit f.val
    rw [Bool.eq_iff_iff]
    simp only [bit_pack, f.isLt, dite_eq_left, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases fitF : fits s X f
    · simp only [fitF, decide_true, Bool.true_and, Bool.true_xor, Bool.not_eq_true',
        Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
      rw [fit_update s fitsI]
      have spec :
          (blocked s (incidentFaces s) (pack (waiting s X)) (makeMove s i).edges).testBit f.val = true ↔
            ∃ e : E s, hit s e i = true ∧ waiting s X e = true ∧ hit s e f = true := by
        rw [blocked_bit]
        simp only [bit_pack, Fin.isLt, dite_eq_left]
      simp [fitF, face_eq, ← Bool.not_eq_true, spec]
    · have noFit : ¬fits s (insert (faceAt s i) X) f := by
        rw [fit_update s fitsI]
        exact fun h => fitF h.1.1
      simp [fitF,noFit]
  · simp [bit_pack, b]

private structure DensePlan (v ne nf : Nat) where
  options : Vector Nat ne
  steps : Vector (Move v ne) nf

private def buildDense : DensePlan v s.edges.length s.faces.length :=
  ⟨Vector.ofFn (incidentFaces s), Vector.ofFn (makeMove s)⟩

private def readD {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) (default : α) : α :=
  if h : i<n then xs.get ⟨i,h⟩ else default

private def branchMask {v ne nf : Nat} (p : DensePlan v ne nf) (wait free : Nat) : Nat :=
  let rows := fun i => readD p.options i 0
  match choose rows free ne wait none (nf+1) with
  | none => free
  | some i => free &&& rows i

private theorem branchMask_spec (wait free : Nat) (bound : wait < 2^s.edges.length) :
    branchMask (buildDense s) wait free = free ∨
      ∃ e : E s, wait.testBit e.val = true ∧
        branchMask (buildDense s) wait free = free &&& incidentFaces s e := by
  unfold branchMask
  cases ch : choose (fun i => readD (buildDense s).options i 0)
      free s.edges.length wait none (s.faces.length+1) with
  | none => simp only [ch, Or.inl]
  | some i =>
    have hi : wait.testBit i = true :=
      (choose_mem _ free _ wait none _ i ch).resolve_left (by simp)
    by_cases b : i<s.edges.length
    · simp only [ch]
      exact Or.inr ⟨⟨i,b⟩,hi,by simp [readD,buildDense,Exact.Certificate.FiniteTable.vector_get_ofFn,b]⟩
    · have le : s.edges.length ≤ i := Nat.le_of_not_gt b
      have below := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      exact False.elim (Bool.false_ne_true ((Nat.testBit_lt_two_pow below).symm.trans hi))

@[specialize] private def denseAux {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) : Nat → Nat → Nat → List (Tile v) → Bool
  | 0, wait, _, chosen =>
      wait != 0 || (let X := chosen.toFinset; !allowed X || finish X)
  | n+1, wait, free, chosen =>
      if popHigh (3*(n+1)+1) wait > 3*(n+1) then true else
      allBits (fun i =>
        let step := readD p.steps i default
        let close := union (step.edges.map (fun e => if wait.testBit e.val
          then p.options.get e else 0))
        denseAux p allowed finish n (wait ^^^ step.edgeMask) (clear free (2^i ||| close))
          (step.face :: chosen))
        nf (branchMask p wait free)

private def runDenseCore (finish : Finset (Tile v) → Bool) (n : Nat) : Bool :=
  let p := buildDense s
  denseAux p s.allowed finish n (pack (rimAt s)) (pack (fun _ : F s => true)) []

private def hereditary : Prop :=
  ∀ {X Y : Finset (Tile v)}, Y ⊆ X → s.allowed X = true → s.allowed Y = true

private def listed (X : Finset (Tile v)) : Prop := ∀ f ∈ X, f ∈ s.faces
private def within (X : Finset (Tile v)) : Prop :=
  ∀ e : E s, degree s X e ≤ capacity s e

private theorem mem_edgeAt (e : E s) : edgeAt s e ∈ s.edges :=
  List.getElem_mem e.isLt

private theorem mem_faceAt (i : F s) : faceAt s i ∈ s.faces :=
  List.getElem_mem i.isLt

private theorem index_face {f : Tile v} (mem : f ∈ s.faces) :
    ∃ i : F s, faceAt s i = f := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨i,hi⟩,eq⟩

private theorem index_edge {e : Tile v} (mem : e ∈ s.edges) :
    ∃ j : E s, edgeAt s j = e := by
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨j,hj⟩,eq⟩

private theorem pack_zero_iff {n : Nat} (p : Fin n → Bool) :
    pack p = 0 ↔ ∀ i, p i = false := by
  constructor
  · intro h i
    have eq := congrArg (fun a : Nat => a.testBit i.val) h
    simpa only [bit_pack, i.isLt, dite_eq_left,Nat.zero_testBit] using eq
  · intro no
    apply Nat.eq_of_testBit_eq
    intro k
    simp [bit_pack, no]

private theorem empty_within : within s (∅ : Finset (Tile v)) := by
  intro e
  simp [degree, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge]

private theorem closed_of_wait (law : regular s) {X : Finset (Tile v)}
    (limit : within s X) :
    pack (waiting s X) = 0 ↔ s.closed X = true := by
  rw [pack_zero_iff, DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.closed,List.all_eq_true]
  constructor
  · intro none e mem
    obtain ⟨j,rfl⟩ := index_edge s mem
    apply decide_eq_true
    intro physical
    have upper := limit j
    have no := none j
    rw [waiting_cap s law] at no
    have mid : (rimAt s j || decide (0 < degree s X j)) = true := by
      rw [Bool.or_eq_true,decide_eq_true_eq]
      exact physical
    have notbelow : ¬degree s X j < capacity s j := by simpa [mid] using no
    exact Nat.le_antisymm upper (Nat.le_of_not_gt notbelow)
  · intro exacts j
    have no := of_decide_eq_true (exacts _ (mem_edgeAt s j))
    rw [waiting_cap s law]
    by_cases physical : (rimAt s j || decide (0 < degree s X j)) = true
    · have eq : degree s X j = capacity s j := no
        ((Bool.or_eq_true_iff.mp physical).imp id (fun h => of_decide_eq_true h))
      simp [eq]
    · simp [Bool.eq_false_iff.mpr physical]

private theorem next_within {X : Finset (Tile v)} {i : F s}
    (lim : within s X) (fit : fits s X i) : within s (insert (faceAt s i) X) := by
  intro e
  rw [degree_insert s fit.1]
  cases h : hit s e i
  · simpa using lim e
  · have lt := fit.2 e h
    simpa using lt

private theorem at_mono {X Y : Finset (Tile v)} (sub : X ⊆ Y) (e : E s) :
    s.atEdge X (edgeAt s e) ⊆ s.atEdge Y (edgeAt s e) := by
  intro f hf
  obtain ⟨mem,h⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨sub mem,h⟩

private theorem fits_actual {X Y : Finset (Tile v)} (actual : s.Represents Y)
    (sub : X ⊆ Y) (i : F s) (mem : faceAt s i ∈ Y) (new : faceAt s i ∉ X) :
    fits s X i := by
  refine ⟨new,fun e h => ?_⟩
  have atIn : faceAt s i ∈ s.atEdge Y (edgeAt s e) := Finset.mem_filter.mpr ⟨mem,h⟩
  have strict : s.atEdge X (edgeAt s e) ⊂ s.atEdge Y (edgeAt s e) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨at_mono s sub e,
      fun eq => new (Finset.mem_filter.mp (eq.symm ▸ atIn)).1⟩
  exact (Finset.card_lt_card strict).trans_le (actual.limit _ (mem_edgeAt s e))

private theorem viable_branch {X Y : Finset (Tile v)} (law : regular s)
    (actual : s.Represents Y) (sub : X ⊆ Y) (less : X.card<Y.card) :
    ∃ i : F s, faceAt s i ∈ Y ∧
      (branchMask (buildDense s) (pack (waiting s X))
        (pack (fun f => decide (fits s X f)))).testBit i.val = true := by
  let free := pack (fun f => decide (fits s X f))
  rcases branchMask_spec s (pack (waiting s X)) free (pack_bounded _) with normal | required
  · obtain ⟨f,mem,new⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    obtain ⟨i,rfl⟩ := index_face s (actual.listed _ mem)
    refine ⟨i,mem,?_⟩
    rw [normal]
    simpa only [free,bit_pack,i.isLt,dite_eq_left,decide_eq_true_eq] using fits_actual s actual sub i mem new
  · obtain ⟨e,wait,eq⟩ := required
    simp only [bit_pack,e.isLt,dite_eq_left] at wait
    rw [waiting_cap s law, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at wait
    have full := actual.exact_count _ (mem_edgeAt s e)
      (wait.1.imp id fun h => h.trans_le (Finset.card_le_card (at_mono s sub e)))
    have more : (s.atEdge X (edgeAt s e)).card < (s.atEdge Y (edgeAt s e)).card := full.symm ▸ wait.2
    obtain ⟨f,hf,no⟩ := Finset.exists_mem_notMem_of_card_lt_card more
    obtain ⟨mem,incident⟩ := Finset.mem_filter.mp hf
    obtain ⟨i,rfl⟩ := index_face s (actual.listed _ mem)
    have new : faceAt s i ∉ X := fun hx => no (Finset.mem_filter.mpr ⟨hx,incident⟩)
    refine ⟨i,mem,?_⟩
    rw [eq,Nat.testBit_and, Bool.and_eq_true]
    constructor
    · simpa only [free,bit_pack,i.isLt,dite_eq_left,decide_eq_true_eq] using fits_actual s actual sub i mem new
    · rw [incidentFaces,bit_pack,dite_eq_left i.isLt]
      exact incident

private theorem open_budget (law : regular s) (triangles : triangular s)
    {X Y : Finset (Tile v)} (physical : s.Represents Y) (sub : X ⊆ Y) (n : Nat)
    (count : Y.card=X.card+n) :
    (members s.edges.length (pack (waiting s X))).card ≤ 3*n := by
  have cover : members s.edges.length (pack (waiting s X)) ⊆
      (Y \ X).biUnion (incidentIndices s) := by
    intro e memE
    have ready : waiting s X e = true := by
      simpa only [mem,bit_pack,e.isLt,dite_eq_left] using mem_members.mp memE
    rw [waiting_cap s law, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at ready
    have full := physical.exact_count _ (mem_edgeAt s e)
      (ready.1.imp id fun h => h.trans_le (Finset.card_le_card (at_mono s sub e)))
    have more : (s.atEdge X (edgeAt s e)).card < (s.atEdge Y (edgeAt s e)).card :=
      full.symm ▸ ready.2
    obtain ⟨f,hf,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card more
    obtain ⟨mf,ef⟩ := Finset.mem_filter.mp hf
    apply Finset.mem_biUnion.mpr
    refine ⟨f,Finset.mem_sdiff.mpr ⟨mf,fun hx => missing (Finset.mem_filter.mpr ⟨hx,ef⟩)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ef⟩⟩
  have bound := Finset.card_biUnion_le_card_mul (Y \ X) (incidentIndices s) 3
    (fun f hf => by
      obtain ⟨i,rfl⟩ := index_face s (physical.listed _ (Finset.mem_sdiff.mp hf).1)
      exact triangles i)
  have cap := (Finset.card_le_card cover).trans bound
  rw [Finset.card_sdiff_of_subset sub,count] at cap
  omega

private def completions (finish : Finset (Tile v) → Bool) (X : Finset (Tile v)) (n : Nat) : Prop :=
  ∀ Y, X ⊆ Y → Y.card = X.card+n → s.Represents Y → finish Y=true

private theorem denseAux_exact (law : regular s) (triangles : triangular s) (unique : s.faces.Nodup) (hered : hereditary s)
    (finish : Finset (Tile v) → Bool)
    (n : Nat) (chosen : List (Tile v)) (valid : listed s chosen.toFinset)
    (limit : within s chosen.toFinset) :
    denseAux (buildDense s) s.allowed finish n (pack (waiting s chosen.toFinset))
      (pack (fun f => decide (fits s chosen.toFinset f))) chosen = true ↔
      completions s finish chosen.toFinset n := by
  induction n generalizing chosen with
  | zero =>
    let X := chosen.toFinset
    rw [denseAux]
    constructor
    · intro checked Y sub card physical
      have eq : chosen.toFinset = Y :=
        Finset.eq_of_subset_of_card_le sub (by omega)
      subst Y
      have rim := (closed_of_wait s law limit).mpr (s.closed_of_represents physical)
      have allowed := physical.allowed X (by rfl)
      simpa [X, rim, allowed] using checked
    · intro checked
      by_cases rim : pack (waiting s X)=0
      · cases allowed : s.allowed X
        · simp [X,rim,allowed]
        · have closed := (closed_of_wait s law limit).mp rim
          have physical : s.Represents X := by
            refine ⟨valid, fun Y sub => hered sub allowed, ?_, ?_⟩
            · intro e mem
              obtain ⟨j,rfl⟩ := index_edge s mem
              exact limit j
            · intro e mem
              exact of_decide_eq_true (List.all_eq_true.mp closed e mem)
          simpa [X,rim,allowed] using checked X (by rfl) (by simp [X]) physical
      · simp [X,rim]
  | succ n ih =>
    let X := chosen.toFinset
    let wait := pack (waiting s X)
    let free := pack (fun f => decide (fits s X f))
    let opts := branchMask (buildDense s) wait free
    have spec := branchMask_spec s wait free (pack_bounded _)
    have le : opts ≤ free := by
      change branchMask (buildDense s) wait free ≤ free
      rcases spec with same | ⟨e,_,only⟩
      · rw [same]
      · rw [only]
        exact Nat.and_le_left
    have bound := Nat.lt_of_le_of_lt le (pack_bounded (fun f => decide (fits s X f)))
    have get (k : Nat) (bit : opts.testBit k = true) : k<s.faces.length := by
      by_contra h
      have range : s.faces.length ≤ k := Nat.le_of_not_gt h
      have lo := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) range)
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lo).symm.trans bit)
    have includes (i : F s) (bit : opts.testBit i.val = true) : fits s X i := by
      have found : free.testBit i.val = true := by
        rcases spec with same | ⟨e,_,restrict⟩
        · simpa only [opts,same] using bit
        · have both : (free &&& incidentFaces s e).testBit i.val = true := by
            simpa only [opts,restrict] using bit
          exact (Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using both)).1
      simpa only [free,bit_pack, i.isLt,dite_eq_left,decide_eq_true_eq] using found
    have next (i : F s) (bit : opts.testBit i.val = true) :
        denseAux (buildDense s) s.allowed finish n
          (wait ^^^ (readD (buildDense s).steps i.val default).edgeMask)
          (clear free (2^i.val ||| union ((readD (buildDense s).steps i.val default).edges.map
            (fun e => if wait.testBit e.val then (buildDense s).options.get e else 0))))
          ((readD (buildDense s).steps i.val default).face :: chosen) = true ↔
        completions s finish (insert (faceAt s i) X) n := by
      have hfit := includes i bit
      have moveGet : readD (buildDense s).steps i.val default = makeMove s i := by
        simp [readD,buildDense,i.isLt,Exact.Certificate.FiniteTable.vector_get_ofFn]
      have optGet (e : E s) : (buildDense s).options.get e = incidentFaces s e := by
        simp [buildDense,Exact.Certificate.FiniteTable.vector_get_ofFn]
      simp only [moveGet,optGet,wait,free]
      change denseAux (buildDense s) s.allowed finish n
        (pack (waiting s X) ^^^ (makeMove s i).edgeMask)
        (clear (pack (fun f => decide (fits s X f)))
          (2^i.val ||| blocked s (incidentFaces s) (pack (waiting s X)) (makeMove s i).edges))
        (faceAt s i :: chosen) = true ↔ _
      rw [wait_update s law hfit, free_update s unique hfit]
      let rest := (faceAt s i :: chosen)
      have restEq : rest.toFinset = insert (faceAt s i) X := by simp [rest,X]
      have lv : listed s rest.toFinset := by
        rw [restEq]
        exact fun f hf => (Finset.mem_insert.mp hf).elim
          (fun eq => eq ▸ mem_faceAt s i) (valid f)
      have lw : within s rest.toFinset  := restEq.symm ▸ next_within s limit hfit
      simpa only [rest,restEq,makeMove] using ih rest lv lw
    rw [denseAux]
    split
    · rename_i excess
      constructor
      · intro _ Y sub count physical
        have countX : Y.card = X.card+(n+1) := count
        have covered := open_budget s law triangles physical (show X ⊆ Y from sub) (n+1) countX
        rw [popHigh_eq _ _ _ (pack_bounded _)] at excess
        exact False.elim ((Nat.not_lt_of_ge covered) (Nat.lt_of_lt_of_le excess (Nat.min_le_right _ _)))
      · simp
    rw [allBits_eq _ _ _ bound]
    constructor
    · intro yes Y sub card physical
      change Y.card = X.card+(n+1) at card
      have smaller : X.card<Y.card := by omega
      have subX : X ⊆ Y := sub
      obtain ⟨i,mem,bit⟩ := viable_branch s law physical subX smaller
      have pass := (next i bit).mp (yes i.val bit)
      exact pass Y (Finset.insert_subset_iff.mpr ⟨mem,sub⟩)
        (by rw [Finset.card_insert_of_notMem (includes i bit).1]; omega) physical
    · intro yes k bit
      let i : F s := ⟨k,get k bit⟩
      apply (next i bit).mpr
      intro Y sub card physical
      have total : Y.card = X.card+(n+1) := by
        rw [Finset.card_insert_of_notMem (includes i bit).1] at card
        omega
      exact yes Y ((Finset.subset_insert _ _).trans sub) total physical

private theorem initial_wait (law : regular s) :
    pack (rimAt s) = pack (waiting s (∅ : Finset (Tile v))) := by
  apply congrArg pack
  funext e
  simp only [waiting,degree,DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge,Finset.filter_empty,Finset.card_empty,zero_add,law e]
  cases rimAt s e <;> rfl

private theorem initial_free (law : regular s) :
    pack (fun _ : F s => true) = pack (fun f => decide (fits s (∅ : Finset (Tile v)) f)) := by
  apply congrArg pack
  funext f
  symm
  apply decide_eq_true
  refine ⟨by simp,fun e _ => ?_⟩
  simp only [degree,DiskCovering.N28.Lower.Classification.OneDeepPatch.Space.atEdge,Finset.filter_empty,Finset.card_empty,law e]
  split <;> decide

private theorem runDenseCore_spec (law : regular s) (triangles : triangular s) (unique : s.faces.Nodup)
    (hered : hereditary s) (finish : Finset (Tile v) → Bool) (n : Nat) :
    runDenseCore s finish n = true ↔
      ∀ X, X.card = n → s.Represents X → finish X = true := by
  unfold runDenseCore
  rw [initial_wait s law, initial_free s law]
  have proved := denseAux_exact s law triangles unique hered finish n [] (by simp [listed]) (empty_within s)
  refine proved.trans ?_
  constructor
  · intro h X card rep
    exact h X (Finset.empty_subset _) (by simpa using card) rep
  · intro h X _ card rep
    exact h X (by simpa using card) rep

private theorem popCap_eq (n m : Nat) : Lower.NativeKernel.popCap n m = pop n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [Lower.NativeKernel.popCap, pop, beq_iff_eq, ih]

private theorem popHigh_native_eq (n x : Nat) : Lower.NativeKernel.popHigh n x = popHigh n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Lower.NativeKernel.popHigh, popHigh, Lower.NativeKernel.dropHigh, dropHigh, ih]

private theorem allBits_native_eq (f : Nat → Bool) (n mask : Nat) :
    Lower.NativeKernel.allBits f n mask = allBits f n mask := by
  induction n generalizing mask with
  | zero => rfl
  | succ n ih =>
    simp only [Lower.NativeKernel.allBits, allBits, Lower.NativeKernel.dropHigh, dropHigh, ih]

private theorem vector_getD_eq {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) (d : α) :
    xs.toArray.getD i d = readD xs i d := by
  unfold readD
  by_cases h : i < n
  · simp [Array.getD_eq_getD_getElem?, h, Vector.get]
  · simp [Array.getD_eq_getD_getElem?, h]

private theorem vector_map_getD_eq {α β : Type} {n : Nat} (xs : Vector α n) (f : α → β)
    (i : Nat) (d : α) :
    (xs.toArray.map f).getD i (f d) = f (readD xs i d) := by
  unfold readD
  by_cases h : i < n
  · simp [Array.getD_eq_getD_getElem?, h, Vector.get]
  · simp [Array.getD_eq_getD_getElem?, h]

private theorem chooseEdge_eq {ne : Nat} (opts : Vector Nat ne) (free n wait : Nat)
    (best : Option Nat) (cost : Nat) :
    Lower.NativeKernel.chooseEdge opts.toArray free n wait best cost =
      choose (fun i => readD opts i 0) free n wait best cost := by
  induction n generalizing wait best cost with
  | zero => rfl
  | succ n ih =>
    simp only [Lower.NativeKernel.chooseEdge, choose, Lower.NativeKernel.dropHigh, dropHigh,
      popCap_eq, vector_getD_eq, ih]

private theorem branchMask_native_eq {v ne nf : Nat} (p : DensePlan v ne nf) (wait free : Nat) :
    Lower.NativeKernel.branchMask p.options.toArray ne nf wait free = branchMask p wait free := by
  unfold Lower.NativeKernel.branchMask branchMask
  dsimp only
  rw [chooseEdge_eq]
  cases choose (fun i => readD p.options i 0) free ne wait none (nf + 1) with
  | none => rfl
  | some i => simp only [vector_getD_eq]

private theorem closeEdges_eq {ne : Nat} (opts : Vector Nat ne) (wait : Nat) (es : List (Fin ne)) :
    Lower.NativeKernel.closeEdges opts.toArray wait (es.map Fin.val) =
      union (es.map fun e => if wait.testBit e.val then opts.get e else 0) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, Lower.NativeKernel.closeEdges, union, List.foldr_cons]
    have hget : opts.toArray.getD e.val 0 = opts.get e := by
      rw [vector_getD_eq, readD, dite_eq_left e.isLt]
    rw [hget]
    exact congrArg _ ih

private theorem denseLoop_eq {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) (n wait free : Nat) (idxs : List Nat) :
    Lower.NativeKernel.denseLoop p.options.toArray (p.steps.toArray.map Move.edgeMask)
      (p.steps.toArray.map fun m => m.edges.map Fin.val) ne nf
      (fun xs =>
        let X := (xs.map fun i => (p.steps.toArray.map Move.face).getD i default).toFinset
        !allowed X || finish X)
      n wait free idxs =
    denseAux p allowed finish n wait free (idxs.map fun i => (readD p.steps i default).face) := by
  induction n generalizing wait free idxs with
  | zero =>
    simp only [Lower.NativeKernel.denseLoop, denseAux]
    have hmap : (idxs.map fun i => (p.steps.toArray.map Move.face).getD i default) =
        (idxs.map fun i => (readD p.steps i default).face) := by
      apply List.map_congr_left
      intro i _
      exact vector_map_getD_eq p.steps Move.face i default
    rw [hmap]
  | succ n ih =>
    simp only [Lower.NativeKernel.denseLoop, denseAux, popHigh_native_eq, branchMask_native_eq,
      allBits_native_eq]
    split
    · rfl
    · congr 1
      funext i
      have hem : (p.steps.toArray.map Move.edgeMask).getD i 0 = (readD p.steps i default).edgeMask :=
        vector_map_getD_eq p.steps Move.edgeMask i default
      have hes : (p.steps.toArray.map fun m => m.edges.map Fin.val).getD i [] =
          (readD p.steps i default).edges.map Fin.val :=
        vector_map_getD_eq p.steps (fun m => m.edges.map Fin.val) i default
      rw [hem, hes, closeEdges_eq]
      exact ih _ _ (i :: idxs)

/-- Search with bitsets indexed by the original face and edge lists. Inputs
without distinct face indices or the usual capacities use the existing search. -/
@[no_expose] def runDense (finish : Finset (Tile v) → Bool) (n : Nat) : Bool :=
  if regular s ∧ triangular s ∧ s.faces.Nodup then
    let p := buildDense s
    let faces := p.steps.toArray.map Move.face
    Lower.NativeKernel.denseLoop p.options.toArray (p.steps.toArray.map Move.edgeMask)
      (p.steps.toArray.map fun m => m.edges.map Fin.val) s.edges.length s.faces.length
      (fun xs => let X := (xs.map fun i => faces.getD i default).toFinset; !s.allowed X || finish X)
      n (pack (rimAt s)) (pack (fun _ : F s => true)) []
  else runClosedCached s finish n

theorem runDense_eq (finish : Finset (Tile v) → Bool) (n : Nat)
    (hered : ∀ {X Y}, Y ⊆ X → s.allowed X = true → s.allowed Y = true)
    (empty : n = 0 → s.allowed ∅ = true) :
    runDense s finish n = runClosedCached s finish n := by
  unfold runDense
  split
  · rename_i ok
    rw [denseLoop_eq]
    change runDenseCore s finish n = runClosedCached s finish n
    rw [Bool.eq_iff_iff, runDenseCore_spec s ok.1 ok.2.1 ok.2.2 hered, runClosed_spec s finish hered n empty]
  · rfl

private def bitIndices : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, mask => if mask == 0 then [] else mask.log2 :: bitIndices n (dropHigh mask)

private theorem allBits_indices (f : Nat → Bool) (n mask : Nat) :
    allBits f n mask = (bitIndices n mask).all f := by
  induction n generalizing mask with
  | zero => rfl
  | succ n ih =>
    by_cases h : mask == 0 <;> simp [allBits,bitIndices,h,ih]

@[specialize] private def denseSlice {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) (parts key : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Tile v) → Bool
  | 0, n, wait, free, path, chosen =>
      if path % parts = key then denseAux p allowed finish n wait free chosen else true
  | _+1, 0, wait, free, path, chosen =>
      if path % parts = key then denseAux p allowed finish 0 wait free chosen else true
  | depth+1, n+1, wait, free, path, chosen =>
      if popHigh (3*(n+1)+1) wait > 3*(n+1) then true else
      allBits (fun i =>
        let step := readD p.steps i default
        let close := union (step.edges.map (fun e => if wait.testBit e.val
          then p.options.get e else 0))
        denseSlice p allowed finish parts key depth n (wait ^^^ step.edgeMask)
          (clear free (2^i ||| close)) (31*path+i) (step.face :: chosen))
        nf (branchMask p wait free)

private theorem denseSlice_partition {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) (parts : Nat) (positive : 0<parts)
    (depth n wait free path : Nat) (chosen : List (Tile v)) :
    (∀ key < parts, denseSlice p allowed finish parts key depth n wait free path chosen = true) ↔
      denseAux p allowed finish n wait free chosen = true := by
  induction depth generalizing n wait free path chosen with
  | zero =>
    constructor
    · intro h
      simpa [denseSlice] using h (path % parts) (Nat.mod_lt _ positive)
    · intro h key _
      simp [denseSlice,h]
  | succ depth ih =>
    cases n with
    | zero =>
      constructor
      · intro h
        have assigned := h (path % parts) (Nat.mod_lt _ positive)
        rwa [denseSlice, ite_eq_left (rfl : path % parts = path % parts)] at assigned
      · intro h key _
        rw [denseSlice]
        split
        · exact h
        · rfl
    | succ n =>
      by_cases excess : popHigh (3*(n+1)+1) wait > 3*(n+1)
      · simp [denseSlice,denseAux,excess]
      simp only [denseSlice,denseAux,excess,ite_false,allBits_indices,List.all_eq_true]
      constructor
      · intro h i mem
        exact (ih _ _ _ _ _).mp (fun k hk => h k hk i mem)
      · intro h k hk i mem
        exact (ih _ _ _ _ _).mpr (h i mem) k hk

private theorem denseSliceLoop_eq {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) (parts key depth n wait free path : Nat)
    (idxs : List Nat) :
    Lower.NativeKernel.denseSliceLoop p.options.toArray (p.steps.toArray.map Move.edgeMask)
      (p.steps.toArray.map fun m => m.edges.map Fin.val) ne nf
      (fun xs =>
        let X := (xs.map fun i => (p.steps.toArray.map Move.face).getD i default).toFinset
        !allowed X || finish X)
      parts key depth n wait free path idxs =
    denseSlice p allowed finish parts key depth n wait free path
      (idxs.map fun i => (readD p.steps i default).face) := by
  induction depth generalizing n wait free path idxs with
  | zero =>
    simp only [Lower.NativeKernel.denseSliceLoop, denseSlice, beq_iff_eq, denseLoop_eq]
  | succ depth ih =>
    cases n with
    | zero =>
      simp only [Lower.NativeKernel.denseSliceLoop, denseSlice, beq_iff_eq, denseLoop_eq]
    | succ n =>
      simp only [Lower.NativeKernel.denseSliceLoop, denseSlice, popHigh_native_eq,
        branchMask_native_eq, allBits_native_eq]
      split
      · rfl
      · congr 1
        funext i
        have hem : (p.steps.toArray.map Move.edgeMask).getD i 0 = (readD p.steps i default).edgeMask :=
          vector_map_getD_eq p.steps Move.edgeMask i default
        have hes : (p.steps.toArray.map fun m => m.edges.map Fin.val).getD i [] =
            (readD p.steps i default).edges.map Fin.val :=
          vector_map_getD_eq p.steps (fun m => m.edges.map Fin.val) i default
        rw [hem, hes, closeEdges_eq]
        exact ih _ _ _ _ (i :: idxs)

/-- Run the branches assigned to one residue after the specified prefix depth. -/
@[no_expose] def runDenseSlice (finish : Finset (Tile v) → Bool)
    (n depth parts key : Nat) : Bool :=
  if regular s ∧ triangular s ∧ s.faces.Nodup then
    let p := buildDense s
    let faces := p.steps.toArray.map Move.face
    Lower.NativeKernel.denseSliceLoop p.options.toArray (p.steps.toArray.map Move.edgeMask)
      (p.steps.toArray.map fun m => m.edges.map Fin.val) s.edges.length s.faces.length
      (fun xs => let X := (xs.map fun i => faces.getD i default).toFinset; !s.allowed X || finish X)
      parts key depth n (pack (rimAt s)) (pack (fun _ : F s => true)) 0 []
  else if key = 0 then runClosedCached s finish n else true

theorem runDense_partition (finish : Finset (Tile v) → Bool) (n depth parts : Nat)
    (positive : 0<parts) :
    (∀ key < parts, runDenseSlice s finish n depth parts key = true) ↔
      runDense s finish n = true := by
  unfold runDense
  split
  · rename_i ok
    simp only [runDenseSlice, ok, denseLoop_eq, denseSliceLoop_eq, List.map_nil]
    exact denseSlice_partition _ _ _ parts positive _ _ _ _ _ _
  · rename_i bad
    simp only [runDenseSlice,bad,ite_false]
    constructor
    · intro h
      have assigned := h 0 positive
      rwa [ite_eq_left (rfl : (0 : Nat) = 0)] at assigned
    · intro h k _
      split
      · exact h
      · rfl

private theorem mod_two_iff (path parts key : Nat) (keyLt : key < parts) :
    path % parts = key ↔ path % (parts * 2) = key ∨ path % (parts * 2) = key + parts := by
  rw [← Nat.mod_mul_right_mod path parts 2]
  have h : path % (parts * 2) < parts * 2 := Nat.mod_lt _ (by omega)
  generalize hr : path % (parts * 2) = rem at h ⊢
  by_cases lt : rem < parts
  · rw [Nat.mod_eq_of_lt lt]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt lt), Nat.mod_eq_of_lt (show rem - parts < parts by omega)]
    omega

private theorem slice_refine_leaf (b : Bool) (parts key path : Nat) (keyLt : key < parts) :
    ((if path % (parts * 2) = key then b else true) = true ∧
      (if path % (parts * 2) = key + parts then b else true) = true) ↔
      (if path % parts = key then b else true) = true := by
  have partsNe : parts ≠ 0 := by omega
  by_cases direct : path % (parts * 2) = key <;>
    by_cases next : path % (parts * 2) = key + parts <;>
    simp [mod_two_iff path parts key keyLt, direct, next, partsNe]

private theorem denseSlice_refine {v ne nf : Nat} (p : DensePlan v ne nf)
    (allowed finish : Finset (Tile v) → Bool) (parts key : Nat) (keyLt : key < parts)
    (depth n wait free path : Nat) (chosen : List (Tile v)) :
    (denseSlice p allowed finish (parts * 2) key depth n wait free path chosen = true ∧
      denseSlice p allowed finish (parts * 2) (key + parts) depth n wait free path chosen = true) ↔
      denseSlice p allowed finish parts key depth n wait free path chosen = true := by
  induction depth generalizing n wait free path chosen with
  | zero => exact slice_refine_leaf _ parts key path keyLt
  | succ depth ih =>
    cases n with
    | zero =>
      simp only [denseSlice]
      exact slice_refine_leaf _ parts key path keyLt
    | succ n =>
      by_cases excess : popHigh (3*(n+1)+1) wait > 3*(n+1)
      · simp [denseSlice, excess]
      simp only [denseSlice, excess, ite_false, allBits_indices, List.all_eq_true]
      constructor
      · rintro ⟨lo, hi⟩ i mem
        exact (ih _ _ _ _ _).mp ⟨lo i mem, hi i mem⟩
      · intro h
        exact ⟨fun i mem => ((ih _ _ _ _ _).mpr (h i mem)).1,
          fun i mem => ((ih _ _ _ _ _).mpr (h i mem)).2⟩

/-- Refine one prefix residue into the two residues above it without rechecking
the other original residues. -/
theorem runDenseSlice_refine (finish : Finset (Tile v) → Bool) (n depth parts key : Nat)
    (keyLt : key < parts) :
    (runDenseSlice s finish n depth (parts * 2) key = true ∧
      runDenseSlice s finish n depth (parts * 2) (key + parts) = true) ↔
      runDenseSlice s finish n depth parts key = true := by
  by_cases ok : regular s ∧ triangular s ∧ s.faces.Nodup
  · simp only [runDenseSlice, ok, denseSliceLoop_eq, List.map_nil]
    exact denseSlice_refine _ _ _ parts key keyLt _ _ _ _ _ _
  · have partsNe : parts ≠ 0 := by omega
    simp [runDenseSlice, ok, partsNe]

/-! ### Compiled pure-`Init` leaf filters for 12-vertex (`WideCore`/`TenSearch`) and 13-vertex (`ManySearch`) patches -/

private theorem triCode_eq_choose (a b c : Nat) :
    Lower.NativeKernel.triCode a b c = a.choose 1 + b.choose 2 + c.choose 3 := by
  unfold Lower.NativeKernel.triCode
  rw [Nat.choose_one_right, Nat.choose_two_right]
  congr 1
  match c with
  | 0 | 1 | 2 => rfl
  | k + 3 =>
    have h := Nat.choose_succ_right_eq (k + 3) 2
    rw [Nat.choose_two_right] at h
    have hev : 2 ∣ (k + 3) * (k + 2) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + 1) * (2 * r + 3), by ring⟩
      · exact ⟨(r + 2) * (2 * r + 3), by ring⟩
    obtain ⟨q, hq⟩ := hev
    have hsub1 : k + 3 - 1 = k + 2 := by omega
    have hsub2 : k + 3 - 2 = k + 1 := by omega
    rw [hsub1, hsub2] at h ⊢
    have hqdiv : (k + 3) * (k + 2) / 2 = q := by omega
    rw [hqdiv] at h
    have hmul : (k + 3) * (k + 2) * (k + 1) = 2 * (q * (k + 1)) := by nlinarith
    rw [hmul]
    change 2 * (q * (k + 1)) / 6 = (k + 3).choose 3
    have h3 : (k + 3).choose 3 * 3 = q * (k + 1) := by simpa using h
    omega

private theorem triCode_inj_aux (a b c a' b' c' : Nat)
    (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    (heq : Lower.NativeKernel.triCode a b c = Lower.NativeKernel.triCode a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [triCode_eq_choose, triCode_eq_choose] at heq
  have h1 (x y : Nat) (hxy : x < y) : x.choose 1 + y.choose 2 < (y + 1).choose 2 := by
    have hp : (y + 1).choose 2 = y.choose 1 + y.choose 2 := Nat.choose_succ_succ y 1
    rw [hp, Nat.choose_one_right, Nat.choose_one_right]; omega
  have h2 (x y z : Nat) (hxy : x < y) (hyz : y < z) :
      x.choose 1 + y.choose 2 + z.choose 3 < (z + 1).choose 3 := by
    have hlt := h1 x y hxy
    have hle : (y + 1).choose 2 ≤ z.choose 2 := Nat.choose_le_choose 2 hyz
    have hp : (z + 1).choose 3 = z.choose 2 + z.choose 3 := Nat.choose_succ_succ z 2
    omega
  have hc : c = c' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2 a b c hab hbc
      have := Nat.choose_le_choose 3 (show c + 1 ≤ c' by omega)
      omega
    · have := h2 a' b' c' hab' hbc'
      have := Nat.choose_le_choose 3 (show c' + 1 ≤ c by omega)
      omega
  subst hc
  have hba : a.choose 1 + b.choose 2 = a'.choose 1 + b'.choose 2 := by omega
  have hb : b = b' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h1 a b hab
      have := Nat.choose_le_choose 2 (show b + 1 ≤ b' by omega)
      omega
    · have := h1 a' b' hab'
      have := Nat.choose_le_choose 2 (show b' + 1 ≤ b by omega)
      omega
  subst hb
  rw [Nat.choose_one_right, Nat.choose_one_right] at hba
  exact ⟨by omega, rfl, rfl⟩

private theorem triCode_eq_code {v : Nat} (a b c : Fin v) (hab : a.val < b.val) (hbc : b.val < c.val) :
    Lower.NativeKernel.triCode a.val b.val c.val = code ({a, b, c} : Tile v) := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hfa : ({a, b, c} : Tile v).filter (fun j => j < a) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl | rfl) hlt <;> rw [Fin.lt_def] at hlt <;> omega
  have hfb : ({a, b, c} : Tile v).filter (fun j => j < b) = {a} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · rfl
      · exact False.elim (lt_irrefl _ hx)
      · exact False.elim (by rw [Fin.lt_def] at hx; omega)
    · rintro rfl; exact ⟨Or.inl rfl, by rw [Fin.lt_def]; exact hab⟩
  have hfc : ({a, b, c} : Tile v).filter (fun j => j < c) = {a, b} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (lt_irrefl _ hx)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [Fin.lt_def]; omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [Fin.lt_def]; exact hbc⟩
  unfold code
  rw [triCode_eq_choose, Finset.sum_insert (by simp [hab', hac']), Finset.sum_insert (by simp [hbc']),
    Finset.sum_singleton, hfa, hfb, hfc, Finset.card_empty, Finset.card_singleton,
    Finset.card_pair hab']
  ring

private theorem popCap_eq_card (n m : Nat) (hb : m < 2 ^ n) :
    Lower.NativeKernel.popCap n m = (members n m).card := by
  have haux : ∀ (k mask : Nat), mask < 2 ^ n → (members n mask).card ≤ k →
      Lower.NativeKernel.popCap k mask = (members n mask).card := by
    intro k
    induction k with
    | zero =>
      intro mask _ hle
      have hem : members n mask = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
      simp [Lower.NativeKernel.popCap, hem]
    | succ k ih =>
      intro mask hbm hle
      unfold Lower.NativeKernel.popCap
      by_cases h0 : mask = 0
      · subst h0
        have hem : members n 0 = ∅ := by
          ext i; simp [mem_members, Exact.Certificate.FiniteBitset.mem]
        simp [hem]
      · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
        have hlt : mask &&& (mask - 1) < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left hbm
        have hpos : 0 < (members n mask).card := by
          by_contra hz
          have hem : members n mask = ∅ := Finset.card_eq_zero.mp (by omega)
          apply h0
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < n
          · have hnm : (⟨i, hi⟩ : Fin n) ∉ members n mask := by simp [hem]
            rw [mem_members] at hnm
            exact Bool.eq_false_iff.mpr hnm
          · exact Nat.testBit_lt_two_pow (hbm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
        have hlow : ∃ b < n, mask.testBit b = true ∧
            ∀ i, (mask &&& (mask - 1)).testBit i = (mask.testBit i && decide (i ≠ b)) := by
          have hex : ∃ b, mask.testBit b = true := by
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
            exact ⟨i.val, mem_members.mp hi⟩
          classical
          let b := Nat.find hex
          have hb_set : mask.testBit b = true := Nat.find_spec hex
          have hb_min : ∀ j < b, mask.testBit j = false := fun j hj =>
            Bool.eq_false_iff.mpr (Nat.find_min hex hj)
          have hb_lt : b < n := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (hbm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
            rw [hb_set] at this; cases this
          refine ⟨b, hb_lt, hb_set, fun i => ?_⟩
          have hpow : 2 ^ b ∣ mask := by
            rw [Nat.dvd_iff_mod_eq_zero]
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
            by_cases hj : j < b
            · simp [hj, hb_min j hj]
            · simp [hj]
          obtain ⟨q, hq⟩ := hpow
          have hq_odd : q % 2 = 1 := by
            have h1 := hb_set
            rw [hq, Nat.mul_comm, Nat.testBit_mul_two_pow] at h1
            simp only [Nat.le_refl, Nat.sub_self, decide_true, Bool.true_and, Nat.testBit_zero] at h1
            have h2 := Nat.mod_two_eq_zero_or_one q
            rcases h2 with h2 | h2
            · simp [h2] at h1
            · exact h2
          have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
          have hsub : mask - 1 = 2 ^ b * (q - 1) + (2 ^ b - 1) := by
            rw [hq]
            have : 2 ^ b * q = 2 ^ b * (q - 1) + 2 ^ b := by
              cases q with
              | zero => omega
              | succ r => simp [Nat.mul_succ]
            omega
          rw [Nat.testBit_and]
          by_cases hlt_i : i < b
          · simp [hb_min i hlt_i, Nat.ne_of_lt hlt_i]
          · by_cases heq_i : i = b
            · subst heq_i
              rw [hb_set]
              have ht : (mask - 1).testBit b = false := by
                rw [hsub, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ b - 1 < 2 ^ b)]
                have hnot : ¬ (b < b) := Nat.lt_irrefl b
                rw [ite_eq_right hnot, Nat.sub_self, Nat.testBit_zero]
                simp [show (q - 1) % 2 = 0 by omega]
              simp [ht]
            · have hgt_i : b < i := by omega
              have ht1 : (mask - 1).testBit i = (q - 1).testBit (i - b) := by
                rw [hsub, Nat.testBit_two_pow_mul_add _ (by omega : 2 ^ b - 1 < 2 ^ b)]
                rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt hgt_i))]
              have ht2 : mask.testBit i = q.testBit (i - b) := by
                rw [hq, Nat.mul_comm, Nat.testBit_mul_two_pow]
                simp [Nat.le_of_lt hgt_i]
              have hq_bit : (q - 1).testBit (i - b) = q.testBit (i - b) := by
                cases hdiff : i - b with
                | zero => omega
                | succ r =>
                  rw [Nat.testBit_succ, Nat.testBit_succ, show (q - 1) / 2 = q / 2 by omega]
              rw [ht1, hq_bit, ← ht2]
              simp [heq_i]
        obtain ⟨b, hb_lt, hb_set, hbits⟩ := hlow
        have hmem_erase : members n (mask &&& (mask - 1)) = (members n mask).erase ⟨b, hb_lt⟩ := by
          ext x
          simp only [Finset.mem_erase, mem_members, Exact.Certificate.FiniteBitset.mem, hbits, Bool.and_eq_true,
            decide_eq_true_eq, ne_eq, Fin.ext_iff]
          tauto
        have hcard : (members n (mask &&& (mask - 1))).card + 1 = (members n mask).card := by
          have hb_mem : (⟨b, hb_lt⟩ : Fin n) ∈ members n mask := mem_members.mpr hb_set
          rw [hmem_erase, Finset.card_erase_add_one hb_mem]
        rw [ih (mask &&& (mask - 1)) hlt (by omega)]
        omega
  exact haux n m hb (by simpa using Finset.card_le_univ (members n m))

private def validTriFace {v : Nat} (f : Tile v) (a b c fb : Nat) : Bool :=
  if h : a < b ∧ b < c ∧ c < v then
    decide (f = {⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, h.2.2⟩}) &&
      (fb == (1 <<< Lower.NativeKernel.triCode a b c))
  else false

private def extractTriArrays {v : Nat} (faces : Array (Tile v)) :
    Array Nat × Array Nat × Array Nat × Array Nat :=
  let triples := faces.map fun f =>
    let l := (f.sort (· ≤ ·)).map Fin.val
    let a := l.getD 0 0
    let b := l.getD 1 0
    let c := l.getD 2 0
    (a, b, c, (1 : Nat) <<< Lower.NativeKernel.triCode a b c)
  (triples.map (·.1), triples.map (·.2.1), triples.map (·.2.2.1), triples.map (·.2.2.2))

private def validTriArrays {v : Nat} (faces : Array (Tile v))
    (v0 v1 v2 fbit : Array Nat) : Bool :=
  (List.range faces.size).all fun i =>
    validTriFace (faces.getD i default) (v0.getD i 0) (v1.getD i 0) (v2.getD i 0) (fbit.getD i 0)

private theorem buildPatchState_spec {v : Nat} (faces : Array (Tile v))
    (v0 v1 v2 fbit : Array Nat) (hvalid : validTriArrays faces v0 v1 v2 fbit = true)
    (idxs : List Nat) (hidxs : ∀ i ∈ idxs, i < faces.size)
    (adj0 : Array Nat) (hadj0 : adj0.size = v) (pnum0 : Nat) :
    let res := Lower.NativeKernel.buildPatchState v v0 v1 v2 fbit idxs adj0 pnum0
    res.1.size = v ∧
    (∀ u : Fin v, ∀ w : Fin v, (res.1.getD u.val 0).testBit w.val =
      ((adj0.getD u.val 0).testBit w.val ||
        decide (u ≠ w ∧ ∃ i ∈ idxs, u ∈ faces.getD i default ∧ w ∈ faces.getD i default))) ∧
    (∀ u : Fin v, ∀ k, v ≤ k → (res.1.getD u.val 0).testBit k = (adj0.getD u.val 0).testBit k) ∧
    (∀ k, res.2.testBit k =
      (pnum0.testBit k ||
        decide (∃ i ∈ idxs, code (faces.getD i default) = k))) := by
  induction idxs generalizing adj0 pnum0 with
  | nil =>
    refine ⟨hadj0, fun u w => by simp [Lower.NativeKernel.buildPatchState],
      fun u k _ => rfl, fun k => by simp [Lower.NativeKernel.buildPatchState]⟩
  | cons idx rest ih =>
    have hidx_lt : idx < faces.size := hidxs idx List.mem_cons_self
    have hv := List.all_eq_true.mp hvalid idx (List.mem_range.mpr hidx_lt)
    unfold validTriFace at hv
    split at hv
    · rename_i hord
      obtain ⟨hfeq, hfb⟩ := Bool.and_eq_true_iff.mp hv
      have hfeq' := of_decide_eq_true hfeq
      have hfb' := beq_iff_eq.mp hfb
      set a := v0.getD idx 0
      set b := v1.getD idx 0
      set c := v2.getD idx 0
      have ha_lt : a < adj0.size := by rw [hadj0]; omega
      let adj1 := adj0.set a (adj0[a] ||| (1 <<< b) ||| (1 <<< c))
      have hb_lt : b < adj1.size := by simp [adj1, hadj0]; omega
      let adj2 := adj1.set b (adj1[b] ||| (1 <<< a) ||| (1 <<< c))
      have hc_lt : c < adj2.size := by simp [adj2, adj1, hadj0]; omega
      let adj3 := adj2.set c (adj2[c] ||| (1 <<< a) ||| (1 <<< b))
      have hsz3 : adj3.size = v := by simp [adj3, adj2, adj1, hadj0]
      have hstep_adj (u : Fin v) (k : Nat) :
          (adj3.getD u.val 0).testBit k =
            ((adj0.getD u.val 0).testBit k ||
              decide ((u.val = a ∧ (k = b ∨ k = c)) ∨
                      (u.val = b ∧ (k = a ∨ k = c)) ∨
                      (u.val = c ∧ (k = a ∨ k = b)))) := by
        have hget (arr : Array Nat) (pos val : Nat) (hpos : pos < arr.size) (x : Nat) :
            (arr.set pos val).getD x 0 = if pos = x then val else arr.getD x 0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
          by_cases hpx : pos = x
          · subst hpx; simp [hpos]
          · rw [Array.getElem?_set_ne hpos hpx]; simp [hpx]
        have hget_val (arr : Array Nat) (p : Nat) (hp : p < arr.size) : arr[p] = arr.getD p 0 := by
          simp [Array.getD_eq_getD_getElem?, hp]
        have h1 : adj1.getD u.val 0 = if a = u.val then adj0.getD a 0 ||| (1 <<< b) ||| (1 <<< c) else adj0.getD u.val 0 := by
          rw [show adj1 = adj0.set a (adj0[a] ||| (1 <<< b) ||| (1 <<< c)) from rfl, hget _ _ _ ha_lt, hget_val _ _ ha_lt]
        have h2 : adj2.getD u.val 0 = if b = u.val then adj1.getD b 0 ||| (1 <<< a) ||| (1 <<< c) else adj1.getD u.val 0 := by
          rw [show adj2 = adj1.set b (adj1[b] ||| (1 <<< a) ||| (1 <<< c)) from rfl, hget _ _ _ hb_lt, hget_val _ _ hb_lt]
        have h3 : adj3.getD u.val 0 = if c = u.val then adj2.getD c 0 ||| (1 <<< a) ||| (1 <<< b) else adj2.getD u.val 0 := by
          rw [show adj3 = adj2.set c (adj2[c] ||| (1 <<< a) ||| (1 <<< b)) from rfl, hget _ _ _ hc_lt, hget_val _ _ hc_lt]
        have h1b : adj1.getD b 0 = adj0.getD b 0 := by
          rw [show adj1 = adj0.set a (adj0[a] ||| (1 <<< b) ||| (1 <<< c)) from rfl, hget _ _ _ ha_lt, ite_eq_right (by omega : a ≠ b)]
        have h1c : adj1.getD c 0 = adj0.getD c 0 := by
          rw [show adj1 = adj0.set a (adj0[a] ||| (1 <<< b) ||| (1 <<< c)) from rfl, hget _ _ _ ha_lt, ite_eq_right (by omega : a ≠ c)]
        have h2c : adj2.getD c 0 = adj0.getD c 0 := by
          rw [show adj2 = adj1.set b (adj1[b] ||| (1 <<< a) ||| (1 <<< c)) from rfl, hget _ _ _ hb_lt, ite_eq_right (by omega : b ≠ c), h1c]
        rw [h3]
        by_cases huc : c = u.val
        · rw [ite_eq_left huc, h2c, huc, Nat.testBit_or, Nat.testBit_or,
            Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
            Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor <;> intro hh
          · rcases hh with (hh | rfl) | rfl
            · exact Or.inl hh
            · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inl rfl⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨trivial, Or.inr rfl⟩))
          · rcases hh with hh | ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨_, rfl | rfl⟩
            · exact Or.inl (Or.inl hh)
            · omega
            · omega
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
        · rw [ite_eq_right huc, h2]
          by_cases hub : b = u.val
          · rw [ite_eq_left hub, h1b, hub, Nat.testBit_or, Nat.testBit_or,
              Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
              Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.eq_iff_iff]
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor <;> intro hh
            · rcases hh with (hh | rfl) | rfl
              · exact Or.inl hh
              · exact Or.inr (Or.inr (Or.inl ⟨trivial, Or.inl rfl⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨trivial, Or.inr rfl⟩))
            · rcases hh with hh | ⟨h1', _⟩ | ⟨_, rfl | rfl⟩ | ⟨h3', _⟩
              · exact Or.inl (Or.inl hh)
              · omega
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
              · omega
          · rw [ite_eq_right hub, h1]
            by_cases hua : a = u.val
            · rw [ite_eq_left hua, hua, Nat.testBit_or, Nat.testBit_or,
                Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
                Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.eq_iff_iff]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor <;> intro hh
              · rcases hh with (hh | rfl) | rfl
                · exact Or.inl hh
                · exact Or.inr (Or.inl ⟨trivial, Or.inl rfl⟩)
                · exact Or.inr (Or.inl ⟨trivial, Or.inr rfl⟩)
              · rcases hh with hh | ⟨_, rfl | rfl⟩ | ⟨h2', _⟩ | ⟨h3', _⟩
                · exact Or.inl (Or.inl hh)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr rfl
                · omega
                · omega
            · rw [ite_eq_right hua, Bool.eq_iff_iff]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              constructor
              · exact Or.inl
              · rintro (hh | ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨h3', _⟩)
                · exact hh
                · omega
                · omega
                · omega
      have hgetD_idx : faces.getD idx default = faces.getInternal idx hidx_lt := by
        simp [Array.getD_eq_getD_getElem?, hidx_lt]
      have hcode : Lower.NativeKernel.triCode a b c = code (faces.getD idx default) := by
        rw [hgetD_idx, hfeq']
        exact triCode_eq_code ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, hord.2.2⟩ hord.1 hord.2.1
      have hstep_pnum (k : Nat) :
          (pnum0 ||| fbit.getD idx 0).testBit k =
            (pnum0.testBit k || decide (code (faces.getD idx default) = k)) := by
        rw [Nat.testBit_or, hfb', Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, hcode]
      have hrec := ih (fun i hi => hidxs i (List.mem_cons_of_mem idx hi)) adj3 hsz3 (pnum0 ||| fbit.getD idx 0)
      have hred : Lower.NativeKernel.buildPatchState v v0 v1 v2 fbit (idx :: rest) adj0 pnum0 =
          Lower.NativeKernel.buildPatchState v v0 v1 v2 fbit rest adj3 (pnum0 ||| fbit.getD idx 0) := by
        conv_lhs => unfold Lower.NativeKernel.buildPatchState
        dsimp only
        have h1 : (if ha : a < adj0.size then adj0.set a (adj0[a] ||| (1 <<< b) ||| (1 <<< c)) else adj0) = adj1 :=
          dite_eq_left ha_lt
        rw [h1]
        have h2 : (if hb : b < adj1.size then adj1.set b (adj1[b] ||| (1 <<< a) ||| (1 <<< c)) else adj1) = adj2 :=
          dite_eq_left hb_lt
        rw [h2]
        have h3 : (if hc : c < adj2.size then adj2.set c (adj2[c] ||| (1 <<< a) ||| (1 <<< b)) else adj2) = adj3 :=
          dite_eq_left hc_lt
        rw [h3]
      dsimp only at hrec ⊢
      rw [hred]
      refine ⟨hrec.1, fun u w => ?_, fun u k hk => ?_, fun k => ?_⟩
      · rw [hrec.2.1 u w, hstep_adj u w.val]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        have hmem_idx : (u ≠ w ∧ u ∈ faces.getD idx default ∧ w ∈ faces.getD idx default) ↔
            ((u.val = a ∧ (w.val = b ∨ w.val = c)) ∨
             (u.val = b ∧ (w.val = a ∨ w.val = c)) ∨
             (u.val = c ∧ (w.val = a ∨ w.val = b))) := by
          rw [hgetD_idx, hfeq']
          simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff]
          omega
        constructor
        · rintro ((h0 | hcur) | ⟨hne, i, hi, hu, hw⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨(hmem_idx.mpr hcur).1, idx, Or.inl rfl, (hmem_idx.mpr hcur).2⟩
          · exact Or.inr ⟨hne, i, Or.inr hi, hu, hw⟩
        · rintro (h0 | ⟨hne, i, rfl | hi, hu, hw⟩)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr (hmem_idx.mp ⟨hne, hu, hw⟩))
          · exact Or.inr ⟨hne, i, hi, hu, hw⟩
      · rw [hrec.2.2.1 u k hk, hstep_adj u k]
        have hfalse : decide ((u.val = a ∧ (k = b ∨ k = c)) ∨
            (u.val = b ∧ (k = a ∨ k = c)) ∨ (u.val = c ∧ (k = a ∨ k = b))) = false := by
          apply decide_eq_false; omega
        rw [hfalse, Bool.or_false]
      · rw [hrec.2.2.2 k, hstep_pnum k]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((h0 | hcur) | ⟨i, hi, hci⟩)
          · exact Or.inl h0
          · exact Or.inr ⟨idx, Or.inl rfl, hcur⟩
          · exact Or.inr ⟨i, Or.inr hi, hci⟩
        · rintro (h0 | ⟨i, rfl | hi, hci⟩)
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr hci)
          · exact Or.inr ⟨i, hi, hci⟩
    · simp at hv

private theorem pnum_eq_sum_bit {v : Nat} (faces : Array (Tile v))
    (v0 v1 v2 fbit : Array Nat) (hvalid : validTriArrays faces v0 v1 v2 fbit = true)
    (idxs : List Nat) (hidxs : ∀ i ∈ idxs, i < faces.size)
    (pnum : Nat)
    (hpnum : ∀ k, pnum.testBit k = decide (∃ i ∈ idxs, code (faces.getD i default) = k)) :
    let X := (idxs.map fun i => faces.getD i default).toFinset
    pnum = ∑ t ∈ X, bit t ∧
    (∀ a b c : Fin v, a.val < b.val → b.val < c.val →
      pnum.testBit (Lower.NativeKernel.triCode a.val b.val c.val) = decide (({a, b, c} : Tile v) ∈ X)) := by
  intro X
  have hcode_inj : ∀ i ∈ idxs, ∀ j ∈ idxs,
      code (faces.getD i default) = code (faces.getD j default) →
        faces.getD i default = faces.getD j default := by
    intro i hi j hj hceq
    have hvi := List.all_eq_true.mp hvalid i (List.mem_range.mpr (hidxs i hi))
    have hvj := List.all_eq_true.mp hvalid j (List.mem_range.mpr (hidxs j hj))
    unfold validTriFace at hvi hvj
    split at hvi
    · split at hvj
      · rename_i hoi hoj
        have hfi := of_decide_eq_true (Bool.and_eq_true_iff.mp hvi).1
        have hfj := of_decide_eq_true (Bool.and_eq_true_iff.mp hvj).1
        rw [hfi, hfj, ← triCode_eq_code _ _ _ hoi.1 hoi.2.1, ← triCode_eq_code _ _ _ hoj.1 hoj.2.1] at hceq
        obtain ⟨ha, hb, hc⟩ := triCode_inj_aux _ _ _ _ _ _ hoi.1 hoi.2.1 hoj.1 hoj.2.1 hceq
        rw [hfi, hfj]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      · simp at hvj
    · simp at hvi
  have hcode_inj_X : Set.InjOn code (X : Set (Tile v)) := by
    intro t1 ht1 t2 ht2 heq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht1)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht2)
    exact hcode_inj i hi j hj heq
  have hsum_testBit (S : Finset (Tile v)) (hinj : Set.InjOn code (S : Set (Tile v))) :
      ∀ k : Nat, (∑ t ∈ S, bit t).testBit k = decide (∃ t ∈ S, code t = k) := by
    classical
    induction S using Finset.induction_on with
    | empty => intro k; simp
    | @insert a S ha ih =>
      intro k
      rw [Finset.sum_insert ha]
      have hdisj : (bit a) &&& (∑ t ∈ S, bit t) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro m
        rw [Nat.testBit_and, Nat.zero_testBit, ih (hinj.mono (Finset.subset_insert a S)) m]
        unfold bit
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hm : code a = m
        · subst hm
          have hno : ¬ ∃ t ∈ S, code t = code a := by
            rintro ⟨t, ht, hct⟩
            have hta := hinj (Finset.mem_insert_of_mem ht) (Finset.mem_insert_self a S) hct
            exact ha (hta ▸ ht)
          simp [hno]
        · simp [hm]
      have hadd_or : bit a + ∑ t ∈ S, bit t = bit a ||| ∑ t ∈ S, bit t := by
        have haux : ∀ (x y : Nat), x &&& y = 0 → x + y = x ||| y := by
          intro x
          induction x using Nat.strongRecOn with
          | ind x ihx =>
            intro y hxy
            by_cases hx0 : x = 0
            · subst hx0; simp
            · have hdiv : (x / 2) &&& (y / 2) = 0 := by
                apply Nat.eq_of_testBit_eq; intro j
                have := congrArg (fun n => n.testBit (j + 1)) hxy
                rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at this
                rw [Nat.testBit_and, Nat.zero_testBit]
                exact this
              have hbit0 : ¬ (x % 2 = 1 ∧ y % 2 = 1) := by
                have := congrArg (fun n => n.testBit 0) hxy
                simp [Nat.testBit_zero] at this
                omega
              have hrec := ihx (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2) hdiv
              have hor_div : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
                apply Nat.eq_of_testBit_eq; intro j
                simp [Nat.testBit_or, ← Nat.testBit_succ]
              have hor_mod : (x ||| y) % 2 = x % 2 + y % 2 := by
                have := Nat.testBit_or x y 0
                simp [Nat.testBit_zero] at this
                have hx2 := Nat.mod_two_eq_zero_or_one x
                have hy2 := Nat.mod_two_eq_zero_or_one y
                have hxy2 := Nat.mod_two_eq_zero_or_one (x ||| y)
                rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> simp_all
              omega
        exact haux _ _ hdisj
      rw [hadd_or, Nat.testBit_or, ih (hinj.mono (Finset.subset_insert a S)) k]
      unfold bit
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨t, Or.inr ht, rfl⟩
      · rintro ⟨t, rfl | ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, ht, rfl⟩
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [hpnum k, hsum_testBit X hcode_inj_X k]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, X, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨faces.getD i default, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  · intro a b c hab hbc
    rw [hpnum, triCode_eq_code a b c hab hbc]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, X, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, hi, hceq⟩
      have hvi := List.all_eq_true.mp hvalid i (List.mem_range.mpr (hidxs i hi))
      unfold validTriFace at hvi
      split at hvi
      · rename_i hoi
        have hfi := of_decide_eq_true (Bool.and_eq_true_iff.mp hvi).1
        rw [hfi, ← triCode_eq_code _ _ _ hoi.1 hoi.2.1, ← triCode_eq_code a b c hab hbc] at hceq
        obtain ⟨ha, hb, hc⟩ := triCode_inj_aux _ _ _ _ _ _ hoi.1 hoi.2.1 hab hbc hceq
        refine ⟨i, hi, ?_⟩
        rw [hfi]
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      · simp at hvi
    · rintro ⟨i, hi, hfeq⟩
      exact ⟨i, hi, congrArg code hfeq⟩

private theorem checkCliques_iff {v : Nat} (adj : Array Nat) (pnum : Nat)
    (X : Finset (Tile v))
    (hadj : ∀ u w : Fin v, (adj.getD u.val 0).testBit w.val =
      decide (u ≠ w ∧ ∃ t ∈ X, u ∈ t ∧ w ∈ t))
    (htri : ∀ a b c : Fin v, a.val < b.val → b.val < c.val →
      pnum.testBit (Lower.NativeKernel.triCode a.val b.val c.val) = decide (({a, b, c} : Tile v) ∈ X)) :
    Lower.NativeKernel.checkCliques v adj pnum v 0 = true ↔
      ∀ i j l : Fin v, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
        (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
        (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile v) ∈ X := by
  have hL : ∀ (i j : Fin v) (rem l0 : Nat),
      Lower.NativeKernel.checkCliquesL v i.val j.val
          (adj.getD i.val 0 &&& adj.getD j.val 0) pnum rem l0 = true ↔
        ∀ l : Fin v, l0 ≤ l.val → l.val < l0 + rem →
          (adj.getD i.val 0).testBit l.val = true →
          (adj.getD j.val 0).testBit l.val = true →
          pnum.testBit (Lower.NativeKernel.triCode i.val j.val l.val) = true := by
    intro i j rem
    induction rem with
    | zero =>
      intro l0; simp [Lower.NativeKernel.checkCliquesL]; omega
    | succ rem ih =>
      intro l0
      unfold Lower.NativeKernel.checkCliquesL
      by_cases hl : l0 < v
      · simp only [hl, ↓reduceIte]
        by_cases hbad : ((adj.getD i.val 0 &&& adj.getD j.val 0).testBit l0 &&
            !(pnum.testBit (Lower.NativeKernel.triCode i.val j.val l0))) = true
        · simp only [hbad, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
          obtain ⟨hcm, hnp⟩ := Bool.and_eq_true_iff.mp hbad
          rw [Nat.testBit_and, Bool.and_eq_true] at hcm
          refine ⟨⟨l0, hl⟩, Nat.le_refl _, by dsimp only; omega, hcm.1, hcm.2, ?_⟩
          simpa using hnp
        · simp only [Bool.eq_false_iff.mpr hbad, Bool.false_eq_true, ↓reduceIte, ih (l0 + 1)]
          constructor
          · intro h l hge hlt hi hj
            by_cases heq : l.val = l0
            · have hlf : l = ⟨l0, hl⟩ := Fin.ext heq
              subst hlf
              by_contra hnp
              dsimp only at hi hj hnp
              apply hbad
              rw [Nat.testBit_and]
              exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hi, hj⟩, by simp [Bool.eq_false_iff.mpr hnp]⟩
            · exact h l (by omega) (by omega) hi hj
          · intro h l hge hlt hi hj
            exact h l (by omega) (by omega) hi hj
      · simp only [hl, ↓reduceIte, true_iff]
        intro l hge _ _ _; have := l.isLt; omega
  have hJ : ∀ (i : Fin v) (rem j0 : Nat),
      Lower.NativeKernel.checkCliquesJ v i.val (adj.getD i.val 0) adj pnum rem j0 = true ↔
        ∀ j : Fin v, j0 ≤ j.val → j.val < j0 + rem →
          (adj.getD i.val 0).testBit j.val = true →
          ∀ l : Fin v, j.val < l.val →
            (adj.getD i.val 0).testBit l.val = true →
            (adj.getD j.val 0).testBit l.val = true →
            pnum.testBit (Lower.NativeKernel.triCode i.val j.val l.val) = true := by
    intro i rem
    induction rem with
    | zero =>
      intro j0; simp [Lower.NativeKernel.checkCliquesJ]; omega
    | succ rem ih =>
      intro j0
      unfold Lower.NativeKernel.checkCliquesJ
      by_cases hj : j0 < v
      · simp only [hj, ↓reduceIte]
        by_cases hai : (adj.getD i.val 0).testBit j0 = true
        · simp only [hai, ↓reduceIte]
          have hL' := hL i ⟨j0, hj⟩ (v - (j0 + 1)) (j0 + 1)
          by_cases hok : Lower.NativeKernel.checkCliquesL v i.val j0
              (adj.getD i.val 0 &&& adj.getD j0 0) pnum (v - (j0 + 1)) (j0 + 1) = true
          · simp only [hok, ↓reduceIte, ih (j0 + 1)]
            constructor
            · intro h j hge hlt hji l hjl hil hlj
              by_cases heq : j.val = j0
              · have hjf : j = ⟨j0, hj⟩ := Fin.ext heq
                subst hjf
                have := l.isLt
                exact hL'.mp hok l (by omega) (by omega) hil hlj
              · exact h j (by omega) (by omega) hji l hjl hil hlj
            · intro h j hge hlt hji l hjl hil hlj
              exact h j (by omega) (by omega) hji l hjl hil hlj
          · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte, false_iff]
            intro h
            apply hok
            rw [hL']
            intro l hl1 _ hil hjl
            exact h ⟨j0, hj⟩ (Nat.le_refl _) (by dsimp only; omega) hai l (by dsimp only; omega) hil hjl
        · simp only [Bool.eq_false_iff.mpr hai, Bool.false_eq_true, ↓reduceIte, ih (j0 + 1)]
          constructor
          · intro h j hge hlt hji
            by_cases heq : j.val = j0
            · rw [heq] at hji; exact False.elim (hai hji)
            · exact h j (by omega) (by omega) hji
          · intro h j hge hlt hji
            exact h j (by omega) (by omega) hji
      · simp only [hj, ↓reduceIte, true_iff]
        intro j hge _ _ _ _ _ _; have := j.isLt; omega
  have hI : ∀ (rem i0 : Nat),
      Lower.NativeKernel.checkCliques v adj pnum rem i0 = true ↔
        ∀ i : Fin v, i0 ≤ i.val → i.val < i0 + rem →
          ∀ j : Fin v, i.val < j.val → (adj.getD i.val 0).testBit j.val = true →
          ∀ l : Fin v, j.val < l.val → (adj.getD i.val 0).testBit l.val = true →
          (adj.getD j.val 0).testBit l.val = true →
          pnum.testBit (Lower.NativeKernel.triCode i.val j.val l.val) = true := by
    intro rem
    induction rem with
    | zero =>
      intro i0; simp [Lower.NativeKernel.checkCliques]; omega
    | succ rem ih =>
      intro i0
      unfold Lower.NativeKernel.checkCliques
      by_cases hi : i0 < v
      · simp only [hi, ↓reduceIte]
        have hJ' := hJ ⟨i0, hi⟩ (v - (i0 + 1)) (i0 + 1)
        by_cases hok : Lower.NativeKernel.checkCliquesJ v i0 (adj.getD i0 0) adj pnum
            (v - (i0 + 1)) (i0 + 1) = true
        · simp only [hok, ↓reduceIte, ih (i0 + 1)]
          constructor
          · intro h i hge hlt j hij hji l hjl hil hlj
            by_cases heq : i.val = i0
            · have hif : i = ⟨i0, hi⟩ := Fin.ext heq
              subst hif
              have := j.isLt
              exact hJ'.mp hok j (by omega) (by omega) hji l hjl hil hlj
            · exact h i (by omega) (by omega) j hij hji l hjl hil hlj
          · intro h i hge hlt j hij hji l hjl hil hlj
            exact h i (by omega) (by omega) j hij hji l hjl hil hlj
        · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte, false_iff]
          intro h
          apply hok
          rw [hJ']
          intro j hj1 _ hji l hjl hil hlj
          exact h ⟨i0, hi⟩ (Nat.le_refl _) (by dsimp only; omega) j (by dsimp only; omega) hji l hjl hil hlj
      · simp only [hi, ↓reduceIte, true_iff]
        intro i hge _ _ _ _ _ _ _ _; have := i.isLt; omega
  rw [hI v 0]
  have hsymm (a b : Fin v) : (a ≠ b ∧ ∃ t ∈ X, a ∈ t ∧ b ∈ t) ↔ (b ≠ a ∧ ∃ t ∈ X, b ∈ t ∧ a ∈ t) := by
    constructor <;> rintro ⟨hne, t, ht, h1, h2⟩ <;> exact ⟨hne.symm, t, ht, h2, h1⟩
  constructor
  · intro h i j l hij hjl hli
    have h1 : i.val ≠ j.val := fun e => hij.1 (Fin.ext e)
    have h2 : j.val ≠ l.val := fun e => hjl.1 (Fin.ext e)
    have h3 : l.val ≠ i.val := fun e => hli.1 (Fin.ext e)
    have hord (a b c : Fin v) (hab : a.val < b.val) (hbc : b.val < c.val)
        (h_ab : a ≠ b ∧ ∃ t ∈ X, a ∈ t ∧ b ∈ t)
        (h_bc : b ≠ c ∧ ∃ t ∈ X, b ∈ t ∧ c ∈ t)
        (h_ac : a ≠ c ∧ ∃ t ∈ X, a ∈ t ∧ c ∈ t) : ({a, b, c} : Tile v) ∈ X := by
      have hp := h a (Nat.zero_le _) (by rw [Nat.zero_add]; exact a.isLt) b hab ((hadj a b).symm ▸ decide_eq_true h_ab)
        c hbc ((hadj a c).symm ▸ decide_eq_true h_ac) ((hadj b c).symm ▸ decide_eq_true h_bc)
      rw [htri a b c hab hbc] at hp
      exact of_decide_eq_true hp
    rcases lt_or_gt_of_ne h1 with h_ij | h_ji
    · rcases lt_or_gt_of_ne h2 with h_jl | h_lj
      · exact hord i j l h_ij h_jl hij hjl ((hsymm l i).mp hli)
      · rcases lt_or_gt_of_ne h3 with h_li | h_il
        · have := hord l i j h_li h_ij hli hij ((hsymm j l).mp hjl)
          convert this using 1; ext x; simp; tauto
        · have := hord i l j h_il h_lj ((hsymm l i).mp hli) ((hsymm j l).mp hjl) hij
          convert this using 1; ext x; simp; tauto
    · rcases lt_or_gt_of_ne h2 with h_jl | h_lj
      · rcases lt_or_gt_of_ne h3 with h_li | h_il
        · have := hord j l i h_jl h_li hjl hli ((hsymm i j).mp hij)
          convert this using 1; ext x; simp; tauto
        · have := hord j i l h_ji h_il ((hsymm i j).mp hij) ((hsymm l i).mp hli) hjl
          convert this using 1; ext x; simp; tauto
      · have := hord l j i h_lj h_ji ((hsymm j l).mp hjl) ((hsymm i j).mp hij) hli
        convert this using 1; ext x; simp; tauto
  · intro h i _ _ j hij hji l hjl hil hlj
    rw [htri i j l hij hjl, decide_eq_true_eq]
    rw [hadj i j, decide_eq_true_eq] at hji
    rw [hadj i l, decide_eq_true_eq] at hil
    rw [hadj j l, decide_eq_true_eq] at hlj
    exact h i j l hji hlj ((hsymm i l).mp hil)

private theorem clearBits_lt {nf : Nat} (free cut : Nat) (hfree : free < 2 ^ nf) :
    Lower.NativeKernel.clearBits free cut < 2 ^ nf := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  unfold Lower.NativeKernel.clearBits
  rw [Nat.testBit_xor, Nat.testBit_and]
  have hf : free.testBit k = false :=
    Nat.testBit_lt_two_pow (hfree.trans_le (Nat.pow_le_pow_right (by decide) hk))
  simp [hf]

private theorem denseLoopPatch12_eq {ne nf : Nat}
    (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (faceV0 faceV1 faceV2 faceBit fanMasks shellAdd : Array Nat)
    (deepLimitMask : Nat) (onValid : Nat → List Nat → Bool)
    (n wait free xsMask : Nat) (idxs : List Nat)
    (hfree : free < 2 ^ nf)
    (hmask : ∀ k, xsMask.testBit k = decide (k ∈ idxs)) :
    Lower.NativeKernel.denseLoopPatch12 options edgeMasks stepEdges ne nf
        faceV0 faceV1 faceV2 faceBit fanMasks shellAdd deepLimitMask onValid
        n wait free xsMask idxs =
      Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf
        (fun xs => Lower.NativeKernel.checkPatch12Leaf faceV0 faceV1 faceV2 faceBit
          fanMasks shellAdd deepLimitMask
          (xs.foldl (fun m i => m ||| (1 <<< i)) 0) xs onValid)
        n wait free idxs := by
  have hfold_testBit (l : List Nat) (init k : Nat) :
      (l.foldl (fun m i => m ||| (1 <<< i)) init).testBit k =
        (init.testBit k || decide (k ∈ l)) := by
    induction l generalizing init with
    | nil => simp
    | cons a rest ih =>
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h1 | rfl) | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h2
  induction n generalizing wait free xsMask idxs with
  | zero =>
    unfold Lower.NativeKernel.denseLoopPatch12 Lower.NativeKernel.denseLoop
    have hmeq : xsMask = idxs.foldl (fun m i => m ||| (1 <<< i)) 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [hmask k, hfold_testBit, Nat.zero_testBit, Bool.false_or]
    rw [hmeq]
  | succ n ih =>
    unfold Lower.NativeKernel.denseLoopPatch12 Lower.NativeKernel.denseLoop
    split
    · rfl
    · have hbm_le : Lower.NativeKernel.branchMask options ne nf wait free ≤ free := by
        unfold Lower.NativeKernel.branchMask
        cases Lower.NativeKernel.chooseEdge options free ne wait none (nf + 1) with
        | none => exact Nat.le_refl _
        | some _ => exact Nat.and_le_left
      have hbm_lt : Lower.NativeKernel.branchMask options ne nf wait free < 2 ^ nf :=
        Nat.lt_of_le_of_lt hbm_le hfree
      rw [Bool.eq_iff_iff, allBits_native_eq, allBits_native_eq, allBits_eq _ _ _ hbm_lt, allBits_eq _ _ _ hbm_lt]
      have hstep (i : Nat) :
          Lower.NativeKernel.denseLoopPatch12 options edgeMasks stepEdges ne nf
              faceV0 faceV1 faceV2 faceBit fanMasks shellAdd deepLimitMask onValid n
              (wait ^^^ edgeMasks.getD i 0)
              (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
              (xsMask ||| (1 <<< i)) (i :: idxs) =
            Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf
              (fun xs => Lower.NativeKernel.checkPatch12Leaf faceV0 faceV1 faceV2 faceBit
                fanMasks shellAdd deepLimitMask
                (xs.foldl (fun m j => m ||| (1 <<< j)) 0) xs onValid) n
              (wait ^^^ edgeMasks.getD i 0)
              (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
              (i :: idxs) := by
        apply ih
        · exact clearBits_lt free _ hfree
        · intro k
          rw [Nat.testBit_or, hmask k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
          constructor
          · rintro (h | rfl)
            · exact Or.inr h
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr rfl
            · exact Or.inl h
      constructor <;> intro h i hi <;> [rw [← hstep i]; rw [hstep i]] <;> exact h i hi

private theorem denseLoop_congr_valid {ne nf : Nat}
    (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (f g : List Nat → Bool) (n wait free : Nat) (idxs : List Nat)
    (hfree : free < 2 ^ nf) (hidxs : ∀ i ∈ idxs, i < nf)
    (hfg : ∀ xs, (∀ i ∈ xs, i < nf) → f xs = g xs) :
    Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf f n wait free idxs =
      Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf g n wait free idxs := by
  induction n generalizing wait free idxs with
  | zero =>
    unfold Lower.NativeKernel.denseLoop
    rw [hfg idxs hidxs]
  | succ n ih =>
    unfold Lower.NativeKernel.denseLoop
    split
    · rfl
    · have hbm_le : Lower.NativeKernel.branchMask options ne nf wait free ≤ free := by
        unfold Lower.NativeKernel.branchMask
        cases Lower.NativeKernel.chooseEdge options free ne wait none (nf + 1) with
        | none => exact Nat.le_refl _
        | some _ => exact Nat.and_le_left
      have hbm_lt : Lower.NativeKernel.branchMask options ne nf wait free < 2 ^ nf :=
        Nat.lt_of_le_of_lt hbm_le hfree
      rw [Bool.eq_iff_iff, allBits_native_eq, allBits_native_eq, allBits_eq _ _ _ hbm_lt, allBits_eq _ _ _ hbm_lt]
      have hstep (i : Nat) (hi : (Lower.NativeKernel.branchMask options ne nf wait free).testBit i = true) :
          Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf f n
              (wait ^^^ edgeMasks.getD i 0)
              (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
              (i :: idxs) =
            Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf g n
              (wait ^^^ edgeMasks.getD i 0)
              (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
              (i :: idxs) := by
        have hilt : i < nf := by
          by_contra hge
          have hfalse := Nat.testBit_lt_two_pow (hbm_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
          rw [hi] at hfalse; cases hfalse
        apply ih
        · exact clearBits_lt free _ hfree
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hilt
          · exact hidxs x hx'
      constructor <;> intro h i hi
      · rw [← hstep i hi]; exact h i hi
      · rw [hstep i hi]; exact h i hi

private theorem denseLoopMany13_eq {ne nf : Nat}
    (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (faceV0 faceV1 faceV2 faceBit : Array Nat) (deepMask : Nat)
    (onValid : List Nat → Bool) (n wait free : Nat) (idxs : List Nat) :
    Lower.NativeKernel.denseLoopMany13 options edgeMasks stepEdges ne nf
        faceV0 faceV1 faceV2 faceBit deepMask onValid n wait free idxs =
      Lower.NativeKernel.denseLoop options edgeMasks stepEdges ne nf
        (fun xs => Lower.NativeKernel.checkMany13Leaf faceV0 faceV1 faceV2 faceBit deepMask xs onValid)
        n wait free idxs := by
  induction n generalizing wait free idxs with
  | zero => dsimp only [Lower.NativeKernel.denseLoopMany13, Lower.NativeKernel.denseLoop]
  | succ n ih =>
    unfold Lower.NativeKernel.denseLoopMany13 Lower.NativeKernel.denseLoop
    split
    · rfl
    · congr 1; funext i; exact ih _ _ (i :: idxs)

private theorem denseSliceLoopMany13_eq {ne nf : Nat}
    (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (faceV0 faceV1 faceV2 faceBit : Array Nat) (deepMask : Nat)
    (onValid : List Nat → Bool) (parts key depth n wait free path : Nat) (idxs : List Nat) :
    Lower.NativeKernel.denseSliceLoopMany13 options edgeMasks stepEdges ne nf
        faceV0 faceV1 faceV2 faceBit deepMask onValid parts key depth n wait free path idxs =
      Lower.NativeKernel.denseSliceLoop options edgeMasks stepEdges ne nf
        (fun xs => Lower.NativeKernel.checkMany13Leaf faceV0 faceV1 faceV2 faceBit deepMask xs onValid)
        parts key depth n wait free path idxs := by
  induction depth generalizing n wait free path idxs with
  | zero =>
    unfold Lower.NativeKernel.denseSliceLoopMany13 Lower.NativeKernel.denseSliceLoop
    simp only [denseLoopMany13_eq]
  | succ depth ih =>
    cases n with
    | zero =>
      unfold Lower.NativeKernel.denseSliceLoopMany13 Lower.NativeKernel.denseSliceLoop
      simp only [denseLoopMany13_eq]
    | succ n =>
      unfold Lower.NativeKernel.denseSliceLoopMany13 Lower.NativeKernel.denseSliceLoop
      split
      · rfl
      · congr 1; funext i; exact ih _ _ _ _ (i :: idxs)

private theorem denseSliceLoop_congr_valid {ne nf : Nat}
    (options edgeMasks : Array Nat) (stepEdges : Array (List Nat))
    (f g : List Nat → Bool) (parts key depth n wait free path : Nat) (idxs : List Nat)
    (hfree : free < 2 ^ nf) (hidxs : ∀ i ∈ idxs, i < nf)
    (hfg : ∀ xs, (∀ i ∈ xs, i < nf) → f xs = g xs) :
    Lower.NativeKernel.denseSliceLoop options edgeMasks stepEdges ne nf f parts key depth n wait free path idxs =
      Lower.NativeKernel.denseSliceLoop options edgeMasks stepEdges ne nf g parts key depth n wait free path idxs := by
  induction depth generalizing n wait free path idxs with
  | zero =>
    unfold Lower.NativeKernel.denseSliceLoop
    split
    · exact denseLoop_congr_valid options edgeMasks stepEdges f g n wait free idxs hfree hidxs hfg
    · rfl
  | succ depth ih =>
    cases n with
    | zero =>
      unfold Lower.NativeKernel.denseSliceLoop
      split
      · exact denseLoop_congr_valid options edgeMasks stepEdges f g 0 wait free idxs hfree hidxs hfg
      · rfl
    | succ n =>
      unfold Lower.NativeKernel.denseSliceLoop
      split
      · rfl
      · have hbm_le : Lower.NativeKernel.branchMask options ne nf wait free ≤ free := by
          unfold Lower.NativeKernel.branchMask
          cases Lower.NativeKernel.chooseEdge options free ne wait none (nf + 1) with
          | none => exact Nat.le_refl _
          | some _ => exact Nat.and_le_left
        have hbm_lt : Lower.NativeKernel.branchMask options ne nf wait free < 2 ^ nf :=
          Nat.lt_of_le_of_lt hbm_le hfree
        rw [Bool.eq_iff_iff, allBits_native_eq, allBits_native_eq, allBits_eq _ _ _ hbm_lt, allBits_eq _ _ _ hbm_lt]
        have hstep (i : Nat) (hi : (Lower.NativeKernel.branchMask options ne nf wait free).testBit i = true) :
            Lower.NativeKernel.denseSliceLoop options edgeMasks stepEdges ne nf f parts key depth n
                (wait ^^^ edgeMasks.getD i 0)
                (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
                (31 * path + i) (i :: idxs) =
              Lower.NativeKernel.denseSliceLoop options edgeMasks stepEdges ne nf g parts key depth n
                (wait ^^^ edgeMasks.getD i 0)
                (Lower.NativeKernel.clearBits free (2 ^ i ||| Lower.NativeKernel.closeEdges options wait (stepEdges.getD i [])))
                (31 * path + i) (i :: idxs) := by
          have hilt : i < nf := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (hbm_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
            rw [hi] at this; cases this
          apply ih
          · exact clearBits_lt free _ hfree
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hilt
            · exact hidxs x hx'
        constructor <;> intro h i hi
        · rw [← hstep i hi]; exact h i hi
        · rw [hstep i hi]; exact h i hi

private theorem checkPatch12DegreesLoop_iff (adj shellAdd : Array Nat) (deepLimitMask : Nat)
    (hbound : ∀ v : Fin 12, adj.getD v.val 0 < 2 ^ 12) :
    Lower.NativeKernel.checkPatch12DegreesLoop adj shellAdd deepLimitMask 12 false = true ↔
      (∀ v : Fin 12, 4 ≤ (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0) ∧
      (∀ v : Fin 12, deepLimitMask.testBit v.val = true →
        (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0 ≤ 10) ∧
      (∃ v : Fin 12, (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0 < 6) := by
  have haux : ∀ (rem : Nat) (hrem : rem ≤ 12) (hasLow : Bool),
      Lower.NativeKernel.checkPatch12DegreesLoop adj shellAdd deepLimitMask rem hasLow = true ↔
        (∀ v : Fin 12, 12 - rem ≤ v.val →
          4 ≤ (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0) ∧
        (∀ v : Fin 12, 12 - rem ≤ v.val → deepLimitMask.testBit v.val = true →
          (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0 ≤ 10) ∧
        (hasLow = true ∨ ∃ v : Fin 12, 12 - rem ≤ v.val ∧
          (members 12 (adj.getD v.val 0)).card + shellAdd.getD v.val 0 < 6) := by
    intro rem
    induction rem with
    | zero =>
      intro _ hasLow
      unfold Lower.NativeKernel.checkPatch12DegreesLoop
      constructor
      · intro h
        exact ⟨fun v hv => by omega, fun v hv _ => by omega, Or.inl h⟩
      · rintro ⟨_, _, h | ⟨v, hv, _⟩⟩
        · exact h
        · omega
    | succ rem ih =>
      intro hrem hasLow
      unfold Lower.NativeKernel.checkPatch12DegreesLoop
      dsimp only
      have hv_lt : 11 - rem < 12 := by omega
      let vf : Fin 12 := ⟨11 - rem, hv_lt⟩
      have hvf : vf.val = 11 - rem := rfl
      rw [popCap_eq_card 12 _ (hbound vf)]
      set d := (members 12 (adj.getD (11 - rem) 0)).card + shellAdd.getD (11 - rem) 0
      by_cases hd4 : d < 4
      · simp only [hd4, ↓reduceIte, Bool.false_eq_true, false_iff]
        rintro ⟨h4, _, _⟩
        have h4v := h4 vf (by omega)
        rw [hvf] at h4v
        omega
      · simp only [hd4, ↓reduceIte]
        by_cases hlim : (deepLimitMask.testBit (11 - rem) && decide (10 < d)) = true
        · simp only [hlim, ↓reduceIte, Bool.false_eq_true, false_iff]
          obtain ⟨htb, h10⟩ := Bool.and_eq_true_iff.mp hlim
          have h10' := of_decide_eq_true h10
          rintro ⟨_, hle, _⟩
          have hlev := hle vf (by omega) (by simpa [hvf] using htb)
          rw [hvf] at hlev
          omega
        · simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
          have hlim_imp : deepLimitMask.testBit (11 - rem) = true → d ≤ 10 := by
            intro htb
            by_contra hgt
            apply hlim
            simp [htb, show 10 < d by omega]
          constructor
          · rintro ⟨h4, h10, hlow⟩
            refine ⟨fun v hv => ?_, fun v hv htb => ?_, ?_⟩
            · by_cases heq : v.val = 11 - rem
              · rw [heq]; omega
              · exact h4 v (by omega)
            · by_cases heq : v.val = 11 - rem
              · rw [heq] at htb ⊢; exact hlim_imp htb
              · exact h10 v (by omega) htb
            · rcases hlow with hor | ⟨v, hv, hlt⟩
              · rcases Bool.or_eq_true_iff.mp hor with hl | hd6
                · exact Or.inl hl
                · exact Or.inr ⟨vf, by omega, by rw [hvf]; exact of_decide_eq_true hd6⟩
              · exact Or.inr ⟨v, by omega, hlt⟩
          · rintro ⟨h4, h10, hlow⟩
            refine ⟨fun v hv => h4 v (by omega), fun v hv htb => h10 v (by omega) htb, ?_⟩
            rcases hlow with hl | ⟨v, hv, hlt⟩
            · exact Or.inl (by simp [hl])
            · by_cases heq : v.val = 11 - rem
              · rw [heq] at hlt
                exact Or.inl (by simp [show d < 6 from hlt])
              · exact Or.inr ⟨v, by omega, hlt⟩
  simpa using haux 12 (Nat.le_refl 12) false

private theorem checkMany13RankLoop_iff (adj : Array Nat) (deepMask : Nat)
    (hbound : ∀ v : Fin 13, adj.getD v.val 0 < 2 ^ 13) :
    Lower.NativeKernel.checkMany13RankLoop adj deepMask 13 = true ↔
      ∀ v : Fin 13, deepMask.testBit v.val = true →
        4 ≤ (members 13 (adj.getD v.val 0)).card := by
  have haux : ∀ (rem : Nat) (hrem : rem ≤ 13),
      Lower.NativeKernel.checkMany13RankLoop adj deepMask rem = true ↔
        ∀ v : Fin 13, 13 - rem ≤ v.val → deepMask.testBit v.val = true →
          4 ≤ (members 13 (adj.getD v.val 0)).card := by
    intro rem
    induction rem with
    | zero => intro _; simp [Lower.NativeKernel.checkMany13RankLoop]
    | succ rem ih =>
      intro hrem
      unfold Lower.NativeKernel.checkMany13RankLoop
      dsimp only
      have hv_lt : 12 - rem < 13 := by omega
      let vf : Fin 13 := ⟨12 - rem, hv_lt⟩
      have hvf : vf.val = 12 - rem := rfl
      rw [popCap_eq_card 13 _ (hbound vf)]
      by_cases hbad : (deepMask.testBit (12 - rem) &&
          decide ((members 13 (adj.getD (12 - rem) 0)).card < 4)) = true
      · rw [ite_eq_left hbad]
        simp only [Bool.false_eq_true, false_iff]
        obtain ⟨htb, hlt⟩ := Bool.and_eq_true_iff.mp hbad
        have hlt' := of_decide_eq_true hlt
        intro h
        have hv4 := h vf (by omega) (by simpa [hvf] using htb)
        rw [hvf] at hv4
        omega
      · rw [ite_eq_right hbad, ih (by omega)]
        have hok : deepMask.testBit (12 - rem) = true → 4 ≤ (members 13 (adj.getD (12 - rem) 0)).card := by
          intro htb
          by_contra hlt
          apply hbad
          exact Bool.and_eq_true_iff.mpr ⟨htb, decide_eq_true (by omega)⟩
        constructor
        · intro h v hv htb
          by_cases heq : v.val = 12 - rem
          · rw [heq] at htb ⊢; exact hok htb
          · exact h v (by omega) htb
        · intro h v hv htb
          exact h v (by omega) htb
  simpa using haux 13 (Nat.le_refl 13)

/-- Run `runDense` on a 12-vertex patch with compiled pure-`Init` fan, degree, and clique filtering. -/
@[no_expose] def runDensePatch12 (s : Space (Tile 12) (Tile 12))
    (fanMasks shellAdd : Array Nat) (deepLimitMask : Nat)
    (onValid : Nat → Finset (Tile 12) → Bool)
    (fallback : Finset (Tile 12) → Bool) (n : Nat) : Bool :=
  if regular s ∧ triangular s ∧ s.faces.Nodup then
    let p := buildDense s
    let faces := p.steps.toArray.map Move.face
    let (v0, v1, v2, fbit) := extractTriArrays faces
    if validTriArrays faces v0 v1 v2 fbit then
      Lower.NativeKernel.denseLoopPatch12 p.options.toArray
        (p.steps.toArray.map Move.edgeMask)
        (p.steps.toArray.map fun m => m.edges.map Fin.val)
        s.edges.length s.faces.length v0 v1 v2 fbit fanMasks shellAdd deepLimitMask
        (fun pnum xs => onValid pnum (xs.map fun i => faces.getD i default).toFinset)
        n (pack (rimAt s)) (pack (fun _ : F s => true)) 0 []
    else runDense s fallback n
  else runClosedCached s fallback n

theorem runDensePatch12_eq (s : Space (Tile 12) (Tile 12))
    (fanMasks shellAdd : Array Nat) (deepLimitMask : Nat)
    (onValid : Nat → Finset (Tile 12) → Bool)
    (fallback : Finset (Tile 12) → Bool) (n : Nat)
    (hfans : ∀ (xs : List Nat), (∀ i ∈ xs, i < s.faces.length) →
      let X := (xs.map fun i => s.faces.getD i default).toFinset
      let xm := xs.foldl (fun m i => m ||| (1 <<< i)) 0
      (fanMasks.all fun fm => (xm &&& fm) != fm) = s.allowed X)
    (hfb : ∀ (X : Finset (Tile 12)),
      let deg := fun v : Fin 12 =>
        (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0
      let isFinal := decide (
        (∀ v : Fin 12, 4 ≤ deg v) ∧
        (∀ v : Fin 12, deepLimitMask.testBit v.val = true → deg v ≤ 10) ∧
        (∃ v : Fin 12, deg v < 6) ∧
        (∀ i j l : Fin 12, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 12) ∈ X))
      fallback X = (!isFinal || onValid (∑ t ∈ X, bit t) X)) :
    runDensePatch12 s fanMasks shellAdd deepLimitMask onValid fallback n =
      runDense s fallback n := by
  unfold runDensePatch12 runDense
  split
  · rename_i ok
    dsimp only
    split
    · rename_i hval
      let p := buildDense s
      let faces := p.steps.toArray.map Move.face
      have hfsz : faces.size = s.faces.length := by simp [faces, p, buildDense]
      rw [denseLoopPatch12_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pack_bounded _) (by simp)]
      apply denseLoop_congr_valid _ _ _ _ _ _ _ _ _ (pack_bounded _) (by simp)
      intro xs hxs
      have hxs' : ∀ i ∈ xs, i < faces.size := fun i hi => hfsz ▸ hxs i hi
      let X := (xs.map fun i => faces.getD i default).toFinset
      have hfaces_eq (i : Nat) (hi : i < s.faces.length) : faces.getD i default = s.faces.getD i default := by
        simp [faces, p, buildDense, makeMove, faceAt, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi]
      have hX_eq : X = (xs.map fun i => s.faces.getD i default).toFinset :=
        congrArg List.toFinset (List.map_congr_left fun i hi => hfaces_eq i (hxs i hi))
      unfold Lower.NativeKernel.checkPatch12Leaf
      dsimp only
      rw [hfans xs hxs, ← hX_eq]
      cases hall : s.allowed X
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        have hst := buildPatchState_spec faces
          (extractTriArrays faces).1 (extractTriArrays faces).2.1
          (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
          hval xs hxs' (Array.replicate 12 0) Array.size_replicate 0
        set st := Lower.NativeKernel.buildPatchState 12
          (extractTriArrays faces).1 (extractTriArrays faces).2.1
          (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
          xs (Array.replicate 12 0) 0
        have hadj_X (u w : Fin 12) :
            (st.1.getD u.val 0).testBit w.val = decide (u ≠ w ∧ ∃ t ∈ X, u ∈ t ∧ w ∈ t) := by
          have h1 := hst.2.1 u w
          have hrep : (Array.replicate 12 0).getD u.val 0 = 0 := by
            simp [Array.getD_eq_getD_getElem?, u.isLt]
          rw [hrep, Nat.zero_testBit, Bool.false_or] at h1
          rw [h1, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, X, List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨hne, i, hi, hu, hw⟩
            exact ⟨hne, faces.getD i default, ⟨i, hi, rfl⟩, hu, hw⟩
          · rintro ⟨hne, t, ⟨i, hi, rfl⟩, hu, hw⟩
            exact ⟨hne, i, hi, hu, hw⟩
        have hadj_lt (u : Fin 12) : st.1.getD u.val 0 < 2 ^ 12 := by
          apply Nat.lt_pow_two_of_testBit
          intro k hk
          rw [hst.2.2.1 u k hk]
          have hrep : (Array.replicate 12 0).getD u.val 0 = 0 := by
            simp [Array.getD_eq_getD_getElem?, u.isLt]
          simp [hrep]
        have hmem_card (u : Fin 12) :
            (members 12 (st.1.getD u.val 0)).card =
              (Finset.univ.filter fun w => u ≠ w ∧ ∃ t ∈ X, u ∈ t ∧ w ∈ t).card := by
          congr 1
          ext w
          simp only [mem_members, Exact.Certificate.FiniteBitset.mem, Finset.mem_filter, Finset.mem_univ,
            true_and, hadj_X u w, decide_eq_true_eq]
        have hpnum_spec : ∀ k, st.2.testBit k = decide (∃ i ∈ xs, code (faces.getD i default) = k) := by
          intro k
          simpa using hst.2.2.2 k
        have hpnum := pnum_eq_sum_bit faces
          (extractTriArrays faces).1 (extractTriArrays faces).2.1
          (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
          hval xs hxs' st.2 hpnum_spec
        have hdeg := checkPatch12DegreesLoop_iff st.1 shellAdd deepLimitMask hadj_lt
        have hclq := checkCliques_iff st.1 st.2 X hadj_X hpnum.2
        have hfin : (Lower.NativeKernel.checkPatch12DegreesLoop st.1 shellAdd deepLimitMask 12 false &&
            Lower.NativeKernel.checkCliques 12 st.1 st.2 12 0) =
            decide (
              (∀ v : Fin 12, 4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0) ∧
              (∀ v : Fin 12, deepLimitMask.testBit v.val = true →
                (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0 ≤ 10) ∧
              (∃ v : Fin 12, (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0 < 6) ∧
              (∀ i j l : Fin 12, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
                (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
                (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 12) ∈ X)) := by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, hdeg, hclq]
          simp only [hmem_card]
          tauto
        rw [hfin, hfb X, hpnum.1]
        cases decide (
            (∀ v : Fin 12, 4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0) ∧
            (∀ v : Fin 12, deepLimitMask.testBit v.val = true →
              (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0 ≤ 10) ∧
            (∃ v : Fin 12, (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card + shellAdd.getD v.val 0 < 6) ∧
            (∀ i j l : Fin 12, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
              (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
              (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 12) ∈ X))
        · simp
        · rfl
    · rfl
  · rfl

/-- Run `runDense` on a 13-vertex `ManySearch` patch with compiled pure-`Init` rank and clique filtering. -/
@[no_expose] def runDenseMany13 (s : Space (Tile 13) (Tile 13)) (deepMask : Nat)
    (onValid : Finset (Tile 13) → Bool) (fallback : Finset (Tile 13) → Bool) (n : Nat) : Bool :=
  if regular s ∧ triangular s ∧ s.faces.Nodup then
    let p := buildDense s
    let faces := p.steps.toArray.map Move.face
    let (v0, v1, v2, fbit) := extractTriArrays faces
    if validTriArrays faces v0 v1 v2 fbit then
      Lower.NativeKernel.denseLoopMany13 p.options.toArray
        (p.steps.toArray.map Move.edgeMask)
        (p.steps.toArray.map fun m => m.edges.map Fin.val)
        s.edges.length s.faces.length v0 v1 v2 fbit deepMask
        (fun xs => onValid (xs.map fun i => faces.getD i default).toFinset)
        n (pack (rimAt s)) (pack (fun _ : F s => true)) []
    else runDense s fallback n
  else runClosedCached s fallback n

/-- Run `runDenseSlice` on a 13-vertex `ManySearch` patch with compiled pure-`Init` rank and clique filtering. -/
@[no_expose] def runDenseSliceMany13 (s : Space (Tile 13) (Tile 13)) (deepMask : Nat)
    (onValid : Finset (Tile 13) → Bool) (fallback : Finset (Tile 13) → Bool)
    (n depth parts key : Nat) : Bool :=
  if regular s ∧ triangular s ∧ s.faces.Nodup then
    let p := buildDense s
    let faces := p.steps.toArray.map Move.face
    let (v0, v1, v2, fbit) := extractTriArrays faces
    if validTriArrays faces v0 v1 v2 fbit then
      Lower.NativeKernel.denseSliceLoopMany13 p.options.toArray
        (p.steps.toArray.map Move.edgeMask)
        (p.steps.toArray.map fun m => m.edges.map Fin.val)
        s.edges.length s.faces.length v0 v1 v2 fbit deepMask
        (fun xs => onValid (xs.map fun i => faces.getD i default).toFinset)
        parts key depth n (pack (rimAt s)) (pack (fun _ : F s => true)) 0 []
    else runDenseSlice s fallback n depth parts key
  else if key = 0 then runClosedCached s fallback n else true

private theorem checkMany13Leaf_eq (s : Space (Tile 13) (Tile 13)) (deepMask : Nat)
    (onValid : Finset (Tile 13) → Bool) (fallback : Finset (Tile 13) → Bool)
    (hallow : ∀ X, s.allowed X = true)
    (hfb : ∀ X, fallback X =
      (!(decide ((∀ v : Fin 13, deepMask.testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 13) ∈ X))) || onValid X))
    (hval : let faces := (buildDense s).steps.toArray.map Move.face
      validTriArrays faces (extractTriArrays faces).1 (extractTriArrays faces).2.1
        (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2 = true)
    (xs : List Nat) (hxs : ∀ i ∈ xs, i < s.faces.length) :
    let faces := (buildDense s).steps.toArray.map Move.face
    Lower.NativeKernel.checkMany13Leaf
      (extractTriArrays faces).1 (extractTriArrays faces).2.1
      (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2 deepMask xs
      (fun ys => onValid (ys.map fun i => faces.getD i default).toFinset) =
      (!s.allowed (xs.map fun i => faces.getD i default).toFinset ||
        fallback (xs.map fun i => faces.getD i default).toFinset) := by
  let faces := (buildDense s).steps.toArray.map Move.face
  have hfsz : faces.size = s.faces.length := by simp [faces, buildDense]
  have hxs' : ∀ i ∈ xs, i < faces.size := fun i hi => hfsz ▸ hxs i hi
  let X := (xs.map fun i => faces.getD i default).toFinset
  unfold Lower.NativeKernel.checkMany13Leaf
  dsimp only
  rw [hallow X]
  simp only [Bool.not_true, Bool.false_or]
  have hst := buildPatchState_spec faces
    (extractTriArrays faces).1 (extractTriArrays faces).2.1
    (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
    hval xs hxs' (Array.replicate 13 0) Array.size_replicate 0
  set st := Lower.NativeKernel.buildPatchState 13
    (extractTriArrays faces).1 (extractTriArrays faces).2.1
    (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
    xs (Array.replicate 13 0) 0
  have hadj_X (u w : Fin 13) :
      (st.1.getD u.val 0).testBit w.val = decide (u ≠ w ∧ ∃ t ∈ X, u ∈ t ∧ w ∈ t) := by
    have h1 := hst.2.1 u w
    have hrep : (Array.replicate 13 0).getD u.val 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, u.isLt]
    rw [hrep, Nat.zero_testBit, Bool.false_or] at h1
    rw [h1, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, X, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hne, i, hi, hu, hw⟩
      exact ⟨hne, faces.getD i default, ⟨i, hi, rfl⟩, hu, hw⟩
    · rintro ⟨hne, t, ⟨i, hi, rfl⟩, hu, hw⟩
      exact ⟨hne, i, hi, hu, hw⟩
  have hadj_lt (u : Fin 13) : st.1.getD u.val 0 < 2 ^ 13 := by
    apply Nat.lt_pow_two_of_testBit
    intro k hk
    rw [hst.2.2.1 u k hk]
    have hrep : (Array.replicate 13 0).getD u.val 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, u.isLt]
    simp [hrep]
  have hmem_card (u : Fin 13) :
      (members 13 (st.1.getD u.val 0)).card =
        (Finset.univ.filter fun w => u ≠ w ∧ ∃ t ∈ X, u ∈ t ∧ w ∈ t).card := by
    congr 1
    ext w
    simp only [mem_members, Exact.Certificate.FiniteBitset.mem, Finset.mem_filter, Finset.mem_univ,
      true_and, hadj_X u w, decide_eq_true_eq]
  have hpnum_spec : ∀ k, st.2.testBit k = decide (∃ i ∈ xs, code (faces.getD i default) = k) := by
    intro k
    simpa using hst.2.2.2 k
  have hpnum := pnum_eq_sum_bit faces
    (extractTriArrays faces).1 (extractTriArrays faces).2.1
    (extractTriArrays faces).2.2.1 (extractTriArrays faces).2.2.2
    hval xs hxs' st.2 hpnum_spec
  have hrk := checkMany13RankLoop_iff st.1 deepMask hadj_lt
  have hclq := checkCliques_iff st.1 st.2 X hadj_X hpnum.2
  have hcond : (Lower.NativeKernel.checkMany13RankLoop st.1 deepMask 13 &&
      Lower.NativeKernel.checkCliques 13 st.1 st.2 13 0) =
      decide ((∀ v : Fin 13, deepMask.testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 13) ∈ X)) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, hrk, hclq]
    simp only [hmem_card]
  rw [hcond, hfb X]
  cases decide ((∀ v : Fin 13, deepMask.testBit v.val = true →
      4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
    (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
      (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
      (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 13) ∈ X))
  · simp
  · rfl

theorem runDenseMany13_eq (s : Space (Tile 13) (Tile 13)) (deepMask : Nat)
    (onValid : Finset (Tile 13) → Bool) (fallback : Finset (Tile 13) → Bool) (n : Nat)
    (hallow : ∀ X, s.allowed X = true)
    (hfb : ∀ X, fallback X =
      (!(decide ((∀ v : Fin 13, deepMask.testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 13) ∈ X))) || onValid X)) :
    runDenseMany13 s deepMask onValid fallback n = runDense s fallback n := by
  unfold runDenseMany13 runDense
  split
  · rename_i ok
    dsimp only
    split
    · rename_i hval
      rw [denseLoopMany13_eq]
      apply denseLoop_congr_valid _ _ _ _ _ _ _ _ _ (pack_bounded _) (by simp)
      intro xs hxs
      exact checkMany13Leaf_eq s deepMask onValid fallback hallow hfb hval xs hxs
    · rfl
  · rfl

theorem runDenseSliceMany13_eq (s : Space (Tile 13) (Tile 13)) (deepMask : Nat)
    (onValid : Finset (Tile 13) → Bool) (fallback : Finset (Tile 13) → Bool)
    (n depth parts key : Nat)
    (hallow : ∀ X, s.allowed X = true)
    (hfb : ∀ X, fallback X =
      (!(decide ((∀ v : Fin 13, deepMask.testBit v.val = true →
          4 ≤ (Finset.univ.filter fun w => v ≠ w ∧ ∃ t ∈ X, v ∈ t ∧ w ∈ t).card) ∧
        (∀ i j l : Fin 13, (i ≠ j ∧ ∃ t ∈ X, i ∈ t ∧ j ∈ t) →
          (j ≠ l ∧ ∃ t ∈ X, j ∈ t ∧ l ∈ t) →
          (l ≠ i ∧ ∃ t ∈ X, l ∈ t ∧ i ∈ t) → ({i, j, l} : Tile 13) ∈ X))) || onValid X)) :
    runDenseSliceMany13 s deepMask onValid fallback n depth parts key =
      runDenseSlice s fallback n depth parts key := by
  unfold runDenseSliceMany13 runDenseSlice
  split
  · rename_i ok
    dsimp only
    split
    · rename_i hval
      rw [denseSliceLoopMany13_eq]
      apply denseSliceLoop_congr_valid _ _ _ _ _ _ _ _ _ _ _ _ _ (pack_bounded _) (by simp)
      intro xs hxs
      exact checkMany13Leaf_eq s deepMask onValid fallback hallow hfb hval xs hxs
    · rfl
  · rfl

end DiskCovering.N28.Lower.Classification.OneDeepPatch.Fast
