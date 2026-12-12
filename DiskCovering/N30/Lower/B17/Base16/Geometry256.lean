module

public import DiskCovering.N30.Lower.B17.Base16.Geometry036
meta import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry062
meta import DiskCovering.N30.Lower.B17.Base16.Geometry062
public import DiskCovering.N30.Lower.B17.Base16.Geometry125
meta import DiskCovering.N30.Lower.B17.Base16.Geometry125
public import DiskCovering.N30.Lower.B17.Base16.Geometry253
meta import DiskCovering.N30.Lower.B17.Base16.Geometry253
public import DiskCovering.N30.Lower.B17.Base16.Geometry255
meta import DiskCovering.N30.Lower.B17.Base16.Geometry255
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalExit
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch (K Q Patch word Open holds)
def keys:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalData.keys.decode.getD #[]
def claims:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalData.claims.decode.getD #[]
def receipt (m:K) (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search keys claims (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.pair m q) 20 0 keys.size-1
instance (m:K) (q:Q):Decidable (Patch m q (receipt m q) DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows):=by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Patch
  infer_instance

theorem subscriptions : ∀(q:Q)(m:K),Open m q → Patch m q (receipt m q) DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatchData.rows:=
  fun q m entered => (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.excluded m q entered).elim

theorem excluded (m:K) (q:Q) (entered:Open m q) (physical:DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.Clear m (word q)):False:=by
  obtain ⟨p,here,sz,eq,hit,pay⟩:=holds (subscriptions q m entered)
  exact Bool.noConfusion (hit.symm.trans (physical p (List.mem_of_getElem? here) sz (Or.elim pay Or.inr Or.inl) _ _ _ eq))

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalExit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage (digit)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (original shell)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage (turn inverse)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair (permitAt Allowed)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan (Matrix matrixTop bound)
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Fin.NatCast

abbrev U:=Fin DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.size
def targets:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.targets.decode.getD #[]
def live (u:U):=digit (DiskCovering.N30.Lower.B16.Individual.digits 12 ((targets[u.val]?.getD 0).toNat))
abbrev L:=Fin DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.leaderCount
def keys:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.words.decode.getD #[]
def offsets:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.offsets.decode.getD #[]
def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.pairs.decode.getD #[]
def views:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.views.decode.getD #[]
def canonical (l:L):=digit (DiskCovering.N30.Lower.B16.Individual.digits 12 ((keys[l.val]?.getD 0).toNat))
def start (i:ℕ):=(offsets[i]?.getD 0).toNat
def edges (l:L):=(List.range (start (l.val+1)-start l.val)).map
  (fun j:ℕ=>(pairs[start l.val+j]?.getD 0).toNat)
def first (e:ℕ):I:=Fin.ofNat 12 (e/12)
def last (e:ℕ):I:=Fin.ofNat 12 (e%12)
def view (u:U):=(views[u.val]?.getD 0).toNat
def leader (u:U):L:=Fin.ofNat DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordData.leaderCount (view u/24)
def shift (u:U):I:=Fin.ofNat 12 (view u/2%12)
def flip (u:U):=decide (view u%2=1)

def diagNonneg (q : Matrix) : Bool :=
  (List.finRange 16).all fun i => decide (0 ≤ bound q i i)

def checked (l:L) (g:I) (b:Bool):Bool:=
  let es:=edges l
  if es.isEmpty then true else
  let xs:=List.ofFn (fun i:I=>canonical l (inverse g b i))
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k:=12) 0 xs
  let y:=turn g b
  es.all fun e=> !(permitAt 0 xs q (y (first e)) (y (last e)) && permitAt 0 xs q (y (last e)) (y (first e)))

-- Cyclic-shift equivariance for `ReceiverExtraFans.close (k := 12) 0`

private def shiftPot (S : ℤ) (c u v : Pin) : ℤ :=
  S * (((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16))

private theorem shiftPot_self (S : ℤ) (c u : Pin) : shiftPot S c u u = 0 := by
  simp [shiftPot]

private theorem shiftPot_add (S : ℤ) (c u k v : Pin) :
    shiftPot S c u k + shiftPot S c k v = shiftPot S c u v := by
  unfold shiftPot; ring

private theorem shiftPot_neg (S : ℤ) (c u v : Pin) :
    shiftPot S (-c) (c + u) (c + v) = -shiftPot S c u v := by
  have h : ∀ (c u v : Pin),
      (((c + v).val + (-c).val : ℤ) / 16 - ((c + u).val + (-c).val : ℤ) / 16) =
      -(((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16)) := by decide
  unfold shiftPot
  rw [h c u v]
  ring

private theorem wrap_shift (S : ℤ) (c u v : Pin) :
    (if c + v < c + u then S else 0) = (if v < u then S else 0) + shiftPot S c u v := by
  have h := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.seam_shift c u v
  have hd : ((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16) =
      (if c + v < c + u then (1 : ℤ) else 0) - (if v < u then 1 else 0) := by omega
  unfold shiftPot
  rw [hd]
  split_ifs <;> ring

private def LeMat (top : ℤ) (A B : Matrix) : Prop :=
  ∀ i j : Pin, matrixGet top A i j ≤ matrixGet top B i j

private def TriOn (top : ℤ) (S : List Pin) (M : Matrix) : Prop :=
  ∀ i j : Pin, ∀ k ∈ S, matrixGet top M i j ≤ matrixGet top M i k + matrixGet top M k j

private def TriClosed (top : ℤ) (M : Matrix) : Prop :=
  ∀ i k j : Pin, matrixGet top M i j ≤ matrixGet top M i k + matrixGet top M k j

private def DiagNonneg (top : ℤ) (M : Matrix) : Prop :=
  ∀ t : Pin, 0 ≤ matrixGet top M t t

private def ShiftLe (top S : ℤ) (c : Pin) (M1 M2 : Matrix) : Prop :=
  ∀ u v : Pin, matrixGet top M1 u v - shiftPot S c u v ≤ matrixGet top M2 (c + u) (c + v)

private def ShiftEq (top S : ℤ) (c : Pin) (M1 M2 : Matrix) : Prop :=
  ∀ u v : Pin, matrixGet top M2 (c + u) (c + v) = matrixGet top M1 u v - shiftPot S c u v

private theorem relax_le (top : ℤ) (M : Matrix) (k : Pin) : LeMat top (relax top M k) M := by
  intro i j
  rw [relax, matrixOfFn_get]
  exact min_le_left _ _

private theorem foldl_relax_le (top : ℤ) (ks : List Pin) :
    ∀ M, LeMat top (ks.foldl (relax top) M) M := by
  induction ks with
  | nil => intro M i j; exact le_rfl
  | cons k ks ih =>
    intro M i j
    exact (ih (relax top M k) i j).trans (relax_le top M k i j)

private theorem closeFrom_le (top : ℤ) (M : Matrix) : LeMat top (closeFrom 16 top M) M :=
  foldl_relax_le top (List.finRange 16) M

private theorem relax_mono (top : ℤ) {A B : Matrix} (h : LeMat top A B) (k : Pin) :
    LeMat top (relax top A k) (relax top B k) := by
  intro i j
  rw [relax, matrixOfFn_get, relax, matrixOfFn_get]
  exact min_le_min (h i j) (add_le_add (h i k) (h k j))

private theorem relax_eq_of_triClosed (top : ℤ) {M : Matrix} (h : TriClosed top M) (k : Pin) :
    ∀ i j : Pin, matrixGet top (relax top M k) i j = matrixGet top M i j := by
  intro i j
  rw [relax, matrixOfFn_get]
  exact min_eq_left (h i k j)

private theorem foldl_relax_le_of_triClosed (top : ℤ) (ks : List Pin) {B : Matrix} (hB : TriClosed top B) :
    ∀ A, LeMat top B A → LeMat top B (ks.foldl (relax top) A) := by
  induction ks with
  | nil => intro A h; exact h
  | cons k ks ih =>
    intro A h
    apply ih (relax top A k)
    intro i j
    rw [← relax_eq_of_triClosed top hB k i j]
    exact relax_mono top h k i j

private theorem closeFrom_le_of_triClosed (top : ℤ) {B A : Matrix}
    (hB : TriClosed top B) (hBA : LeMat top B A) : LeMat top B (closeFrom 16 top A) :=
  foldl_relax_le_of_triClosed top (List.finRange 16) hB A hBA

private theorem foldl_relax_triOn (top : ℤ) (ks : List Pin) :
    ∀ (S : List Pin) (M : Matrix),
      TriOn top S M →
      DiagNonneg top (ks.foldl (relax top) M) →
      TriOn top (ks ++ S) (ks.foldl (relax top) M) := by
  induction ks with
  | nil => intro S M hTri _; exact hTri
  | cons p ks ih =>
    intro S M hTri hnn
    have hnn1 : DiagNonneg top (relax top M p) := fun t => (hnn t).trans (foldl_relax_le top ks _ t t)
    have hnn0 : DiagNonneg top M := fun t => (hnn1 t).trans (relax_le top M p t t)
    have hp : 0 ≤ matrixGet top M p p := hnn0 p
    have hTri1 : TriOn top (p :: S) (relax top M p) := by
      intro i j k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hkS
      · simp only [relax, matrixOfFn_get]
        omega
      · have h1 := hTri i j k hkS
        have h2 := hTri i p k hkS
        have h3 := hTri p j k hkS
        have h4 := hTri p p k hkS
        simp only [relax, matrixOfFn_get]
        omega
    have hres := ih (p :: S) (relax top M p) hTri1 hnn
    intro i j k hk
    apply hres i j k
    simp only [List.mem_append, List.mem_cons] at hk ⊢
    tauto

private theorem closeFrom_triClosed (top : ℤ) {M : Matrix}
    (hnn : DiagNonneg top (closeFrom 16 top M)) : TriClosed top (closeFrom 16 top M) := by
  have h := foldl_relax_triOn top (List.finRange 16) [] M (by intro _ _ _ h; cases h) hnn
  intro i k j
  exact h i j k (by simp)

private theorem closeFrom_shiftLe (top S : ℤ) (c : Pin) {A1 A2 : Matrix}
    (hTri1 : TriClosed top (closeFrom 16 top A1))
    (hbase : ShiftLe top S c (closeFrom 16 top A1) A2) :
    ShiftLe top S c (closeFrom 16 top A1) (closeFrom 16 top A2) := by
  let B2 : Matrix := matrixOfFn fun x y : Pin =>
    matrixGet top (closeFrom 16 top A1) (x - c) (y - c) - shiftPot S c (x - c) (y - c)
  have hTriB2 : TriClosed top B2 := by
    intro x z y
    simp only [B2, matrixOfFn_get]
    have h1 := hTri1 (x - c) (z - c) (y - c)
    have h2 := shiftPot_add S c (x - c) (z - c) (y - c)
    omega
  have hLe : LeMat top B2 A2 := by
    intro x y
    simp only [B2, matrixOfFn_get]
    have h := hbase (x - c) (y - c)
    simpa only [add_sub_cancel] using h
  have hfin := closeFrom_le_of_triClosed top hTriB2 hLe
  intro u v
  have h := hfin (c + u) (c + v)
  simpa only [B2, matrixOfFn_get, add_sub_cancel_left] using h

private theorem closeFrom_shiftEq (top S : ℤ) (c : Pin) {A1 A2 : Matrix}
    (hEq : ShiftEq top S c A1 A2)
    (hnn1 : DiagNonneg top (closeFrom 16 top A1)) :
    ShiftEq top S c (closeFrom 16 top A1) (closeFrom 16 top A2) := by
  have hTri1 : TriClosed top (closeFrom 16 top A1) := closeFrom_triClosed top hnn1
  have hbase12 : ShiftLe top S c (closeFrom 16 top A1) A2 := by
    intro u v
    rw [hEq u v]
    have h := closeFrom_le top A1 u v
    omega
  have h12 : ShiftLe top S c (closeFrom 16 top A1) (closeFrom 16 top A2) :=
    closeFrom_shiftLe top S c hTri1 hbase12
  have hnn2 : DiagNonneg top (closeFrom 16 top A2) := by
    intro t
    have h := h12 (t - c) (t - c)
    rw [shiftPot_self, sub_zero, add_sub_cancel] at h
    exact (hnn1 (t - c)).trans h
  have hTri2 : TriClosed top (closeFrom 16 top A2) := closeFrom_triClosed top hnn2
  have hbase21 : ShiftLe top S (-c) (closeFrom 16 top A2) A1 := by
    intro x y
    have heq := hEq (x - c) (y - c)
    rw [add_sub_cancel, add_sub_cancel] at heq
    have hle := closeFrom_le top A2 x y
    have hneg := shiftPot_neg S c (x - c) (y - c)
    rw [add_sub_cancel, add_sub_cancel] at hneg
    rw [show -c + x = x - c by abel, show -c + y = y - c by abel]
    omega
  have h21 : ShiftLe top S (-c) (closeFrom 16 top A2) (closeFrom 16 top A1) :=
    closeFrom_shiftLe top S (-c) hTri2 hbase21
  intro u v
  have hle1 := h12 u v
  have hle2 := h21 (c + u) (c + v)
  rw [shiftPot_neg S c u v, show -c + (c + u) = u by abel, show -c + (c + v) = v by abel] at hle2
  omega

-- Properties of cyclically rotated 12-words with sum 16

private def rotWord (w0 : List ℕ) (g : I) : List ℕ :=
  List.ofFn fun i : I => w0.getD (i - g).val 0

private def rotPin (w0 : List ℕ) (g : I) : Pin :=
  ((w0.drop (12 - g.val)).sum : Pin)

private theorem rotWord_eq_append (w0 : List ℕ) (hlen : w0.length = 12) (g : I) :
    rotWord w0 g = w0.drop (12 - g.val) ++ w0.take (12 - g.val) := by
  apply List.ext_getElem
  · simp [rotWord, hlen]
  · intro i h1 h2
    simp only [rotWord, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    have hg : g.val < 12 := g.isLt
    have hi : i < 12 := by simpa [rotWord] using h1
    by_cases hlt : i < g.val
    · have hsub : ((⟨i, hi⟩ : I) - g).val = 12 - g.val + i := by
        rw [Fin.sub_def]; dsimp only; omega
      rw [hsub, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_append_left (by simp [hlen]; omega), List.getElem_drop]
    · have hsub : ((⟨i, hi⟩ : I) - g).val = i - g.val := by
        rw [Fin.sub_def]; dsimp only; omega
      rw [hsub, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_append_right (by simp [hlen]; omega), List.getElem_take]
      congr 1
      simp [hlen]; omega

private theorem rotWord_length (w0 : List ℕ) (g : I) : (rotWord w0 g).length = 12 := by
  simp [rotWord]

private theorem rotWord_sum (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I) :
    (rotWord w0 g).sum = 16 := by
  rw [rotWord_eq_append w0 hlen g, List.sum_append, add_comm, ← List.sum_append,
    List.take_append_drop, hsum]

private theorem rotWord_getD (w0 : List ℕ) (g s : I) :
    (rotWord w0 g).getD (g + s).val 0 = w0.getD s.val 0 := by
  have hlt : (g + s).val < (rotWord w0 g).length := by simp [rotWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [rotWord, List.getElem_ofFn, Fin.eta, add_sub_cancel_left]

private theorem rotWord_rotWord_neg (w0 : List ℕ) (hlen : w0.length = 12) (g : I) :
    rotWord (rotWord w0 g) (-g) = w0 := by
  apply List.ext_getElem
  · simp [rotWord, hlen]
  · intro i h1 h2
    have hi : i < 12 := by omega
    simp only [rotWord, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    have hlt : ((⟨i, hi⟩ : I) - -g).val < 12 := Fin.isLt _
    rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
    have hcancel : (⟨i, hi⟩ : I) - -g - g = ⟨i, hi⟩ := by abel
    rw [hcancel, List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem rotPin_neg (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I) :
    rotPin (rotWord w0 g) (-g) = -rotPin w0 g := by
  have hg : g.val < 12 := g.isLt
  unfold rotPin
  by_cases hz : g.val = 0
  · have hg0 : g = 0 := Fin.ext hz
    subst hg0
    have hd1 : (rotWord w0 0).drop 12 = [] := List.drop_eq_nil_of_le (by rw [rotWord_length])
    have hd2 : w0.drop 12 = [] := List.drop_eq_nil_of_le (by omega)
    change (((rotWord w0 0).drop 12).sum : Pin) = -((w0.drop 12).sum : Pin)
    rw [hd1, hd2]; simp
  · rw [rotWord_eq_append w0 hlen g]
    have hng : (-g).val = 12 - g.val := by
      change (12 - g.val) % 12 = 12 - g.val; omega
    have hsub : 12 - (-g).val = g.val := by omega
    have hlenD : (w0.drop (12 - g.val)).length = g.val := by simp [hlen]; omega
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (by omega), hlenD, Nat.sub_self, List.drop_zero, List.nil_append]
    have htot : (w0.take (12 - g.val)).sum + (w0.drop (12 - g.val)).sum = 16 := by
      rw [← List.sum_append, List.take_append_drop, hsum]
    apply Fin.ext
    rw [Fin.neg_def]
    simp only [Fin.val_natCast]
    omega

private theorem prefixSum_rotWord_cases (w0 : List ℕ) (hlen : w0.length = 12) (_hsum : w0.sum = 16)
    (g s : I) :
    (s.val < 12 - g.val ∧
      (g + s).val = g.val + s.val ∧
      DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + s).val =
        (w0.drop (12 - g.val)).sum + DiskCovering.N30.Lower.B16.Individual.prefixSum w0 s.val) ∨
    (12 - g.val ≤ s.val ∧
      (g + s).val = s.val - (12 - g.val) ∧
      DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + s).val +
        (w0.take (12 - g.val)).sum = DiskCovering.N30.Lower.B16.Individual.prefixSum w0 s.val) := by
  have hg : g.val < 12 := g.isLt
  have hs : s.val < 12 := s.isLt
  have hlenD : (w0.drop (12 - g.val)).length = g.val := by simp [hlen]; omega
  by_cases hlt : s.val < 12 - g.val
  · left
    have hgs : (g + s).val = g.val + s.val := by
      change (g.val + s.val) % 12 = g.val + s.val; omega
    refine ⟨hlt, hgs, ?_⟩
    unfold DiskCovering.N30.Lower.B16.Individual.prefixSum
    rw [rotWord_eq_append w0 hlen g, hgs, List.take_append, hlenD, Nat.add_sub_cancel_left,
      List.take_of_length_le (by omega), List.sum_append, List.take_take, min_eq_left (by omega)]
  · right
    have hgs : (g + s).val = s.val - (12 - g.val) := by
      change (g.val + s.val) % 12 = s.val - (12 - g.val); omega
    refine ⟨by omega, hgs, ?_⟩
    unfold DiskCovering.N30.Lower.B16.Individual.prefixSum
    rw [rotWord_eq_append w0 hlen g, hgs, List.take_append_of_le_length (by omega)]
    have hsplit : w0.take s.val = w0.take (12 - g.val) ++ (w0.drop (12 - g.val)).take (s.val - (12 - g.val)) := by
      rw [← List.take_append_drop (12 - g.val) (w0.take s.val), List.take_take, min_eq_left (by omega),
        List.drop_take]
    have hsumSplit := congrArg List.sum hsplit
    rw [List.sum_append] at hsumSplit
    omega

private theorem prefixSum_rotWord_pin (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) :
    (DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + s).val : Pin) =
      rotPin w0 g + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 s.val : Pin) := by
  have htot : (w0.take (12 - g.val)).sum + (w0.drop (12 - g.val)).sum = 16 := by
    rw [← List.sum_append, List.take_append_drop, hsum]
  rcases prefixSum_rotWord_cases w0 hlen hsum g s with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h, rotPin]; push_cast; rfl
  · apply Fin.ext
    change DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + s).val % 16 =
      ((w0.drop (12 - g.val)).sum % 16 + DiskCovering.N30.Lower.B16.Individual.prefixSum w0 s.val % 16) % 16
    omega

private theorem prefixSum_succ_eq (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    DiskCovering.N30.Lower.B16.Individual.prefixSum w (i + 1) =
      DiskCovering.N30.Lower.B16.Individual.prefixSum w i + w.getD i 0 := by
  unfold DiskCovering.N30.Lower.B16.Individual.prefixSum
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.sum_append,
    List.sum_singleton, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem prefixSum_rotWord_succ_pin (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) :
    (DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) ((g + s).val + 1) : Pin) =
      rotPin w0 g + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 (s.val + 1) : Pin) := by
  rw [prefixSum_succ_eq (rotWord w0 g) (g + s).val (by rw [rotWord_length]; exact (g + s).isLt),
    prefixSum_succ_eq w0 s.val (by rw [hlen]; exact s.isLt), rotWord_getD]
  push_cast
  rw [prefixSum_rotWord_pin w0 hlen hsum g s, add_assoc]

private theorem receiver_rotWord (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g : I) (a : Pin) :
    (DiskCovering.N30.Lower.B16.Individual.receiver (rotWord w0 g) (rotPin w0 g + a).val : I) =
      g + (DiskCovering.N30.Lower.B16.Individual.receiver w0 a.val : I) := by
  have htot : (w0.take (12 - g.val)).sum + (w0.drop (12 - g.val)).sum = 16 := by
    rw [← List.sum_append, List.take_append_drop, hsum]
  obtain ⟨k, hk, hlo, hhi⟩ := DiskCovering.N30.Lower.B16.Individual.WordSymmetry.locate w0 a.val w0.length
    (by rw [DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_all, hsum]; exact a.isLt)
  have hk12 : k < 12 := by omega
  have hr1 : DiskCovering.N30.Lower.B16.Individual.receiver w0 a.val = k :=
    DiskCovering.N30.Lower.B16.Individual.WordSymmetry.receiver_of_interval w0 hk hlo hhi
  have hdk : w0.getD k 0 = DiskCovering.N30.Lower.B16.Individual.prefixSum w0 (k + 1) -
      DiskCovering.N30.Lower.B16.Individual.prefixSum w0 k := by
    have := prefixSum_succ_eq w0 k hk; omega
  have hrotD : (rotWord w0 g).getD (g + ⟨k, hk12⟩).val 0 = w0.getD k 0 := rotWord_getD w0 g ⟨k, hk12⟩
  have hsucc2 := prefixSum_succ_eq (rotWord w0 g) (g + ⟨k, hk12⟩).val (by rw [rotWord_length]; exact (g + ⟨k, hk12⟩).isLt)
  have ha16 : a.val < 16 := a.isLt
  have hpinVal : (rotPin w0 g + a).val = ((w0.drop (12 - g.val)).sum % 16 + a.val) % 16 := by
    unfold rotPin; simp only [Fin.val_add, Fin.val_natCast]
  have hrec2 : DiskCovering.N30.Lower.B16.Individual.receiver (rotWord w0 g) (rotPin w0 g + a).val = (g + ⟨k, hk12⟩).val := by
    apply DiskCovering.N30.Lower.B16.Individual.WordSymmetry.receiver_of_interval (rotWord w0 g)
      (by rw [rotWord_length]; exact (g + ⟨k, hk12⟩).isLt)
    · rcases prefixSum_rotWord_cases w0 hlen hsum g ⟨k, hk12⟩ with ⟨hlt, _, hps⟩ | ⟨hle, _, hps⟩
      · dsimp only at hlt hps
        have hleS : DiskCovering.N30.Lower.B16.Individual.prefixSum w0 (k + 1) ≤ (w0.take (12 - g.val)).sum :=
          DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_mono w0 (by omega)
        rw [hps, hpinVal]; omega
      · dsimp only at hle hps
        have hgeS : (w0.take (12 - g.val)).sum ≤ DiskCovering.N30.Lower.B16.Individual.prefixSum w0 k :=
          DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_mono w0 hle
        rw [hpinVal]; omega
    · rcases prefixSum_rotWord_cases w0 hlen hsum g ⟨k, hk12⟩ with ⟨hlt, _, hps⟩ | ⟨hle, _, hps⟩
      · dsimp only at hlt hps
        have hleS : DiskCovering.N30.Lower.B16.Individual.prefixSum w0 (k + 1) ≤ (w0.take (12 - g.val)).sum :=
          DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_mono w0 (by omega)
        rw [hsucc2, hrotD, hps, hpinVal]; omega
      · dsimp only at hle hps
        have hgeS : (w0.take (12 - g.val)).sum ≤ DiskCovering.N30.Lower.B16.Individual.prefixSum w0 k :=
          DiskCovering.N30.Lower.B16.Individual.WordSymmetry.prefix_mono w0 hle
        rw [hsucc2, hrotD, hpinVal]; omega
  rw [hrec2, hr1]
  simp only [Fin.cast_val_eq_self]
  apply Fin.ext
  change (g.val + k) % 12 = (g.val + k % 12) % 12
  rw [Nat.mod_eq_of_lt hk12]

-- Coarse closure equivariance

private theorem edgeFold_le_acc (i j : ℕ) (es : List Edge) :
    ∀ acc, edgeFold i j es acc ≤ acc := by
  induction es with
  | nil => intro acc; exact le_rfl
  | cons e es ih =>
    intro acc
    simp only [edgeFold]
    split_ifs
    · exact (ih _).trans (min_le_left _ _)
    · exact ih acc

private theorem edgeFold_le_of_mem (i j : ℕ) (es : List Edge) :
    ∀ acc {e : Edge}, e ∈ es → e.source = i → e.target = j → edgeFold i j es acc ≤ e.weight := by
  induction es with
  | nil => intro _ _ h; cases h
  | cons e0 es ih =>
    intro acc e he hs ht
    simp only [edgeFold]
    rcases List.mem_cons.mp he with rfl | htail
    · simp only [hs, ht, beq_self_eq_true, Bool.true_and, ite_true]
      exact (edgeFold_le_acc i j es _).trans (min_le_right _ _)
    · exact ih _ htail hs ht

private theorem le_edgeFold (i j : ℕ) (es : List Edge) :
    ∀ acc x, x ≤ acc → (∀ e ∈ es, e.source = i → e.target = j → x ≤ e.weight) →
      x ≤ edgeFold i j es acc := by
  induction es with
  | nil => intro _ _ hx _; exact hx
  | cons e0 es ih =>
    intro acc x hx hes
    simp only [edgeFold]
    apply ih
    · split_ifs with h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact le_min hx (hes e0 List.mem_cons_self h.1 h.2)
      · exact hx
    · intro e he
      exact hes e (List.mem_cons_of_mem _ he)

private theorem coarse_backward_bound (w : List ℕ) {M : Matrix}
    (hM : M = run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w))
    (hTri : TriClosed 2000000 M) (u v : Pin) :
    matrixGet 2000000 M u v ≤ if u < v then 1000000 else 0 := by
  have hstep : ∀ a : Pin, matrixGet 2000000 M (a + 1) a ≤ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap a (a + 1) := by
    intro a
    rw [hM]
    have hle := closeFrom_le 2000000 (matrixOfFn (B := 16) fun i j =>
      baseWeight 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w) i.val j.val) (a + 1) a
    rw [matrixOfFn_get] at hle
    have hmem : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward a ∈
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w := by
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, by simp⟩
    exact hle.trans (edgeFold_le_of_mem _ _ _ _ hmem rfl rfl)
  have hdiag : ∀ a : Pin, matrixGet 2000000 M a a ≤ 0 := by
    intro a
    rw [hM]
    have hle := closeFrom_le 2000000 (matrixOfFn (B := 16) fun i j =>
      baseWeight 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w) i.val j.val) a a
    rw [matrixOfFn_get] at hle
    exact hle.trans (by simpa [baseWeight] using edgeFold_le_acc a.val a.val _ 0)
  have hback : ∀ n : ℕ, ∀ a : Pin, n ≤ a.val → matrixGet 2000000 M a ⟨a.val - n, by omega⟩ ≤ 0 := by
    intro n
    induction n with
    | zero => intro a _; simpa using hdiag a
    | succ n ih =>
      intro a hn
      let b : Pin := ⟨a.val - 1, by omega⟩
      have ha : b + 1 = a := by apply Fin.ext; change (a.val - 1 + 1) % 16 = a.val; have := a.isLt; omega
      have hnb : ¬(a < b) := by change ¬(a.val < a.val - 1); omega
      have h1 : matrixGet 2000000 M a b ≤ 0 := by
        have hs := hstep b
        rw [ha] at hs
        simpa [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap, hnb] using hs
      have h2 := ih b (by dsimp [b]; omega)
      have heq : (⟨b.val - n, by dsimp [b]; omega⟩ : Pin) = ⟨a.val - (n + 1), by omega⟩ := by
        apply Fin.ext; dsimp [b]; omega
      rw [heq] at h2
      exact (hTri a b _).trans (by omega)
  by_cases hlt : u < v
  · rw [ite_eq_left hlt]
    have h1 : matrixGet 2000000 M u 0 ≤ 0 := by
      have h := hback u.val u le_rfl
      simpa using h
    have h2 : matrixGet 2000000 M 0 (15 : Pin) ≤ 1000000 := by
      have hs := hstep (15 : Pin)
      simpa [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap] using hs
    have h15 : (15 : Pin).val = 15 := rfl
    have h3 : matrixGet 2000000 M (15 : Pin) v ≤ 0 := by
      have hv := v.isLt
      have h := hback (15 - v.val) (15 : Pin) (by rw [h15]; omega)
      have heq : (⟨(15 : Pin).val - (15 - v.val), by rw [h15]; omega⟩ : Pin) = v := by
        apply Fin.ext; dsimp only; rw [h15]; omega
      rwa [heq] at h
    have h12 := hTri u 0 (15 : Pin)
    have h123 := hTri u (15 : Pin) v
    omega
  · rw [ite_eq_right hlt]
    have hle : v.val ≤ u.val := Nat.le_of_not_lt hlt
    have h := hback (u.val - v.val) u (by omega)
    have heq : (⟨u.val - (u.val - v.val), by omega⟩ : Pin) = v := by apply Fin.ext; dsimp only; omega
    rwa [heq] at h

private theorem coarse_shiftLe (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (hnn1 : DiagNonneg 2000000 (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0))) :
    ShiftLe 2000000 1000000 (rotPin w0 g)
      (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0))
      (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) (rotWord w0 g))) := by
  let c := rotPin w0 g
  let xs := rotWord w0 g
  let edges1 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0
  let edges2 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) xs
  let C1 := run (B := 16) 2000000 edges1
  have hTri1 : TriClosed 2000000 C1 := closeFrom_triClosed 2000000 hnn1
  apply closeFrom_shiftLe 2000000 1000000 c hTri1
  intro u v
  rw [matrixOfFn_get]
  apply le_edgeFold
  · by_cases huv : (c + u).val = (c + v).val
    · have heq : u = v := add_left_cancel (Fin.ext huv)
      subst heq
      rw [ite_eq_left rfl, shiftPot_self, sub_zero]
      have hle := closeFrom_le 2000000 (matrixOfFn (B := 16) fun i j => baseWeight 2000000 edges1 i.val j.val) u u
      rw [matrixOfFn_get] at hle
      exact hle.trans (by simpa [baseWeight] using edgeFold_le_acc u.val u.val _ 0)
    · rw [ite_eq_right huv]
      have hbk := coarse_backward_bound w0 rfl hTri1 u v
      have hcap : ∀ (c u v : Pin), (if u < v then (1000000 : ℤ) else 0) - shiftPot 1000000 c u v ≤ 2000000 := by decide
      exact (sub_le_sub_right hbk _).trans (hcap c u v)
  · intro e he hs ht
    have hmatch : ∃ e1 ∈ edges1, e1.source = u.val ∧ e1.target = v.val ∧ e.weight = e1.weight - shiftPot 1000000 c u v := by
      rcases List.mem_append.mp he with hgap | hrow
      · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hgap
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · have hau : a = c + u := Fin.ext hs
          have hav : a + 1 = c + v := Fin.ext ht
          have hvu : v = u + 1 := add_left_cancel (by rw [← hav, hau]; abel)
          refine ⟨DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit u (u + 1) 69967,
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, by simp⟩),
            rfl, by rw [hvu]; rfl, ?_⟩
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
          rw [hau, show c + u + 1 = c + (u + 1) by abel, hvu]
          have hw := wrap_shift 1000000 c u (u + 1)
          omega
        · have hav : a = c + v := Fin.ext ht
          have hau : a + 1 = c + u := Fin.ext hs
          have huv : u = v + 1 := add_left_cancel (by rw [← hau, hav]; abel)
          refine ⟨DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward v,
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩),
            by rw [huv]; rfl, rfl, ?_⟩
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.backward,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
          rw [hav, show c + v + 1 = c + (v + 1) by abel, huv]
          have hw := wrap_shift 1000000 c v (v + 1)
          have hsym := shiftPot_add 1000000 c (v + 1) v (v + 1)
          rw [shiftPot_self] at hsym
          omega
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hrow
        let i : I := j - g
        have hgi : g + i = j := by dsimp [i]; abel
        have ha : (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum xs j.val : Pin) =
            c + ((0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin)) := by
          rw [← hgi, prefixSum_rotWord_pin w0 hlen hsum g i]; abel
        have hx : xs.getD j.val 0 = w0.getD i.val 0 := by rw [← hgi]; exact rotWord_getD w0 g i
        have hrot : finRotate 12 j = g + finRotate 12 i := by
          apply Fin.ext
          have h1 : j.val = (g.val + i.val) % 12 := congrArg Fin.val hgi.symm
          simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Fin.val_add, h1]
          omega
        have hy : xs.getD (finRotate 12 j).val 0 = w0.getD (finRotate 12 i).val 0 := by
          rw [hrot]; exact rotWord_getD w0 g (finRotate 12 i)
        simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows, List.mem_cons,
          List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · have hau : (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin) = u :=
            add_left_cancel (by rw [← ha]; exact Fin.ext hs)
          have hbv : u + (1 + w0.getD i.val 0 : ℕ) = v := by
            apply add_left_cancel (a := c)
            have ht' : (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum xs j.val : Pin) + (1 + xs.getD j.val 0 : ℕ) = c + v := Fin.ext ht
            rw [ha, hx, hau] at ht'
            simpa only [add_assoc] using ht'
          refine ⟨DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit
              ((0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin))
              (((0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin)) + (1 + w0.getD i.val 0 : ℕ)) 226961,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows]⟩),
            congrArg Fin.val hau,
            by dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit]; rw [hau, hbv], ?_⟩
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
          rw [ha, hx, hau, show c + u + (1 + w0.getD i.val 0 : ℕ) = c + (u + (1 + w0.getD i.val 0 : ℕ)) by abel, hbv]
          have hw := wrap_shift 1000000 c u v
          omega
        · have hau : (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin) = u :=
            add_left_cancel (by rw [← ha]; exact Fin.ext hs)
          have hbv : u + (1 + w0.getD i.val 0 + w0.getD (finRotate 12 i).val 0 : ℕ) = v := by
            apply add_left_cancel (a := c)
            have ht' : (0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum xs j.val : Pin) +
                (1 + xs.getD j.val 0 + xs.getD (finRotate 12 j).val 0 : ℕ) = c + v := Fin.ext ht
            rw [ha, hx, hy, hau] at ht'
            simpa only [add_assoc] using ht'
          refine ⟨DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit
              ((0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin))
              (((0 - 1 : Pin) + (DiskCovering.N30.Lower.B16.Individual.prefixSum w0 i.val : Pin)) +
                (1 + w0.getD i.val 0 + w0.getD (finRotate 12 i).val 0 : ℕ)) 337280,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
              by simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.rows]⟩),
            congrArg Fin.val hau,
            by dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit]; rw [hau, hbv], ?_⟩
          simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.limit,
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.wrap]
          rw [ha, hx, hy, hau,
            show c + u + (1 + w0.getD i.val 0 + w0.getD (finRotate 12 i).val 0 : ℕ) =
              c + (u + (1 + w0.getD i.val 0 + w0.getD (finRotate 12 i).val 0 : ℕ)) by abel, hbv]
          have hw := wrap_shift 1000000 c u v
          omega
    obtain ⟨e1, he1, hs1, ht1, hw⟩ := hmatch
    have hle := closeFrom_le 2000000 (matrixOfFn (B := 16) fun i j => baseWeight 2000000 edges1 i.val j.val) u v
    rw [matrixOfFn_get] at hle
    have hbe : baseWeight 2000000 edges1 u.val v.val ≤ e1.weight :=
      edgeFold_le_of_mem u.val v.val edges1 (if u.val = v.val then 0 else 2000000) he1 hs1 ht1
    have hc1 : matrixGet 2000000 C1 u v ≤ e1.weight := hle.trans hbe
    change matrixGet 2000000 C1 u v - shiftPot 1000000 c u v ≤ e.weight
    omega

private theorem coarse_shiftEq (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (hnn1 : DiagNonneg 2000000 (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0))) :
    ShiftEq 2000000 1000000 (rotPin w0 g)
      (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0))
      (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) (rotWord w0 g))) := by
  have h12 := coarse_shiftLe w0 hlen hsum g hnn1
  have hnn2 : DiagNonneg 2000000 (run (B := 16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) (rotWord w0 g))) := by
    intro t
    have h := h12 (t - rotPin w0 g) (t - rotPin w0 g)
    rw [shiftPot_self, sub_zero, add_sub_cancel] at h
    exact (hnn1 (t - rotPin w0 g)).trans h
  have h21 := coarse_shiftLe (rotWord w0 g) (rotWord_length w0 g) (rotWord_sum w0 hlen hsum g) (-g) hnn2
  rw [rotWord_rotWord_neg w0 hlen g, rotPin_neg w0 hlen hsum g] at h21
  intro u v
  have hle1 := h12 u v
  have hle2 := h21 (rotPin w0 g + u) (rotPin w0 g + v)
  rw [shiftPot_neg 1000000 (rotPin w0 g) u v, show -rotPin w0 g + (rotPin w0 g + u) = u by abel,
    show -rotPin w0 g + (rotPin w0 g + v) = v by abel] at hle2
  omega

private theorem initial_shiftEq (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (hnn : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.initial 12 0 w0)) :
    ShiftEq matrixTop 1000000000 (rotPin w0 g)
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.initial 12 0 w0)
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.initial 12 0 (rotWord w0 g)) := by
  have hnnCoarse : DiagNonneg 2000000 (run (B := 16) 2000000
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0)) := by
    intro t
    have h1 := hnn t
    have h2 := closeFrom_le matrixTop (matrixOfFn fun i j : Pin =>
      let raw := 1000 * matrixGet 2000000 (run (B := 16) 2000000
        (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k := 12) (0 - 1) w0)) i j
      if j = i + 1 then min raw (69966142 - (if j < i then 1000000000 else 0)) else raw) t t
    rw [matrixOfFn_get] at h2
    have hne : t ≠ t + 1 := (by decide : ∀ x : Pin, x ≠ x + 1) t
    rw [ite_eq_right hne] at h2
    change 0 ≤ matrixGet matrixTop (closeFrom 16 matrixTop _) t t at h1
    omega
  have hc := coarse_shiftEq w0 hlen hsum g hnnCoarse
  apply closeFrom_shiftEq matrixTop 1000000000 (rotPin w0 g) _ hnn
  intro u v
  simp only [matrixOfFn_get]
  have hcu := hc u v
  have hsp : 1000 * shiftPot 1000000 (rotPin w0 g) u v = shiftPot 1000000000 (rotPin w0 g) u v := by
    unfold shiftPot; ring
  have hiff : rotPin w0 g + v = rotPin w0 g + u + 1 ↔ v = u + 1 := by
    constructor
    · intro h; exact add_left_cancel (by simpa only [add_assoc] using h)
    · intro h; rw [h]; abel
  by_cases hv : v = u + 1
  · have hv2 : rotPin w0 g + v = rotPin w0 g + u + 1 := hiff.mpr hv
    rw [ite_eq_left hv, ite_eq_left hv2]
    have hw := wrap_shift 1000000000 (rotPin w0 g) u v
    omega
  · have hv2 : rotPin w0 g + v ≠ rotPin w0 g + u + 1 := fun h => hv (hiff.mp h)
    rw [ite_eq_right hv, ite_eq_right hv2]
    omega

-- Mount & stage equivariance

private def shiftLabel (c : Pin) (g : I) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label 12 →
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label 12
  | .pin a => .pin (c + a)
  | .owner a => .owner (c + a)
  | .shell i => .shell (g + i)
  | .outer a => .outer (c + a)
  | .junction i => .junction (g + i)

private theorem shiftLabel_injective (c : Pin) (g : I) : Function.Injective (shiftLabel c g) := by
  intro x y h
  cases x <;> cases y <;>
    simp only [shiftLabel, reduceCtorEq,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label.pin.injEq,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label.owner.injEq,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label.shell.injEq,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label.outer.injEq,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label.junction.injEq] at h ⊢
  all_goals exact add_left_cancel h

private theorem residue_add (x y : ℤ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (x + y) =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue x +
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue y := by
  apply Fin.ext
  change ((x + y) % 16).toNat = ((x % 16).toNat + (y % 16).toNat) % 16
  omega

private theorem residue_sub (x y : ℤ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (x - y) =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue x -
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue y := by
  apply Fin.ext
  rw [Fin.sub_def]
  change ((x - y) % 16).toNat = (16 - (y % 16).toNat + (x % 16).toNat) % 16
  omega

private theorem residue_natCast (n : ℕ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (n : ℤ) = (n : Pin) := by
  apply Fin.ext
  change ((n : ℤ) % 16).toNat = n % 16
  omega

private theorem residue_shift_add {c : Pin} {x y : ℤ}
    (h : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue x =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue y) (d : ℤ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (x + d) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (y + d) := by
  rw [residue_add, residue_add, h, add_assoc]

private theorem residue_shift_sub {c : Pin} {x y : ℤ}
    (h : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue x =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue y) (d : ℤ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (x - d) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (y - d) := by
  rw [residue_sub, residue_sub, h, add_sub_assoc]

private theorem ends_rotWord (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g : I) (a : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Label 12) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 (rotWord w0 g) (shiftLabel (rotPin w0 g) g a) =
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 w0 a).map (shiftLabel (rotPin w0 g) g) := by
  cases a with
  | pin u =>
    simp [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, shiftLabel, add_assoc]
  | owner _ => rfl
  | shell _ => rfl
  | outer u =>
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, shiftLabel, List.map_cons,
      List.map_nil, zero_add]
    rw [add_assoc, receiver_rotWord w0 hlen hsum g u]
  | junction i =>
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends, shiftLabel, List.map_cons,
      List.map_nil, zero_add]
    have hfr : finRotate 12 (g + i) = g + finRotate 12 i := by
      apply Fin.ext
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Fin.val_add]
      omega
    rw [hfr, prefixSum_rotWord_succ_pin w0 hlen hsum g i]

private theorem locate_start_residue (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (back : Bool) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).start =
    rotPin w0 g + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).start := by
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate, Fin.val_zero, Nat.cast_zero, zero_add]
  cases back
  · simp only [Bool.false_eq_true, ite_false]
    rw [residue_sub, residue_sub, residue_natCast, residue_natCast]
    have hps := prefixSum_rotWord_pin w0 hlen hsum g s
    unfold DiskCovering.N30.Lower.B16.Individual.prefixSum at hps
    rw [hps]; abel
  · simp only [ite_true]
    rw [residue_natCast, residue_natCast]
    exact prefixSum_rotWord_succ_pin w0 hlen hsum g s

private theorem locate_index_residue (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (back : Bool) (t : ℕ) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
      ((DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).index t) =
    rotPin w0 g + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
      ((DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).index t) := by
  have hs := locate_start_residue w0 hlen hsum g s r back
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.index
  have hb1 : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).back = back := rfl
  have hb2 : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).back = back := rfl
  rw [hb1, hb2]
  cases back
  · simp only [Bool.false_eq_true, ite_false]
    exact residue_shift_add hs (t : ℤ)
  · simp only [ite_true]
    exact residue_shift_sub hs (t : ℤ)

private theorem shell_mod12_shift (g s : I) (back : Bool) (off adj : ℤ) :
    (((((if back then ((g + s).val : ℤ) - off else ((g + s).val : ℤ) + off) - adj) % 12).toNat : ℕ) : I) =
    g + (((((if back then (s.val : ℤ) - off else (s.val : ℤ) + off) - adj) % 12).toNat : ℕ) : I) := by
  apply Fin.ext
  have hg := g.isLt
  have hs := s.isLt
  simp only [Fin.val_natCast, Fin.val_add]
  cases back <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem locate_node_shift (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (back : Bool)
    (v : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Node) :
    (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).node v =
      shiftLabel (rotPin w0 g) g
        ((DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).node v) := by
  have hs := locate_start_residue w0 hlen hsum g s r back
  have hidx (t : ℕ) :
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
        (if back then (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).start - t
          else (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).start + t) =
      rotPin w0 g + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
        (if back then (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).start - t
          else (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).start + t) :=
    locate_index_residue w0 hlen hsum g s r back t
  have hsh0 (off : ℤ) :
      ((((if back then ((g + s).val : ℤ) - off else ((g + s).val : ℤ) + off) % 12).toNat : ℕ) : I) =
      g + ((((if back then (s.val : ℤ) - off else (s.val : ℤ) + off) % 12).toNat : ℕ) : I) := by
    simpa only [sub_zero] using shell_mod12_shift g s back off 0
  let a := r.span + 1
  let p := a + r.span
  let c := p + r.word.length
  dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate] at hidx ⊢
  by_cases h1 : v.val < a
  · simp only [a, h1, ite_true, shiftLabel]
    exact congrArg _ (hidx v.val)
  · simp only [a, h1, ite_false]
    by_cases h2 : v.val < p
    · simp only [p, a, h2, ite_true, shiftLabel]
      exact congrArg _ (residue_shift_add (hidx (v.val - a)) _)
    · simp only [p, a, h2, ite_false]
      by_cases h3 : v.val < c
      · simp only [c, p, a, h3, ite_true, shiftLabel]
        exact congrArg _ (hsh0 _)
      · simp only [c, p, a, h3, ite_false]
        by_cases h4 : v.val < c + r.span - 1
        · simp only [c, p, a, h4, ite_true, shiftLabel]
          congr 1
          rw [sub_zero, sub_zero]
          exact residue_shift_add (hidx (v.val - c)) _
        · simp only [c, p, a, h4, ite_false, shiftLabel]
          exact congrArg _ (shell_mod12_shift g s back _ _)

private theorem locate_matches_shift (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16)
    (g s : I) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (back : Bool) :
    (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back).matches 0 (rotWord w0 g) r =
    (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back).matches 0 w0 r := by
  let c := rotPin w0 g
  let m1 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r s back
  let m2 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 (rotWord w0 g) r (g + s) back
  have hlab (j : ℕ) : m2.label j = shiftLabel c g (m1.label j) :=
    locate_node_shift w0 hlen hsum g s r back _
  have hidx (j : ℕ) : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (m2.index j) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (m1.index j) :=
    locate_index_residue w0 hlen hsum g s r back j
  have hpin (j : ℕ) :
      (m2.label j = .pin (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (m2.index j))) ↔
      (m1.label j = .pin (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue (m1.index j))) := by
    rw [hlab j, hidx j]
    change shiftLabel c g (m1.label j) = shiftLabel c g (.pin _) ↔ _
    exact (shiftLabel_injective c g).eq_iff
  have hmem (i j : ℕ) :
      (m2.label j ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 (rotWord w0 g) (m2.label i)) ↔
      (m1.label j ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.ends 0 w0 (m1.label i)) := by
    rw [hlab i, hlab j, ends_rotWord w0 hlen hsum g, List.mem_map]
    constructor
    · rintro ⟨x, hx, heq⟩; rwa [← shiftLabel_injective c g heq]
    · intro hx; exact ⟨_, hx, rfl⟩
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.matches
  congr 1
  · exact decide_eq_decide.mpr (and_congr (hpin 0) (hpin r.span))
  · congr 1
    funext ch
    cases ch with
    | rod i j _ => exact decide_eq_decide.mpr (or_congr (hmem i j) (hmem j i))
    | tie i j k _ => exact decide_eq_decide.mpr (and_congr (hmem i j) (hmem i k))
    | unit i _ => exact decide_eq_decide.mpr (hpin i)
    | sector i j _ _ => exact decide_eq_decide.mpr (and_congr (hpin i) (and_congr (hpin j) Iff.rfl))

private theorem mount_last_eq (m : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    m.last r = m.first r + (r.span : ℤ) := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.last
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.first
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.index
  cases m.back <;> simp

private theorem mount_wrap_eq (m : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    m.wrap r = (((m.source r).val : ℤ) + (r.span : ℤ)) / 16 := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.wrap
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.source
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.residue
  rw [mount_last_eq m r]
  dsimp only
  omega

private theorem mount_target_eq (m : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    m.target r = m.source r + (r.span : Pin) := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.target
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.source
  rw [mount_last_eq m r, residue_add, residue_natCast]

private def ticksAt (u : Pin) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) : ℤ :=
  ⌈r.lo * 1000000000⌉ - ((((u.val : ℤ) + (r.span : ℤ)) / 16) * 1000000000)

private def ceilAt (u v : Pin) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) (q : Matrix) : ℚ :=
  ((bound q u v : ℤ) : ℚ) / 1000000000 + (((((u.val : ℤ) + (r.span : ℤ)) / 16 : ℤ) : ℚ))

private theorem ticksAt_shift (c u : Pin) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    ticksAt (c + u) r = ticksAt u r - shiftPot 1000000000 c u (u + (r.span : Pin)) := by
  unfold ticksAt shiftPot
  have hwrap : (((c + u).val : ℤ) + (r.span : ℤ)) / 16 =
      (((u.val : ℤ) + (r.span : ℤ)) / 16) +
      (((u + (r.span : Pin)).val + c.val : ℤ) / 16 - ((u.val + c.val : ℤ) / 16)) := by
    have hu := u.isLt
    have hc := c.isLt
    change (((c.val + u.val) % 16 : ℤ) + (r.span : ℤ)) / 16 =
      (((u.val : ℤ) + (r.span : ℤ)) / 16) +
      ((((u.val + r.span % 16) % 16 : ℤ) + (c.val : ℤ)) / 16 - (((u.val : ℤ) + (c.val : ℤ)) / 16))
    omega
  rw [hwrap]
  ring

private theorem ceilAt_shift (c u : Pin) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row)
    {q1 q2 : Matrix} (heq : ShiftEq matrixTop 1000000000 c q1 q2) :
    ceilAt (c + u) (c + (u + (r.span : Pin))) r q2 = ceilAt u (u + (r.span : Pin)) r q1 := by
  unfold ceilAt
  have hb : bound q2 (c + u) (c + (u + (r.span : Pin))) =
      bound q1 u (u + (r.span : Pin)) - shiftPot 1000000000 c u (u + (r.span : Pin)) :=
    heq u (u + (r.span : Pin))
  have hwrap : (((c + u).val : ℤ) + (r.span : ℤ)) / 16 =
      (((u.val : ℤ) + (r.span : ℤ)) / 16) +
      (((u + (r.span : Pin)).val + c.val : ℤ) / 16 - ((u.val + c.val : ℤ) / 16)) := by
    have hu := u.isLt
    have hc := c.isLt
    change (((c.val + u.val) % 16 : ℤ) + (r.span : ℤ)) / 16 =
      (((u.val : ℤ) + (r.span : ℤ)) / 16) +
      ((((u.val + r.span % 16) % 16 : ℤ) + (c.val : ℤ)) / 16 - (((u.val : ℤ) + (c.val : ℤ)) / 16))
    omega
  rw [hb, hwrap]
  unfold shiftPot
  push_cast
  ring

private theorem foldl_update_bound (w : List ℕ) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row)
    (ms : List (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12)) :
    ∀ (q : Matrix) (u v : Pin),
      bound (ms.foldl (fun a m => m.update 0 w r a) q) u v =
      if ∃ m ∈ ms, m.source r = u ∧ m.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m.matches 0 w r = true
      then min (bound q u v) (ticksAt u r)
      else bound q u v := by
  induction ms with
  | nil => intro q u v; simp
  | cons m ms ih =>
    intro q u v
    simp only [List.foldl_cons]
    rw [ih (m.update 0 w r q) u v]
    have hm_ceil : m.ceiling r q = ceilAt (m.source r) (m.target r) r q := by
      unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.ceiling ceilAt
      rw [mount_wrap_eq m r]
    have hm_ticks : m.ticks r = ticksAt (m.source r) r := by
      unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.ticks ticksAt
      rw [mount_wrap_eq m r]
    by_cases huv : m.source r = u ∧ m.target r = v
    · rcases huv with ⟨hsu, htv⟩
      by_cases hfire : ceilAt u v r q ≤ r.hi ∧ m.matches 0 w r = true
      · have hq1 : bound (m.update 0 w r q) u v = min (bound q u v) (ticksAt u r) := by
          unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.update
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.applyArc
          rw [hm_ceil, hm_ticks, hsu, htv, ite_eq_left hfire]
          simp only [bound, matrixOfFn_get, and_self, ite_true]
        rw [hq1]
        have hex : ∃ m' ∈ m :: ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true :=
          ⟨m, List.mem_cons_self, hsu, htv, hfire.1, hfire.2⟩
        rw [ite_eq_left hex]
        split_ifs <;> omega
      · have hq1 : m.update 0 w r q = q := by
          unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.update
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.applyArc
          rw [hm_ceil, hsu, htv, ite_eq_right hfire]
        rw [hq1]
        have hiff : (∃ m' ∈ ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true) ↔
            (∃ m' ∈ m :: ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true) := by
          constructor
          · rintro ⟨m', hm', h⟩; exact ⟨m', List.mem_cons_of_mem _ hm', h⟩
          · rintro ⟨m', hm', h⟩
            rcases List.mem_cons.mp hm' with rfl | hm'
            · exact (hfire h.2.2).elim
            · exact ⟨m', hm', h⟩
        by_cases hex : ∃ m' ∈ ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true
        · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]
    · have hq1 : bound (m.update 0 w r q) u v = bound q u v := by
        unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.update
          DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.applyArc
        split_ifs
        · simp only [bound, matrixOfFn_get]
          have hne : ¬(u = m.source r ∧ v = m.target r) := fun ⟨a, b⟩ => huv ⟨a.symm, b.symm⟩
          rw [ite_eq_right hne]
        · rfl
      have hceil : ceilAt u v r (m.update 0 w r q) = ceilAt u v r q := by
        unfold ceilAt; rw [hq1]
      rw [hq1, hceil]
      have hiff : (∃ m' ∈ ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true) ↔
          (∃ m' ∈ m :: ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true) := by
        constructor
        · rintro ⟨m', hm', h⟩; exact ⟨m', List.mem_cons_of_mem _ hm', h⟩
        · rintro ⟨m', hm', h⟩
          rcases List.mem_cons.mp hm' with rfl | hm'
          · exact (huv ⟨h.1, h.2.1⟩).elim
          · exact ⟨m', hm', h⟩
      by_cases hex : ∃ m' ∈ ms, m'.source r = u ∧ m'.target r = v ∧ ceilAt u v r q ≤ r.hi ∧ m'.matches 0 w r = true
      · rw [ite_eq_left hex, ite_eq_left (hiff.mp hex)]
      · rw [ite_eq_right hex, ite_eq_right (fun h => hex (hiff.mpr h))]

private theorem foldl_update_le (w : List ℕ) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row)
    (ms : List (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12)) (q : Matrix) :
    LeMat matrixTop (ms.foldl (fun a m => m.update 0 w r a) q) q := by
  intro u v
  change bound (ms.foldl (fun a m => m.update 0 w r a) q) u v ≤ bound q u v
  rw [foldl_update_bound]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private theorem stage_le (w : List ℕ) (q : Matrix) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    LeMat matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w q r) q := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage
  dsimp only
  split_ifs
  · intro _ _; exact le_rfl
  · intro u v
    exact (closeFrom_le matrixTop _ u v).trans (foldl_update_le w r _ q u v)

private theorem foldl_stage_le (w : List ℕ) (rs : List DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    ∀ q, LeMat matrixTop (rs.foldl (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w) q) q := by
  induction rs with
  | nil => intro q _ _; exact le_rfl
  | cons r rs ih =>
    intro q u v
    exact (ih _ u v).trans (stage_le w q r u v)

private theorem agrees_rotWord (w0 : List ℕ) (g i : I) (back : Bool)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    ((List.range r.word.length).all fun j =>
      let t := (if back then (g + i) - (j : I) else (g + i) + (j : I)).val
      (rotWord w0 g).getD t 0 == r.word.getD j 0) =
    ((List.range r.word.length).all fun j =>
      let t := (if back then i - (j : I) else i + (j : I)).val
      w0.getD t 0 == r.word.getD j 0) := by
  congr 1
  funext j
  cases back
  · simp only [Bool.false_eq_true, ite_false]
    rw [show g + i + (j : I) = g + (i + (j : I)) by abel, rotWord_getD]
  · simp only [ite_true]
    rw [show g + i - (j : I) = g + (i - (j : I)) by abel, rotWord_getD]

private theorem mem_scope_iff (w : List ℕ) (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row)
    (m : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount 12) :
    m ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 w r ↔
    ∃ (i : I) (back : Bool),
      ((List.range r.word.length).all fun j =>
        let t := (if back then i - (j : I) else i + (j : I)).val
        w.getD t 0 == r.word.getD j 0) = true ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w r i back = m := by
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, back, _, h⟩
    by_cases hag : ((List.range r.word.length).all fun j =>
        let t := (if back then i - (j : I) else i + (j : I)).val
        w.getD t 0 == r.word.getD j 0) = true
    · rw [ite_eq_left hag] at h
      exact ⟨i, back, hag, Option.some.inj h⟩
    · rw [ite_eq_right hag] at h
      cases h
  · rintro ⟨i, back, hag, rfl⟩
    refine ⟨i, back, by cases back <;> simp, ?_⟩
    simp only [hag, ite_true]

private theorem stage_shiftEq (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (r : DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) {q1 q2 : Matrix}
    (heq : ShiftEq matrixTop 1000000000 (rotPin w0 g) q1 q2)
    (hnn : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w0 q1 r)) :
    ShiftEq matrixTop 1000000000 (rotPin w0 g)
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w0 q1 r)
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 (rotWord w0 g) q2 r) := by
  let c := rotPin w0 g
  let xs := rotWord w0 g
  have hneg : DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.negative q2 =
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.negative q1 := by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.negative
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t - c, ?_⟩
      have h := heq (t - c) (t - c)
      rw [shiftPot_self, sub_zero, add_sub_cancel] at h
      unfold bound at ht ⊢
      omega
    · rintro ⟨t, ht⟩
      refine ⟨c + t, ?_⟩
      have h := heq t t
      rw [shiftPot_self, sub_zero] at h
      unfold bound at ht ⊢
      dsimp only [c] at h ⊢
      omega
  have hempty : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 xs r).isEmpty =
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 w0 r).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h m hm
      obtain ⟨i, back, hag, rfl⟩ := (mem_scope_iff w0 r m).mp hm
      exact h _ ((mem_scope_iff xs r _).mpr ⟨g + i, back, by rw [agrees_rotWord]; exact hag, rfl⟩)
    · intro h m hm
      obtain ⟨j, back, hag, rfl⟩ := (mem_scope_iff xs r m).mp hm
      have hag1 : ((List.range r.word.length).all fun k =>
          let t := (if back then (j - g) - (k : I) else (j - g) + (k : I)).val
          w0.getD t 0 == r.word.getD k 0) = true := by
        rw [← agrees_rotWord w0 g (j - g) back r]
        simpa only [add_sub_cancel] using hag
      exact h _ ((mem_scope_iff w0 r _).mpr ⟨j - g, back, hag1, rfl⟩)
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage at hnn ⊢
  dsimp only at hnn ⊢
  rw [hneg, hempty]
  by_cases hskip : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.negative q1 ||
      (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 w0 r).isEmpty) = true
  · rw [ite_eq_left hskip, ite_eq_left hskip]
    exact heq
  · rw [ite_eq_right hskip] at hnn
    rw [ite_eq_right hskip, ite_eq_right hskip]
    apply closeFrom_shiftEq matrixTop 1000000000 c _ hnn
    intro u v
    change bound _ (c + u) (c + v) = bound _ u v - shiftPot 1000000000 c u v
    rw [foldl_update_bound, foldl_update_bound]
    have hiff :
        (∃ m ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 xs r,
          m.source r = c + u ∧ m.target r = c + v ∧ ceilAt (c + u) (c + v) r q2 ≤ r.hi ∧ m.matches 0 xs r = true) ↔
        (∃ m ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 w0 r,
          m.source r = u ∧ m.target r = v ∧ ceilAt u v r q1 ≤ r.hi ∧ m.matches 0 w0 r = true) := by
      constructor
      · rintro ⟨m2, hm2, hsu2, htv2, hceil2, hmat2⟩
        obtain ⟨j, back, hag2, rfl⟩ := (mem_scope_iff xs r m2).mp hm2
        let i : I := j - g
        have hgi : g + i = j := by dsimp [i]; abel
        rw [← hgi] at hag2 hsu2 htv2 hmat2
        have hag1 : ((List.range r.word.length).all fun k =>
            let t := (if back then i - (k : I) else i + (k : I)).val
            w0.getD t 0 == r.word.getD k 0) = true := by
          rw [← agrees_rotWord w0 g i back r]; exact hag2
        let m1 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 w0 r i back
        have hsrc : (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 xs r (g + i) back).source r =
            c + m1.source r := by
          unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.source
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.first
          cases back
          · exact locate_index_residue w0 hlen hsum g i r false 0
          · exact locate_index_residue w0 hlen hsum g i r true r.span
        have hsu1 : m1.source r = u := add_left_cancel (hsrc.symm.trans hsu2)
        have htv1 : m1.target r = v := by
          have h1 := mount_target_eq m1 r
          have h2 := mount_target_eq (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 xs r (g + i) back) r
          rw [hsu2] at h2
          have hv : v = u + (r.span : Pin) := add_left_cancel (by rw [← htv2, h2]; abel)
          rw [h1, hsu1, hv]
        have hv_eq : v = u + (r.span : Pin) := by rw [← htv1, mount_target_eq, hsu1]
        have hceil1 : ceilAt u v r q1 ≤ r.hi := by
          rw [hv_eq] at hceil2 ⊢
          rwa [ceilAt_shift c u r heq] at hceil2
        have hmat1 : m1.matches 0 w0 r = true := by
          rwa [← locate_matches_shift w0 hlen hsum g i r back]
        exact ⟨m1, (mem_scope_iff w0 r m1).mpr ⟨i, back, hag1, rfl⟩, hsu1, htv1, hceil1, hmat1⟩
      · rintro ⟨m1, hm1, hsu1, htv1, hceil1, hmat1⟩
        obtain ⟨i, back, hag1, rfl⟩ := (mem_scope_iff w0 r m1).mp hm1
        let m2 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.locate (k := 12) 0 xs r (g + i) back
        have hag2 : ((List.range r.word.length).all fun k =>
            let t := (if back then (g + i) - (k : I) else (g + i) + (k : I)).val
            xs.getD t 0 == r.word.getD k 0) = true := by
          rw [agrees_rotWord w0 g i back r]; exact hag1
        have hsrc : m2.source r = c + u := by
          rw [← hsu1]
          unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.source
            DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.Mount.first
          cases back
          · exact locate_index_residue w0 hlen hsum g i r false 0
          · exact locate_index_residue w0 hlen hsum g i r true r.span
        have hv_eq : v = u + (r.span : Pin) := by rw [← htv1, mount_target_eq, hsu1]
        have htgt : m2.target r = c + v := by
          rw [mount_target_eq, hsrc, hv_eq]; abel
        have hceil2 : ceilAt (c + u) (c + v) r q2 ≤ r.hi := by
          rw [hv_eq] at hceil1 ⊢
          rwa [ceilAt_shift c u r heq]
        have hmat2 : m2.matches 0 xs r = true := by
          rw [locate_matches_shift w0 hlen hsum g i r back]; exact hmat1
        exact ⟨m2, (mem_scope_iff xs r m2).mpr ⟨g + i, back, hag2, rfl⟩, hsrc, htgt, hceil2, hmat2⟩
    by_cases hex : ∃ m ∈ DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.scope (k := 12) 0 w0 r,
        m.source r = u ∧ m.target r = v ∧ ceilAt u v r q1 ≤ r.hi ∧ m.matches 0 w0 r = true
    · rw [ite_eq_left (hiff.mpr hex), ite_eq_left hex]
      obtain ⟨m1, _, hsu1, htv1, _, _⟩ := hex
      have hv_eq : v = u + (r.span : Pin) := by rw [← htv1, mount_target_eq, hsu1]
      have hb := heq u v
      have ht := ticksAt_shift c u r
      rw [← hv_eq] at ht
      change min (bound q2 (c + u) (c + v)) (ticksAt (c + u) r) =
        min (bound q1 u v) (ticksAt u r) - shiftPot 1000000000 c u v
      change bound q2 (c + u) (c + v) = bound q1 u v - shiftPot 1000000000 c u v at hb
      omega
    · rw [ite_eq_right (fun h => hex (hiff.mp h)), ite_eq_right hex]
      exact heq u v

private theorem foldl_stage_shiftEq (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (rs : List DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.Row) :
    ∀ {q1 q2 : Matrix},
      ShiftEq matrixTop 1000000000 (rotPin w0 g) q1 q2 →
      DiagNonneg matrixTop (rs.foldl (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w0) q1) →
      ShiftEq matrixTop 1000000000 (rotPin w0 g)
        (rs.foldl (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w0) q1)
        (rs.foldl (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 (rotWord w0 g)) q2) := by
  induction rs with
  | nil => intro _ _ heq _; exact heq
  | cons r rs ih =>
    intro q1 q2 heq hnn
    have hnn1 : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.stage (k := 12) 0 w0 q1 r) :=
      fun t => (hnn t).trans (foldl_stage_le w0 rs _ t t)
    exact ih (stage_shiftEq w0 hlen hsum g r heq hnn1) hnn

theorem close_shift_eq (w0 : List ℕ) (hlen : w0.length = 12) (hsum : w0.sum = 16) (g : I)
    (hnn : diagNonneg (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0) = true) :
    let xs := List.ofFn (fun i : I => w0.getD (i - g).val 0)
    let c : Pin := ((w0.drop (12 - g.val)).sum : Pin)
    let q1 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0
    let q2 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 xs
    (∀ u v : Pin,
      bound q2 (c + u) (c + v) =
      bound q1 u v - 1000000000 * (((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16))) ∧
    (∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 t) ∧
    (∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 t) := by
  have hnn_fin : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0) := by
    intro t
    exact of_decide_eq_true (List.all_eq_true.mp hnn t (List.mem_finRange t))
  have hnn_fan : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.close (k := 12) 0 w0) :=
    fun t => (hnn_fin t).trans (foldl_stage_le w0 DiskCovering.N30.Lower.B17.Base16.B16.ExtraFanPrices.rows _ t t)
  have hnn_init : DiagNonneg matrixTop (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.initial 12 0 w0) :=
    fun t => (hnn_fan t).trans (foldl_stage_le w0 DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book _ t t)
  have hinit := initial_shiftEq w0 hlen hsum g hnn_init
  have hfan := foldl_stage_shiftEq w0 hlen hsum g DiskCovering.N30.Lower.B17.Base16.B18.CappedArc.book hinit hnn_fan
  have hextra := foldl_stage_shiftEq w0 hlen hsum g DiskCovering.N30.Lower.B17.Base16.B16.ExtraFanPrices.rows hfan hnn_fin
  refine ⟨hextra, ?_, ?_⟩
  · intro t
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left
    change (0 : Pin) - 1 + (DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + t).val : Pin) = _
    rw [prefixSum_rotWord_pin w0 hlen hsum g t]
    unfold rotPin
    abel
  · intro t
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left
    change (0 : Pin) - 1 + (DiskCovering.N30.Lower.B16.Individual.prefixSum (rotWord w0 g) (g + t).val : Pin) +
      1 + ((rotWord w0 g).getD (g + t).val 0 : Pin) = _
    rw [prefixSum_rotWord_pin w0 hlen hsum g t, rotWord_getD]
    unfold rotPin
    abel

theorem permitAt_shift_eq {w0 xs : List ℕ} {q1 q2 : Matrix} {c : Pin} {g : I}
    (hq : ∀ u v : Pin,
      bound q2 (c + u) (c + v) =
      bound q1 u v - 1000000000 * (((v.val + c.val : ℤ) / 16) - ((u.val + c.val : ℤ) / 16)))
    (hl : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 t)
    (hr : ∀ t : I,
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 xs (g + t) =
      c + DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 t)
    (i j : I) :
    permitAt 0 xs q2 (g + i) (g + j) = permitAt 0 w0 q1 i j := by
  unfold permitAt
  dsimp only
  rw [hl i, hr j, DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.steps_shift]
  set a := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.left 0 w0 i
  set z := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.right 0 w0 j
  by_cases hs : DiskCovering.N30.Lower.Classification.PinRodWindow.steps a z ≤ 9
  · simp only [hs, ite_true]
    apply decide_eq_decide.mpr
    have hb := hq z a
    have hw := wrap_shift 1000000000 c a z
    unfold shiftPot at hw
    rw [hb]
    omega
  · simp only [hs, ite_false]

theorem word0_sum : ∀ (l : L) (b : Bool),
    (List.ofFn (fun i : I => canonical l (inverse 0 b i))).sum = 16 := by native_decide

theorem word_rot_eq (l : L) (g : I) (b : Bool) :
    List.ofFn (fun i : I => canonical l (inverse g b i)) =
    List.ofFn (fun i : I => (List.ofFn (fun t : I => canonical l (inverse 0 b t))).getD (i - g).val 0) := by
  apply congrArg List.ofFn
  funext i
  have hlt : (i - g).val < (List.ofFn (fun t : I => canonical l (inverse 0 b t))).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn]
  congr 1
  cases b <;> simp [inverse]

theorem turn_eq_add (g : I) (b : Bool) (t : I) : turn g b t = g + turn 0 b t := by
  cases b <;> simp [turn]

private def checkedBase (l : L) (b : Bool) : Bool :=
  let es := edges l
  if es.isEmpty then true else
  let w0 := List.ofFn (fun i : I => canonical l (inverse 0 b i))
  let q0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0
  if diagNonneg q0 then
    let y0 := turn 0 b
    es.all fun e => !(permitAt 0 w0 q0 (y0 (first e)) (y0 (last e)) && permitAt 0 w0 q0 (y0 (last e)) (y0 (first e)))
  else
    (List.finRange 12).all fun g => checked l g b

set_option maxRecDepth 100000 in
private theorem all_checked_base : ∀ (l : L) (b : Bool), checkedBase l b = true := by native_decide

theorem all_checked : ∀(l:L)(g:I)(b:Bool),checked l g b=true := by
  intro l g b
  have hbase := all_checked_base l b
  unfold checkedBase at hbase
  dsimp only at hbase
  by_cases hempty : (edges l).isEmpty = true
  · unfold checked; dsimp only; rw [ite_eq_left hempty]
  · rw [ite_eq_right hempty] at hbase
    set w0 := List.ofFn (fun i : I => canonical l (inverse 0 b i))
    set q0 := DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.close (k := 12) 0 w0
    by_cases hnn : diagNonneg q0 = true
    · rw [ite_eq_left hnn] at hbase
      have ⟨hq, hl, hr⟩ := close_shift_eq w0 (by simp [w0]) (word0_sum l b) g hnn
      unfold checked
      dsimp only
      rw [ite_eq_right hempty]
      rw [word_rot_eq l g b]
      apply List.all_eq_true.mpr
      intro e he
      have h0 := List.all_eq_true.mp hbase e he
      rw [turn_eq_add g b (first e), turn_eq_add g b (last e),
        permitAt_shift_eq hq hl hr (turn 0 b (first e)) (turn 0 b (last e)),
        permitAt_shift_eq hq hl hr (turn 0 b (last e)) (turn 0 b (first e))]
      exact h0
    · rw [ite_eq_right hnn] at hbase
      exact List.all_eq_true.mp hbase g (List.mem_finRange g)

theorem aligned : ∀u:U,canonical (leader u)=fun t:I=>live u (turn (shift u) (flip u) t):=by native_decide

theorem forbidden (l:L) (e:ℕ) (he:e∈edges l):¬Allowed (canonical l) (first e) (last e):=by
  rintro ⟨g,b,h⟩
  obtain ⟨ab,ba⟩:=h
  have hne : (edges l).isEmpty = false := by cases h : edges l <;> simp_all
  have hchk := all_checked l g b
  simp only [checked, hne, Bool.false_eq_true, ↓reduceIte] at hchk
  have tested:=List.all_eq_true.mp hchk e he
  unfold DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.permit at ab ba
  simp at ab ba
  simp [ab,ba] at tested

def Clear (m:Fin 814) (u:U):Prop:=
  ∀e∈edges (leader u),∀f∈original m,shell (turn (shift u) (flip u) (first e))∈f →
    shell (turn (shift u) (flip u) (last e))∉f

theorem clear (m:Fin 814) (u:U) (actual:DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.Rule (original m) shell (live u)):Clear m u:=by
  intro e he f hf a b
  have yes:=actual (shift u) (flip u) (first e) (last e) f hf a b
  rw [←aligned u] at yes
  exact forbidden _ e he yes

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle
end
