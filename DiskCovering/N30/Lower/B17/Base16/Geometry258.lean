module

public import DiskCovering.N30.Lower.B17.Base16.Geometry125
meta import DiskCovering.N30.Lower.B17.Base16.Geometry125
public import DiskCovering.N30.Lower.B17.Base16.Geometry254
meta import DiskCovering.N30.Lower.B17.Base16.Geometry254
public import DiskCovering.N30.Lower.B17.Base16.Geometry255
meta import DiskCovering.N30.Lower.B17.Base16.Geometry255
public import DiskCovering.N30.Lower.B17.Base16.Geometry256
meta import DiskCovering.N30.Lower.B17.Base16.Geometry256
public import DiskCovering.N30.Lower.B17.Base16.Geometry257
meta import DiskCovering.N30.Lower.B17.Base16.Geometry257
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage (U live)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (Z shell original widthOf shellArc)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches (ordered)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers (fullValence)
open DiskCovering.N30.Lower.B16.Individual
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch (Has holds contains)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage (row listed)
open scoped BigOperators
abbrev K:=Fin 814
abbrev Q:=Fin DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.size

def targets:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.targets.decode.getD #[]
def rates:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.rates.decode.getD #[]
def tariffs:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.tariffs.decode.getD #[]
def pairs:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.pairs.decode.getD #[]
def witnesses:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.witnesses.decode.getD #[]
def residue:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.remainder.decode.getD #[]
def target (q:Q):=(targets[q.val]?.getD 0).toNat
def word (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 (target q))
def rate (q:Q):=(rates[q.val]?.getD 0).toNat
def tariff (q:Q):=(tariffs[q.val]?.getD 0).toNat
def pair (m:K) (q:Q):=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.size*m.val+q.val
def lookup (m:K) (q:Q):=if DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.dense then (witnesses[pair m q]?.getD 0).toNat
  else DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search pairs witnesses (pair m q) 24 0 pairs.size
def Open (m:K) (q:Q):Prop:=contains residue (pair m q) 24 0 residue.size=true
instance (m:K) (q:Q):Decidable (Open m q):=by unfold Open;infer_instance

def Aligned (q:Q):Prop:=Has (row (tariff q/24)) fun p=>
  p.k=12 ∧ p.debit*p.corePrice≤rate q*(p.ownerPrice+p.corePrice) ∧
    digits 12 p.code=ordered (word q) (Fin.ofNat 12 (tariff q/2%12)) (decide (tariff q%2=1))
instance (q:Q):Decidable (Aligned q):=by unfold Aligned;infer_instance

private def newRingsArr := DiskCovering.N30.Lower.B17.Base16.B16.TwelveNewRings.rows.toArray
private def jointRingsArr := DiskCovering.N30.Lower.B17.Base16.B16.TwelveJointRings.rows.toArray

private def rowFast (index:ℕ):Option Row:=
  if h:index<6513 then some (entry ⟨index,h⟩) else if (index-6513)%2=0 then
    newRingsArr[(index-6513)/2]? else jointRingsArr[(index-6513)/2]?

private theorem rowFast_eq (index:ℕ) : rowFast index = row index := by
  unfold rowFast row newRingsArr jointRingsArr
  split
  · rfl
  · split <;> exact List.getElem?_toArray

private theorem targets_lt : ∀ q : Q, target q < 4 ^ 12 := by native_decide

private def rot1Code (k : ℕ) : ℕ := ((k % 4 ^ 11) * 4) + (k / 4 ^ 11)

private def revDigits : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, k, acc => revDigits n (k / 4) (acc * 4 + k % 4)

private def ref0Code (k : ℕ) : ℕ := (k / 4 ^ 11) * 4 ^ 11 + revDigits 11 (k % 4 ^ 11) 0

private def ordCode12 (k : ℕ) (g : I) (b : Bool) : ℕ :=
  let r := rot1Code^[g.val] k
  if b then ref0Code r else r

private theorem rot1Code_lt {k : ℕ} (hk : k < 4 ^ 12) : rot1Code k < 4 ^ 12 := by
  unfold rot1Code
  have h1 : k % 4 ^ 11 < 4 ^ 11 := Nat.mod_lt _ (by decide)
  have h2 : k / 4 ^ 11 < 4 := by omega
  omega

private theorem ofDigits_div_mod (r : List ℕ) (hlt : ∀ d ∈ r, d < 4) :
    ∀ m (hm : m < r.length), Nat.ofDigits 4 r / 4 ^ m % 4 = r[m] := by
  induction r with
  | nil => intro m hm; simp at hm
  | cons d rs ih =>
    have hd : d < 4 := hlt d List.mem_cons_self
    have hrs : ∀ x ∈ rs, x < 4 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    intro m hm
    cases m with
    | zero =>
      simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getElem_cons_zero]
      omega
    | succ m =>
      simp only [Nat.ofDigits_cons, List.getElem_cons_succ]
      have hdiv : (d + 4 * Nat.ofDigits 4 rs) / 4 ^ (m + 1) = Nat.ofDigits 4 rs / 4 ^ m := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [hdiv]
      exact ih hrs m (by simpa using hm)

private theorem digits_ofDigits_reverse (k : ℕ) (l : List ℕ) (hlen : l.length = k)
    (hlt : ∀ d ∈ l, d < 4) : digits k (Nat.ofDigits 4 l.reverse) = l := by
  apply List.ext_getElem (by simp [digits, hlen])
  intro j hj _
  have hjk : j < k := by simpa [digits] using hj
  simp only [digits, List.getElem_map, List.getElem_range]
  have hlt' : ∀ d ∈ l.reverse, d < 4 := fun d hd => hlt d (List.mem_reverse.mp hd)
  have hm : k - 1 - j < l.reverse.length := by rw [List.length_reverse, hlen]; omega
  rw [ofDigits_div_mod l.reverse hlt' (k - 1 - j) hm, List.getElem_reverse]
  congr 1; omega

private theorem digits_succ_eq (k code : ℕ) :
    digits (k + 1) code = digits k (code / 4) ++ [code % 4] := by
  apply List.ext_getElem (by simp [digits])
  intro j hj _
  have hjk : j < k + 1 := by simpa [digits] using hj
  simp only [digits, List.getElem_map, List.getElem_range]
  by_cases h : j < k
  · rw [List.getElem_append_left (by simp [h])]
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.div_div_eq_div_mul]
    have heq : 4 * 4 ^ (k - 1 - j) = 4 ^ (k + 1 - 1 - j) := by
      rw [← pow_succ']; congr 1; omega
    rw [heq]
  · have hjeq : j = k := by omega
    subst hjeq
    rw [List.getElem_append_right (by simp)]
    simp

private theorem ofDigits_reverse_digits (k code : ℕ) (hlt : code < 4 ^ k) :
    Nat.ofDigits 4 (digits k code).reverse = code := by
  induction k generalizing code with
  | zero => simp only [pow_zero] at hlt; simp [digits]; omega
  | succ k ih =>
    rw [digits_succ_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
    have hdiv : code / 4 < 4 ^ k := by rw [pow_succ] at hlt; omega
    rw [ih (code / 4) hdiv]; omega

private theorem ofDigits_append_singleton (l : List ℕ) (d : ℕ) :
    Nat.ofDigits 4 (l ++ [d]) = Nat.ofDigits 4 l + d * 4 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ']; ring

private theorem revDigits_eq (n k acc : ℕ) :
    revDigits n k acc = acc * 4 ^ n + Nat.ofDigits 4 (digits n k) := by
  induction n generalizing k acc with
  | zero => simp [revDigits, digits]
  | succ n ih =>
    rw [revDigits, ih, digits_succ_eq, ofDigits_append_singleton]
    have hlen : (digits n (k / 4)).length = n := by simp [digits]
    rw [hlen, pow_succ']; ring

private theorem digits_12_split (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 k = (k / 4 ^ 11) :: digits 11 (k % 4 ^ 11) := by
  apply List.ext_getElem (by simp [digits])
  intro j hj _
  have hj12 : j < 12 := by simpa [digits] using hj
  cases j with
  | zero =>
    simp only [digits, List.getElem_map, List.getElem_range, List.getElem_cons_zero]
    exact Nat.mod_eq_of_lt (by omega)
  | succ j =>
    simp only [digits, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    have hpow : 4 ^ (11 - (j + 1)) = 4 ^ (10 - j) := by congr 1; omega
    rw [hpow]
    have h11 : 4 ^ 11 = 4 ^ (10 - j) * (4 * 4 ^ j) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hq : k = k % 4 ^ 11 + 4 ^ (10 - j) * (4 * (4 ^ j * (k / 4 ^ 11))) := by
      calc k = k % 4 ^ 11 + 4 ^ 11 * (k / 4 ^ 11) := (Nat.mod_add_div k (4 ^ 11)).symm
        _ = k % 4 ^ 11 + (4 ^ (10 - j) * (4 * 4 ^ j)) * (k / 4 ^ 11) := by rw [h11]
        _ = k % 4 ^ 11 + 4 ^ (10 - j) * (4 * (4 ^ j * (k / 4 ^ 11))) := by ring
    have hdiv : k / 4 ^ (10 - j) = (k % 4 ^ 11) / 4 ^ (10 - j) + 4 * (4 ^ j * (k / 4 ^ 11)) := by
      conv_lhs => rw [hq]
      exact Nat.add_mul_div_left _ _ (by positivity)
    rw [hdiv, Nat.add_mul_mod_self_left]

private theorem digits_rot1Code (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 (rot1Code k) = ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) 1 false := by
  have hord : ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) 1 false =
      digits 11 (k % 4 ^ 11) ++ [k / 4 ^ 11] := by
    apply List.ext_getElem (by simp [ordered, digits])
    intro j hj _
    have hj12 : j < 12 := by simpa [ordered] using hj
    simp only [ordered, List.getElem_ofFn]
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit,
      List.getD_eq_getElem _ _ (by simp [digits])]
    have hsh : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove 1 false ⟨j, hj12⟩).val = (1 + j) % 12 := by
      simp [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove, Fin.val_add]
    simp only [hsh, digits_12_split k hk]
    by_cases h : j < 11
    · have hmod : (1 + j) % 12 = j + 1 := by omega
      have hlen11 : j < (digits 11 (k % 4 ^ 11)).length := by simp [digits, h]
      simp only [hmod, List.getElem_cons_succ, List.getElem_append_left hlen11]
    · have hjeq : j = 11 := by omega
      subst hjeq
      have hmod : (1 + 11) % 12 = 0 := rfl
      have hlen11 : (digits 11 (k % 4 ^ 11)).length = 11 := by simp [digits]
      simp only [hmod, List.getElem_cons_zero, List.getElem_append_right (le_of_eq hlen11), hlen11,
        Nat.sub_self, List.getElem_cons_zero]
  rw [hord]
  have hcode : Nat.ofDigits 4 (digits 11 (k % 4 ^ 11) ++ [k / 4 ^ 11]).reverse = rot1Code k := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons,
      ofDigits_reverse_digits 11 (k % 4 ^ 11) (Nat.mod_lt _ (by decide))]
    unfold rot1Code; ring
  rw [← hcode]
  apply digits_ofDigits_reverse 12 _ (by simp [digits])
  intro d hd
  rcases List.mem_append.mp hd with h1 | h2
  · simp only [digits, List.mem_map, List.mem_range] at h1
    obtain ⟨_, _, rfl⟩ := h1; exact Nat.mod_lt _ (by decide)
  · simp only [List.mem_singleton] at h2; subst h2; omega

private theorem digits_ref0Code (k : ℕ) (hk : k < 4 ^ 12) :
    digits 12 (ref0Code k) = ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) 0 true := by
  have hord : ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) 0 true =
      (k / 4 ^ 11) :: (digits 11 (k % 4 ^ 11)).reverse := by
    apply List.ext_getElem (by simp [ordered, digits])
    intro j hj _
    have hj12 : j < 12 := by simpa [ordered] using hj
    simp only [ordered, List.getElem_ofFn]
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit,
      List.getD_eq_getElem _ _ (by simp [digits])]
    cases j with
    | zero =>
      have hsh : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove 0 true ⟨0, hj12⟩).val = 0 := by
        simp [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove]
      simp only [hsh, digits_12_split k hk, List.getElem_cons_zero]
    | succ j =>
      have hsh : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove 0 true ⟨j + 1, hj12⟩).val = 11 - j := by
        simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove, ite_true, zero_add, Fin.val_neg']
        omega
      have hpos : 11 - j = (10 - j) + 1 := by omega
      simp only [hsh, digits_12_split k hk, hpos, List.getElem_cons_succ, List.getElem_reverse]
      congr 1
  rw [hord]
  have hcode : Nat.ofDigits 4 ((k / 4 ^ 11) :: (digits 11 (k % 4 ^ 11)).reverse).reverse = ref0Code k := by
    rw [List.reverse_cons, List.reverse_reverse, ofDigits_append_singleton]
    have hlen : (digits 11 (k % 4 ^ 11)).length = 11 := by simp [digits]
    rw [hlen]
    have hrev := revDigits_eq 11 (k % 4 ^ 11) 0
    simp only [zero_mul, zero_add] at hrev
    unfold ref0Code; rw [hrev]; ring
  rw [← hcode]
  apply digits_ofDigits_reverse 12 _ (by simp [digits])
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h2
  · omega
  · have h2' := List.mem_reverse.mp h2
    simp only [digits, List.mem_map, List.mem_range] at h2'
    obtain ⟨_, _, rfl⟩ := h2'; exact Nat.mod_lt _ (by decide)

private theorem digits_ordCode12 (k : ℕ) (hk : k < 4 ^ 12) (g : I) (b : Bool) :
    digits 12 (ordCode12 k g b) = ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) g b := by
  have hrot : ∀ n : ℕ, rot1Code^[n] k < 4 ^ 12 ∧
      digits 12 (rot1Code^[n] k) = ordered (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit (digits 12 k)) (Fin.ofNat 12 n) false := by
    intro n
    induction n with
    | zero =>
      refine ⟨hk, ?_⟩
      apply List.ext_getElem (by simp [digits, ordered])
      intro j hj _
      have hj12 : j < 12 := by simpa [digits] using hj
      simp only [ordered, List.getElem_ofFn]
      rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit,
        List.getD_eq_getElem _ _ (by simp [digits])]
      have hsh : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove (Fin.ofNat 12 0) false ⟨j, hj12⟩).val = j := by
        simp [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove, Fin.ofNat_eq_cast]
      simp only [hsh]; rfl
    | succ n ih =>
      obtain ⟨hlt, hdig⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨rot1Code_lt hlt, ?_⟩
      rw [digits_rot1Code _ hlt, hdig]
      apply List.ext_getElem (by simp [ordered])
      intro j hj _
      have hj12 : j < 12 := by simpa [ordered] using hj
      simp only [ordered, List.getElem_ofFn, DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      congr 1
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove, Bool.false_eq_true, ite_false, Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast]
      omega
  obtain ⟨hrlt, hrdig⟩ := hrot g.val
  have hg : Fin.ofNat 12 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
  rw [hg] at hrdig
  cases b
  · simpa [ordCode12] using hrdig
  · simp only [ordCode12, ite_true]
    rw [digits_ref0Code _ hrlt, hrdig]
    apply List.ext_getElem (by simp [ordered])
    intro j hj _
    have hj12 : j < 12 := by simpa [ordered] using hj
    simp only [ordered, List.getElem_ofFn, DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.digit]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    congr 1
    simp [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shellMove]

private def AlignedFast (q:Q):Prop:=Has (rowFast (tariff q/24)) fun p=>
  p.k=12 ∧ p.debit*p.corePrice≤rate q*(p.ownerPrice+p.corePrice) ∧
    p.code=ordCode12 (target q) (Fin.ofNat 12 (tariff q/2%12)) (decide (tariff q%2=1))
private instance (q:Q):Decidable (AlignedFast q):=by unfold AlignedFast;infer_instance

private theorem alignedFast : ∀q:Q,rate q<65535 → AlignedFast q:=by native_decide

theorem aligned : ∀q:Q,rate q<65535 → Aligned q := fun q hq => by
  have h := alignedFast q hq
  unfold AlignedFast at h
  rw [rowFast_eq] at h
  unfold Aligned
  cases hr : row (tariff q / 24) with
  | none => rw [hr] at h; exact h
  | some p =>
    rw [hr] at h
    obtain ⟨hk, hp, hc⟩ := h
    exact ⟨hk, hp, by rw [hc]; exact digits_ordCode12 (target q) (targets_lt q) _ _⟩

def cost (m:K) (d:ℕ):Prop:=d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger.debit m ∨ d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment m
instance (m:K) (d:ℕ):Decidable (cost m d):=by unfold cost;infer_instance
def allowances:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.allowance.decode.getD #[]
def allowance (m:K):=(allowances[m.val]?.getD 0).toNat

theorem supported : ∀m:K,cost m (allowance m):=by native_decide

theorem bounded : ∀m:K,allowance m<65535:=by native_decide

def scalar (m:K) (d:ℕ):Prop:=d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment m
instance (m:K) (d:ℕ):Decidable (scalar m d):=by unfold scalar;infer_instance

def raw (v:ℕ):=v/8/2/24
def turn (v:ℕ):I:=Fin.ofNat 12 (v/8/2/2%12)
def back (v:ℕ):=decide (v/8/2%2=1)
def swap (v:ℕ):=decide (v/8%2=1)
def face (m:K) (t:Fin 14):=Finset.univ.filter (fun z:Z=>
  (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.canonicalFaces[14*m.val+t.val]?.getD 0).toNat.testBit z.val)
theorem in_disk (m:K) (t:Fin 14):face m t∈original m:=Finset.mem_image_of_mem _ (Finset.mem_univ t)

def Low (m:K) (q:Q) (v:ℕ):Prop:=fullValence m (word q) (Fin.ofNat 14 (raw v))<4
def Touch (m:K) (q:Q) (v:ℕ):Prop:=
  let f:=face m (Fin.ofNat 14 (raw v/14/14));let i:Z:=Fin.ofNat 14 (raw v/14%14);let j:Z:=Fin.ofNat 14 (raw v%14)
  i≠j ∧ i∈f ∧ j∈f ∧ fullValence m (word q) i=4 ∧ fullValence m (word q) j=4
def Chord (m:K) (q:Q) (v:ℕ):Prop:=
  let i:=turn v;let b:=back v;let f:=face m (Fin.ofNat 14 (raw v))
  DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell i∈f ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (i+widthOf b)∈f ∧ 5<((shellArc i b).map (word q)).sum
def Cap (m:K) (q:Q) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows[raw v]?) fun p=>
  p.ring.k=12 ∧ scalar m p.ring.debit ∧ digits 12 p.ring.code=ordered (word q) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn v) (back v) false
    ({label p.a,label p.b,label p.c}:Finset Z)∈original m
def Patch (m:K) (q:Q) (v:ℕ) (bank:List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=Has (bank[raw v]?) fun p=>
  p.ring.k=12 ∧ digits 12 p.ring.code=ordered (word q) (turn v) (back v) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn v) (back v) (swap v)) (original m)=true ∧ cost m p.ring.debit
def Cut (m:K) (q:Q) (v:ℕ):Prop:=Has (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows[raw v]?) fun p=>
  p.ring.k=12 ∧ scalar m p.ring.debit ∧ digits 12 p.ring.code=ordered (word q) (turn v) (back v) ∧
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.Prepared m p (turn v) (back v)

def group (v:ℕ):Finset Z:=Finset.univ.filter (fun i:Z=>((v/8-1)%16384).testBit i.val)
def splitRow (v:ℕ):=8*((v/8-1)/16384)
def JointPatch (m:K) (q:Q) (v:ℕ):Prop:=
  let t:=splitRow v
  let z:=group v
  Has (DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows[raw t]?) fun p=>
    p.ring.k=12 ∧ digits 12 p.ring.code=ordered (word q) (turn t) (back t) ∧
    p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn t) (back t) (swap t)) (original m)=true ∧
    (∀i∈z,∀j∈z,i≠j → ∀f∈original m,i∈f → j∉f) ∧
    p.ring.debit*p.ring.corePrice≤(∑i∈z,Individual.MinimumPlacement.siteCredit (fullValence m (word q) i))*p.ring.ownerPrice+allowance m*p.ring.corePrice
instance (m:K) (q:Q) (v:ℕ):Decidable (JointPatch m q v):=by
  unfold JointPatch
  haveI (i j : Z) : Decidable (∀f∈original m,i∈f → j∉f) :=
    decidable_of_iff ((original m).checkAll (fun f => decide (i∈f → j∉f)) = true)
      (by simp only [Finset.checkAll_eq_true, decide_eq_true_eq])
  haveI : DecidablePred (fun p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price=>
      p.ring.k=12 ∧ digits 12 p.ring.code=ordered (word q) (turn (splitRow v)) (back (splitRow v)) ∧
      p.matches (DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn (splitRow v)) (back (splitRow v)) (swap (splitRow v))) (original m)=true ∧
      (∀i∈group v,∀j∈group v,i≠j → ∀f∈original m,i∈f → j∉f) ∧
      p.ring.debit*p.ring.corePrice≤(∑i∈group v,Individual.MinimumPlacement.siteCredit (fullValence m (word q) i))*p.ring.ownerPrice+allowance m*p.ring.corePrice) :=
    fun _ => inferInstance
  infer_instance

def chordFace (v:ℕ):Fin 14:=Fin.ofNat 14 ((v/8-1000000000000)/144)
def chordCode (v:ℕ):=(v/8-1000000000000)%144
def ForbiddenChord (m:K) (q:Q) (v:ℕ):Prop:=
  let u:=q;let e:=chordCode v;let f:=face m (chordFace v)
  let y:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.shift u) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.flip u)
  e∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.edges (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader u) ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.first e))∈f ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.last e))∈f
instance (m:K) (q:Q) (v:ℕ):Decidable (ForbiddenChord m q v):=by unfold ForbiddenChord;infer_instance

def twinCode (v:ℕ):=v/8-2000000000000
def ForbiddenTwin (m:K) (q:Q) (v:ℕ):Prop:=
  let e:=twinCode v
  e∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.edges (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader q) ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.onFace m q (e/144) ∧
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.onFace m q (e%144)
instance (m:K) (q:Q) (v:ℕ):Decidable (ForbiddenTwin m q v):=by unfold ForbiddenTwin;infer_instance

def Marked (m:K) (q:Q) (v:ℕ):Prop:=
  match v%8 with
  | 0=>Low m q v
  | 1=>Touch m q v
  | 2=>Chord m q v
  | 3=>Cap m q v
  | 4=>Patch m q v DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows
  | 5=>Cut m q v
  | 6=>Patch m q v DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows
  | _=>if v/8=0 then Open m q else if 2000000000000≤v/8 then ForbiddenTwin m q v else if 1000000000000≤v/8 then ForbiddenChord m q v else JointPatch m q v

instance (m:K) (q:Q) (v:ℕ):Decidable (Marked m q v):=by
  unfold Marked
  split
  · unfold Low;infer_instance
  · unfold Touch;infer_instance
  · unfold Chord;infer_instance
  · unfold Cap;infer_instance
  · unfold Patch;infer_instance
  · unfold Cut DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.Prepared;infer_instance
  · unfold Patch;infer_instance
  · split
    · infer_instance
    · split
      · infer_instance
      · split <;> infer_instance

def activeTable:=Array.ofFn (fun m:K=>decide (m∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows))
def active (m:K):=activeTable[m.val]'(by simp [activeTable])

theorem active_eq (m:K):active m=decide (m∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows):=by
  simp [active,activeTable]

def Report (m:K) (q:Q):Prop:=active m=false ∨ rate q≤allowance m ∨ Marked m q (lookup m q-1)
instance (m:K) (q:Q):Decidable (Report m q):=by unfold Report;infer_instance

private def singleCapArr := DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.rows.toArray
private def deepPatchArr := DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.rows.toArray
private def cutPatchArr := DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows.toArray
private def truePatchArr := DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatchData.rows.toArray

private def faceMask (m:K) (t:Fin 14):ℕ:=
  (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.canonicalFaces[14*m.val+t.val]?.getD 0).toNat

private def triMask (a b c:Z):ℕ:=
  (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)

private def faceMasksTable:Array (Array ℕ):=
  Array.ofFn (fun m:K=>Array.ofFn (fun t:Fin 14=>faceMask m t))

private def hasFaceMask (m:K) (mask:ℕ):Bool:=
  (faceMasksTable.getD m.val #[]).any (· == mask)

private def hitsMask (m:K) (i j:Z):Bool:=
  (faceMasksTable.getD m.val #[]).any (fun fm => fm.testBit i.val && fm.testBit j.val)

private def disjointMask (m:K) (i j:Z):Bool:=
  (faceMasksTable.getD m.val #[]).all (fun fm => !(fm.testBit i.val && fm.testBit j.val))

private def incMask (m:K) (z:Z):ℕ:=
  ((List.finRange 14).filter fun t => (faceMask m t).testBit z.val).length

private theorem faceMasks_ok :
    ∀ m : K, ((List.finRange 14).map (faceMask m)).Nodup ∧ ∀ t : Fin 14, faceMask m t < 2 ^ 14 := by
  native_decide

private theorem mem_face_iff (m:K) (t:Fin 14) (z:Z) :
    z ∈ face m t ↔ (faceMask m t).testBit z.val = true := by
  simp [face, faceMask]

private theorem face_inj (m:K) : Function.Injective (face m) := by
  intro t₁ t₂ h
  have hmask : faceMask m t₁ = faceMask m t₂ := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 14
    · have hm : (⟨i, hi⟩ : Z) ∈ face m t₁ ↔ (⟨i, hi⟩ : Z) ∈ face m t₂ := by rw [h]
      rw [mem_face_iff, mem_face_iff] at hm
      exact Bool.eq_iff_iff.mpr hm
    · have hlt_tb : ∀ n k, n < 2 ^ k → n.testBit k = false := fun n k hlt => by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      have h1 := (faceMasks_ok m).2 t₁
      have h2 := (faceMasks_ok m).2 t₂
      rw [hlt_tb _ _ (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))),
          hlt_tb _ _ (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hnd := (faceMasks_ok m).1
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 14)] at hnd
  exact hnd t₁ (List.mem_finRange t₁) t₂ (List.mem_finRange t₂) hmask

private theorem incMask_eq (m:K) (z:Z) :
    incMask m z = ((original m).filter fun f=>z∈f).card := by
  unfold incMask
  have horig : original m = Finset.univ.image (face m) := rfl
  rw [horig, Finset.filter_image, Finset.card_image_of_injective _ (face_inj m)]
  have hset : Finset.univ.filter (fun t : Fin 14 => z ∈ face m t) =
      ((List.finRange 14).filter fun t => (faceMask m t).testBit z.val).toFinset := by
    ext t; simp [mem_face_iff]
  rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 14).filter _)]

private def scalarCapTable:Array ℕ:=Array.ofFn DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment
private def costCapTable:Array ℕ:=Array.ofFn (fun m:K=>max (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger.debit m) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.payment m))
private def incTable:Array (Array ℕ):=Array.ofFn (fun m:K=>Array.ofFn (fun z:Z=>incMask m z))
private def wordDigitsTable:Array (Array ℕ):=Array.ofFn (fun q:Q=>Array.ofFn (fun i:I=>word q i))
private def chordEdgesTable:Array (Array ℕ):=
  Array.ofFn (fun l:DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.L=>
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.edges l).toArray)
private def twinEdgesTable:Array (Array ℕ):=
  Array.ofFn (fun l:DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.L=>
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.edges l).toArray)

private theorem ofFn_getD_val {n : ℕ} {α : Type*} (d : α) (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD, i.isLt]

private theorem wordDigits_get (q:Q) (i:I) :
    (wordDigitsTable.getD q.val #[]).getD i.val 0 = word q i := by
  rw [wordDigitsTable, ofFn_getD_val, ofFn_getD_val]

private theorem scalar_of_le (m:K) (d:ℕ) (h:d≤scalarCapTable.getD m.val 0):scalar m d:=by
  rw [scalarCapTable, ofFn_getD_val] at h
  exact h

private theorem cost_of_le (m:K) (d:ℕ) (h:d≤costCapTable.getD m.val 0):cost m d:=by
  rw [costCapTable, ofFn_getD_val] at h
  exact le_max_iff.mp h

private theorem testBit_triMask (a b c : Z) (i : ℕ) :
    (triMask a b c).testBit i = (decide (a.val = i) || decide (b.val = i) || decide (c.val = i)) := by
  simp [triMask, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem mem_original_of_hasFaceMask (m:K) (a b c:Z)
    (h : hasFaceMask m (triMask a b c) = true) :
    ({a, b, c} : Finset Z) ∈ original m := by
  unfold hasFaceMask at h
  rw [faceMasksTable, ofFn_getD_val] at h
  obtain ⟨idx, hidx, heq⟩ := Array.any_eq_true.mp h
  have hlt : idx < 14 := by simpa using hidx
  simp only [Array.getElem_ofFn, beq_iff_eq] at heq
  have hfeq : ({a, b, c} : Finset Z) = face m ⟨idx, hlt⟩ := by
    ext z
    rw [mem_face_iff, heq, testBit_triMask]
    simp only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    omega
  rw [hfeq]
  exact in_disk m ⟨idx, hlt⟩

private theorem triMask_eq_of_sites_eq {a b c a' b' c' : Z}
    (h : ({a, b, c} : Finset Z) = {a', b', c'}) :
    triMask a b c = triMask a' b' c' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_triMask, testBit_triMask]
  by_cases hi : i < 14
  · have hmem : (⟨i, hi⟩ : Z) ∈ ({a, b, c} : Finset Z) ↔ (⟨i, hi⟩ : Z) ∈ ({a', b', c'} : Finset Z) := by rw [h]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have ha : a.val ≠ i := by omega
    have hb : b.val ≠ i := by omega
    have hc : c.val ≠ i := by omega
    have ha' : a'.val ≠ i := by omega
    have hb' : b'.val ≠ i := by omega
    have hc' : c'.val ≠ i := by omega
    simp [ha, hb, hc, ha', hb', hc']

private theorem matches_of_hasFaceMask (m:K) (p:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price)
    (label : ℕ → Z)
    (h : p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) :
    p.matches label (original m) = true := by
  rw [DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price.matches, List.all_eq_true]
  intro f hf
  exact decide_eq_true (mem_original_of_hasFaceMask m _ _ _ (List.all_eq_true.mp h f hf))

private theorem nodup_sites_of_nodup_triMask (fs : List DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle)
    (label : ℕ → Z)
    (h : (fs.map (fun f => triMask (label f.a) (label f.b) (label f.c))).Nodup) :
    (fs.map (fun f => f.sites label)).Nodup := by
  have hnd : fs.Nodup := List.Nodup.of_map _ h
  rw [List.nodup_map_iff_inj_on hnd] at h ⊢
  exact fun x hx y hy hxy => h x hx y hy (triMask_eq_of_sites_eq hxy)

private theorem disjoint_of_disjointMask (m:K) (i j:Z) (h : disjointMask m i j = true) :
    ∀ f ∈ original m, i ∈ f → j ∉ f := by
  unfold disjointMask at h
  rw [faceMasksTable, ofFn_getD_val] at h
  intro f hf hi hj
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
  have ht := Array.all_eq_true.mp h t.val (by simp)
  simp only [Array.getElem_ofFn, Bool.not_eq_true', Bool.eq_false_iff] at ht
  exact ht (Bool.and_eq_true_iff.mpr ⟨(mem_face_iff m t i).mp hi, (mem_face_iff m t j).mp hj⟩)

private theorem hits_of_hitsMask (m:K) (i j:I) (h : hitsMask m (shell i) (shell j) = true) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.Hits (original m) shell i j := by
  unfold hitsMask at h
  rw [faceMasksTable, ofFn_getD_val] at h
  obtain ⟨idx, hidx, hbit⟩ := Array.any_eq_true.mp h
  have hlt : idx < 14 := by simpa using hidx
  simp only [Array.getElem_ofFn, Bool.and_eq_true] at hbit
  exact ⟨face m ⟨idx, hlt⟩, in_disk m ⟨idx, hlt⟩, (mem_face_iff _ _ _).mpr hbit.1, (mem_face_iff _ _ _).mpr hbit.2⟩

private def fullValenceFast (m:K) (q:Q) (z:Z):ℕ:=
  (incTable.getD m.val #[]).getD z.val 0 +
    (if z.val<12 then (wordDigitsTable.getD q.val #[]).getD z.val 0 + 2 else 0)

private theorem fullValenceFast_eq (m:K) (q:Q) (z:Z) : fullValenceFast m q z = fullValence m (word q) z := by
  unfold fullValenceFast fullValence
  rw [incTable, ofFn_getD_val, ofFn_getD_val, incMask_eq]
  split
  · rename_i h
    unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.valence DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.shellFaces
    have hsh : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell ⟨z.val, h⟩ = z :=
      Fin.ext (by simp [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell])
    have hw := wordDigits_get q ⟨z.val, h⟩
    dsimp only at hw
    rw [hsh, hw]; omega
  · simp

private def arcSumFast (q:Q) (i:I) (b:Bool):ℕ:=
  let w := wordDigitsTable.getD q.val #[]
  let d (k:ℕ) := w.getD ((i.val + k) % 12) 0
  if b then d 0 + d 1 + d 2 + d 3 else d 0 + d 1 + d 2

private theorem arcSumFast_eq (q:Q) (i:I) (b:Bool) :
    arcSumFast q i b = ((shellArc i b).map (word q)).sum := by
  have hd (k:ℕ) : (wordDigitsTable.getD q.val #[]).getD ((i.val + k) % 12) 0 =
      word q (i + Fin.ofNat 12 k) := by
    have hval : (i + Fin.ofNat 12 k).val = (i.val + k) % 12 := by
      change (i.val + k % 12) % 12 = (i.val + k) % 12; omega
    rw [← hval, wordDigits_get]
  have hd0 : (wordDigitsTable.getD q.val #[]).getD (i.val % 12) 0 =
      word q (i + Fin.ofNat 12 0) := by simpa using hd 0
  have h2 : (widthOf false).val = 2 := rfl
  have h3 : (widthOf true).val = 3 := rfl
  cases b
  · simp only [arcSumFast, Bool.false_eq_true, ite_false, shellArc, h2,
      List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hd0, hd 1, hd 2]; rfl
  · simp only [arcSumFast, ite_true, shellArc, h3,
      List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rw [hd0, hd 1, hd 2, hd 3]; rfl

private def LowFast (m:K) (q:Q) (v:ℕ):Prop:=fullValenceFast m q (Fin.ofNat 14 (raw v))<4
private def TouchFast (m:K) (q:Q) (v:ℕ):Prop:=
  let fm:=faceMask m (Fin.ofNat 14 (raw v/14/14));let i:Z:=Fin.ofNat 14 (raw v/14%14);let j:Z:=Fin.ofNat 14 (raw v%14)
  i≠j ∧ fm.testBit i.val=true ∧ fm.testBit j.val=true ∧ fullValenceFast m q i=4 ∧ fullValenceFast m q j=4
private def ChordFast (m:K) (q:Q) (v:ℕ):Prop:=
  let i:=turn v;let b:=back v;let fm:=faceMask m (Fin.ofNat 14 (raw v))
  fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell i).val=true ∧
  fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (i+widthOf b)).val=true ∧
  5<arcSumFast q i b
private def CapFast (m:K) (q:Q) (v:ℕ):Prop:=Has (singleCapArr[raw v]?) fun p=>
  p.ring.k=12 ∧ p.ring.debit≤scalarCapTable.getD m.val 0 ∧ p.ring.code=ordCode12 (target q) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn v) (back v) false
    hasFaceMask m (triMask (label p.a) (label p.b) (label p.c))=true
private def PatchFast (m:K) (q:Q) (v:ℕ) (bank:Array DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price):Prop:=Has (bank[raw v]?) fun p=>
  p.ring.k=12 ∧ p.ring.code=ordCode12 (target q) (turn v) (back v) ∧
    (let label:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn v) (back v) (swap v)
     p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) ∧
    p.ring.debit≤costCapTable.getD m.val 0
private def CutFast (m:K) (q:Q) (v:ℕ):Prop:=Has (cutPatchArr[raw v]?) fun p=>
  p.ring.k=12 ∧ p.ring.debit≤scalarCapTable.getD m.val 0 ∧ p.ring.code=ordCode12 (target q) (turn v) (back v) ∧
    let label:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn v) (back v) false
    (p.faces.map (fun f=>triMask (label f.a) (label f.b) (label f.c))).Nodup ∧
    ∀f∈p.faces,hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))=true ∧
      (Fin.ofNat 12 f.a+1=Fin.ofNat 12 f.b ∨ Fin.ofNat 12 f.b+1=Fin.ofNat 12 f.c ∨ Fin.ofNat 12 f.c+1=Fin.ofNat 12 f.a)
private def ForbiddenChordFast (m:K) (q:Q) (v:ℕ):Prop:=
  let u:=q;let e:=chordCode v;let fm:=faceMask m (chordFace v)
  let y:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.shift u) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.flip u)
  (chordEdgesTable.getD (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader u).val #[]).any (· == e)=true ∧
    fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.first e))).val=true ∧
    fm.testBit (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.last e))).val=true
private def ForbiddenTwinFast (m:K) (q:Q) (v:ℕ):Prop:=
  let e:=twinCode v
  let y:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.turn (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.shift q) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.flip q)
  (twinEdgesTable.getD (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader q).val #[]).any (· == e)=true ∧
    hitsMask m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.first (e/144))))
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.last (e/144))))=true ∧
    hitsMask m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.first (e%144))))
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (y (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.last (e%144))))=true
private def JointPatchFast (m:K) (q:Q) (v:ℕ):Prop:=
  let t:=splitRow v
  let z:=group v
  Has (truePatchArr[raw t]?) fun p=>
    p.ring.k=12 ∧ p.ring.code=ordCode12 (target q) (turn t) (back t) ∧
    (let label:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.name (turn t) (back t) (swap t)
     p.faces.all (fun f => hasFaceMask m (triMask (label f.a) (label f.b) (label f.c))) = true) ∧
    (∀i∈z,∀j∈z,i≠j → disjointMask m i j=true) ∧
    p.ring.debit*p.ring.corePrice≤(∑i∈z,Individual.MinimumPlacement.siteCredit (fullValenceFast m q i))*p.ring.ownerPrice+allowance m*p.ring.corePrice

private def MarkedFast (m:K) (q:Q) (v:ℕ):Prop:=
  match v%8 with
  | 0=>LowFast m q v
  | 1=>TouchFast m q v
  | 2=>ChordFast m q v
  | 3=>CapFast m q v
  | 4=>PatchFast m q v deepPatchArr
  | 5=>CutFast m q v
  | 6=>PatchFast m q v truePatchArr
  | _=>if v/8=0 then Open m q else if 2000000000000≤v/8 then ForbiddenTwinFast m q v else if 1000000000000≤v/8 then ForbiddenChordFast m q v else JointPatchFast m q v

private instance (m:K) (q:Q) (v:ℕ):Decidable (MarkedFast m q v):=by
  unfold MarkedFast
  split
  · unfold LowFast;infer_instance
  · unfold TouchFast;infer_instance
  · unfold ChordFast;infer_instance
  · unfold CapFast;infer_instance
  · unfold PatchFast;infer_instance
  · unfold CutFast;infer_instance
  · unfold PatchFast;infer_instance
  · split
    · infer_instance
    · split
      · unfold ForbiddenTwinFast; infer_instance
      · split
        · unfold ForbiddenChordFast; infer_instance
        · unfold JointPatchFast; infer_instance

private def ReportFast (m:K) (q:Q):Prop:=active m=false ∨ rate q≤allowance m ∨ MarkedFast m q (lookup m q-1)
private instance (m:K) (q:Q):Decidable (ReportFast m q):=by unfold ReportFast;infer_instance

set_option maxRecDepth 100000 in
private theorem atlasFast : ∀m:K,∀q:Q,ReportFast m q:=by native_decide

private theorem Has.mono {α : Type*} {r : Option α} {P Q : α → Prop}
    (h : Has r P) (imp : ∀ p, P p → Q p) : Has r Q := by
  cases r with
  | none => exact h
  | some p => exact imp p h

private theorem marked_of_fast (m:K) (q:Q) (v:ℕ) (h:MarkedFast m q v):Marked m q v:=by
  unfold MarkedFast at h
  unfold Marked
  cases hv : v % 8 with
  | zero =>
    simp only [hv] at h ⊢
    unfold LowFast at h; rw [fullValenceFast_eq] at h; exact h
  | succ r =>
    cases r with
    | zero =>
      simp only [hv] at h ⊢
      unfold TouchFast at h; unfold Touch; dsimp only at h ⊢
      rw [← mem_face_iff, ← mem_face_iff, fullValenceFast_eq, fullValenceFast_eq] at h; exact h
    | succ r =>
      cases r with
      | zero =>
        simp only [hv] at h ⊢
        unfold ChordFast at h; unfold Chord; dsimp only at h ⊢
        rw [← mem_face_iff, ← mem_face_iff, arcSumFast_eq] at h; exact h
      | succ r =>
        cases r with
        | zero =>
          simp only [hv] at h ⊢
          unfold CapFast at h; unfold Cap
          rw [singleCapArr, List.getElem?_toArray] at h
          exact Has.mono h fun p ⟨hk, hsc, hcode, hmem⟩ =>
            ⟨hk, scalar_of_le m p.ring.debit hsc,
             by rw [hcode]; exact digits_ordCode12 (target q) (targets_lt q) _ _,
             mem_original_of_hasFaceMask m _ _ _ hmem⟩
        | succ r =>
          cases r with
          | zero =>
            simp only [hv] at h ⊢
            unfold PatchFast at h; unfold Patch
            rw [deepPatchArr, List.getElem?_toArray] at h
            exact Has.mono h fun p ⟨hk, hcode, hmat, hdeb⟩ =>
              ⟨hk, by rw [hcode]; exact digits_ordCode12 (target q) (targets_lt q) _ _,
               matches_of_hasFaceMask m p _ hmat, cost_of_le m p.ring.debit hdeb⟩
          | succ r =>
            cases r with
            | zero =>
              simp only [hv] at h ⊢
              unfold CutFast at h; unfold Cut DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.Prepared
              rw [cutPatchArr, List.getElem?_toArray] at h
              exact Has.mono h fun p ⟨hk, hsc, hcode, hnd, hmem⟩ =>
                ⟨hk, scalar_of_le m p.ring.debit hsc,
                 by rw [hcode]; exact digits_ordCode12 (target q) (targets_lt q) _ _,
                 nodup_sites_of_nodup_triMask p.faces _ hnd,
                 fun f hf =>
                   let ⟨hin, hadj⟩ := hmem f hf
                   ⟨mem_original_of_hasFaceMask m _ _ _ hin, hadj⟩⟩
            | succ r =>
              cases r with
              | zero =>
                simp only [hv] at h ⊢
                unfold PatchFast at h; unfold Patch
                rw [truePatchArr, List.getElem?_toArray] at h
                exact Has.mono h fun p ⟨hk, hcode, hmat, hdeb⟩ =>
                  ⟨hk, by rw [hcode]; exact digits_ordCode12 (target q) (targets_lt q) _ _,
                   matches_of_hasFaceMask m p _ hmat, cost_of_le m p.ring.debit hdeb⟩
              | succ r =>
                simp only [hv] at h ⊢
                by_cases h0 : v / 8 = 0
                · simp only [h0, ite_true] at h ⊢; exact h
                · simp only [h0, ite_false] at h ⊢
                  by_cases h2 : 2000000000000 ≤ v / 8
                  · simp only [h2, ite_true] at h ⊢
                    unfold ForbiddenTwinFast at h; unfold ForbiddenTwin; dsimp only at h ⊢
                    obtain ⟨he, h1, h2'⟩ := h
                    rw [twinEdgesTable, ofFn_getD_val] at he
                    obtain ⟨idx, hidx, heq⟩ := Array.any_eq_true.mp he
                    simp only [List.getElem_toArray, beq_iff_eq] at heq
                    have hmem : twinCode v ∈ DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.edges
                        (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader q) := by
                      rw [← heq]; exact List.getElem_mem (by simpa using hidx)
                    exact ⟨hmem, hits_of_hitsMask m _ _ h1, hits_of_hitsMask m _ _ h2'⟩
                  · simp only [h2, ite_false] at h ⊢
                    by_cases h1 : 1000000000000 ≤ v / 8
                    · simp only [h1, ite_true] at h ⊢
                      unfold ForbiddenChordFast at h; unfold ForbiddenChord; dsimp only at h ⊢
                      obtain ⟨he, ha, hb⟩ := h
                      rw [chordEdgesTable, ofFn_getD_val] at he
                      obtain ⟨idx, hidx, heq⟩ := Array.any_eq_true.mp he
                      simp only [List.getElem_toArray, beq_iff_eq] at heq
                      have hmem : chordCode v ∈ DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.edges
                          (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.leader q) := by
                        rw [← heq]; exact List.getElem_mem (by simpa using hidx)
                      exact ⟨hmem, (mem_face_iff _ _ _).mpr ha, (mem_face_iff _ _ _).mpr hb⟩
                    · simp only [h1, ite_false] at h ⊢
                      unfold JointPatchFast at h; unfold JointPatch; dsimp only at h ⊢
                      rw [truePatchArr, List.getElem?_toArray] at h
                      exact Has.mono h fun p ⟨hk, hcode, hmat, hind, hprice⟩ =>
                        ⟨hk, by rw [hcode]; exact digits_ordCode12 (target q) (targets_lt q) _ _,
                         matches_of_hasFaceMask m p _ hmat,
                         fun i hi j hj hne => disjoint_of_disjointMask m i j (hind i hi j hj hne),
                         by simpa only [fullValenceFast_eq] using hprice⟩

theorem atlas : ∀q:Q,∀m:K,Report m q:=fun q m => by
  rcases atlasFast m q with hact|hpaid|hmark
  · exact Or.inl hact
  · exact Or.inr (Or.inl hpaid)
  · exact Or.inr (Or.inr (marked_of_fast m q (lookup m q - 1) hmark))

theorem remaining (m:K) (q:Q) (ad:DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.Admitted m (word q)) (fixed:m∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows)
    (joint:DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.Joint m (word q)) (caps:DiskCovering.N30.Lower.B17.Base16.B16.TwelveCapPrices.Clear m (word q))
    (ear:DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.Clear m (word q)) (cuts:DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.Clear m (word q))
    (extra:DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Clear m (word q)) (extraJoint:DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Split m (word q))
    (away:DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.Clear m q) (twins:DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.Clear m q): Open m q := by
  rcases atlas q m with gone|paid|mark
  · rw [active_eq,decide_eq_true fixed] at gone
    exact Bool.noConfusion gone
  · obtain ⟨p,look,sz,price,eq⟩:=holds (aligned q (lt_of_le_of_lt paid (bounded m)))
    exact (joint p (listed look) sz _ (Or.elim (supported m) Or.inr Or.inl) (price.trans (Nat.mul_le_mul_right _ paid)) _ _ eq).elim
  · let v:=lookup m q-1
    change Marked m q v at mark
    unfold Marked at mark
    split at mark
    · exact (Nat.not_lt_of_ge (ad.fullFloor _) mark).elim
    · obtain ⟨diff,a,b,lo,hi⟩:=mark
      exact (ad.fullSeparated _ (in_disk m _) _ _ diff a b lo hi).elim
    · obtain ⟨a,b,c⟩:=mark
      exact (Nat.not_lt_of_ge (ad.chord _ (in_disk m _) _ _ a b) c).elim
    · obtain ⟨p,look,sz,pay,eq,hit⟩:=holds mark
      exact (caps p (List.mem_of_getElem? look) sz pay _ _ eq hit).elim
    · obtain ⟨p,look,sz,eq,hit,_⟩:=holds mark
      exact Bool.noConfusion (hit.symm.trans (ear p (List.mem_of_getElem? look) sz _ _ _ eq))
    · obtain ⟨p,look,sz,pay,eq,hit⟩:=holds mark
      exact (cuts p (List.mem_of_getElem? look) sz pay _ _ eq hit).elim
    · obtain ⟨p,look,sz,eq,hit,pay⟩:=holds mark
      exact Bool.noConfusion (hit.symm.trans (extra p (List.mem_of_getElem? look) sz (Or.elim pay Or.inr Or.inl) _ _ _ eq))
    · split at mark
      · exact mark
      · split at mark
        · obtain ⟨he,a,b⟩:=mark
          exact (twins _ he a b).elim
        · split at mark
          · obtain ⟨he,a,b⟩:=mark
            exact (away _ he _ (in_disk m _) a b).elim
          · obtain ⟨p,look,sz,eq,hit,independent,price⟩:=holds mark
            exact Bool.noConfusion (hit.symm.trans (extraJoint p (List.mem_of_getElem? look) sz _ _
              (Or.elim (supported m) Or.inr Or.inl) independent price _ _ _ eq))

def closedWords:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatchData.closed.decode.getD #[]
def Closed (u:U):Prop:=contains closedWords (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u) 24 0 closedWords.size=true
instance (u:U):Decidable (Closed u):=by unfold Closed;infer_instance
def positions:=Array.ofFn (fun q:Q=>(q.val:ℤ))
def select (u:U):Q:=Fin.ofNat 13836 (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search targets positions (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u) 24 0 targets.size)

set_option maxRecDepth 100000 in
theorem all_targets : ∀u:U,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target (select u):=by native_decide

def Binary (u:U):Prop:=∀i:I,live u i=1 ∨ live u i=2
instance (u:U):Decidable (Binary u):=by unfold Binary;infer_instance

theorem binary_target : ∀u:U,Binary u → DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target (select u):=
  fun u _ => all_targets u

theorem binary_remaining (m:K) (u:U) (bit:Binary u)
    (h:∀q:Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q → Open m q) : Open m (select u):=
  h (select u) (binary_target u bit)

theorem closed_targets : ∀u:U,Closed u → DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target (select u):=
  fun u _ => all_targets u

theorem residue_empty : residue.size=0:=by native_decide

theorem excluded (m:K) (q:Q):¬Open m q:=by
  unfold Open
  rw [residue_empty]
  simp [contains]

theorem complete_words : ∀q:Q,contains closedWords (target q) 24 0 closedWords.size=true → ∀m:K,¬Open m q :=
  fun q _ m => excluded m q

theorem unclosed (m:K) (u:U) (physical:∀q:Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=target q → Open m q) : ¬Closed u := by
  intro forbidden
  have align:=closed_targets u forbidden
  have hit:contains closedWords (target (select u)) 24 0 closedWords.size=true:=by rw [←align];exact forbidden
  exact complete_words (select u) hit m (physical (select u) align)

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch
end
