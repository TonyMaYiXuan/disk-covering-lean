module

public import DiskCovering.N27.Lower.Classification.OrderedSupportWords
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Residual.TenSupportCheck

@[expose] public section

/-! A compact checked orbit catalogue for complete bounded support
compositions.  The generator is complete before the table is inspected.
Each accepted row returns one global dihedral transport, checked on every
shell position.  Binary search and integer packing are representations;
their correctness is checked by the literal label identity at each input. -/
namespace DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.Exact.Root.BoundedCompositions DiskCovering.N27.Lower.Classification.OrderedSupportWords
open scoped BigOperators

def encode {k : ℕ} (cap : ℕ) (w : Fin k → ℕ) : ℕ :=
  ∑ j,w j*(cap+1)^j.val

def decode {k : ℕ} (cap code : ℕ) (j : Fin k) : ℕ :=
  (code/(cap+1)^j.val)%(cap+1)

structure Table where
  targets : Array ℕ
  keys : Array ℕ
  routes : Array ℕ

def Table.search (t : Table) (key : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
      if lo<hi then
        let mid := (lo+hi)/2
        if t.keys[mid]!<key then t.search key fuel (mid+1) hi
        else t.search key fuel lo mid
      else lo

def Table.word {k m : ℕ} (t : Table) (cap : ℕ) (i : Fin (m+1)) : Fin k → ℕ :=
  decode cap (t.targets[i.val]!)

def Table.support {b k m : ℕ} (t : Table) (hb : 0<b) (cap : ℕ)
    (i : Fin (m+1)) : Fin k → Fin b :=
  DiskCovering.N27.Lower.Classification.OrderedSupportWords.support hb (t.word cap i)

def Table.entryCode {b k m : ℕ} (t : Table) (hb : 0<b) (hk : 0<k)
    (key : ℕ) : Fin (m+1) × DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k :=
  let row := t.search key 32 0 t.keys.size
  let packed := t.routes[row]!
  let index := packed/(4*b*k)
  (if hi : index<m+1 then ⟨index,hi⟩ else 0,
    { ownerReverse := decide ((packed/(2*b*k))%2=1)
      ownerBase := ⟨(packed/(2*k))%b,Nat.mod_lt _ hb⟩
      shellReverse := decide ((packed/k)%2=1)
      shellBase := ⟨packed%k,Nat.mod_lt _ hk⟩ })

def Table.entry {b k m : ℕ} (t : Table) (hb : 0<b) (hk : 0<k)
    (cap : ℕ) (w : Fin k → ℕ) : Fin (m+1) × DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data b k :=
  t.entryCode hb hk (encode cap w)

def Table.check {b k m : ℕ} (t : Table) (hb : 0<b) (hk : 0<k)
    (cap : ℕ) (valid : (Fin k → ℕ) → Bool) : Bool :=
  decide (t.targets.size=m+1 ∧ t.keys.size=t.routes.size) &&
    DiskCovering.Exact.Root.BoundedCompositions.checkAllWords cap k b (fun w =>
      if valid w then
        let e := t.entry (m:=m) hb hk cap w
        decide (Relabels e.2
          (t.support hb cap e.1) (DiskCovering.N27.Lower.Classification.OrderedSupportWords.support hb w))
      else true)

/-- One prefix scan produces every support label, including the initial zero. -/
def supportWalk {b k : ℕ} (hb : 0<b) (w : Fin k → ℕ) : Vector (Fin b) (k+1) :=
  Residual.TenSupportCheck.walk (fun a d => (⟨(a.val+d)%b,Nat.mod_lt _ hb⟩ : Fin b)) ⟨0,hb⟩ w

theorem supportWalk_get {b k : ℕ} (hb : 0<b) (w : Fin k → ℕ) (j : Fin k) :
    (supportWalk hb w).get j.castSucc = DiskCovering.N27.Lower.Classification.OrderedSupportWords.support hb w j := by
  let u (i : Fin (k+1)) : Fin b := ⟨DiskCovering.Exact.Root.BoundedCompositions.«prefix» w i.val%b, Nat.mod_lt _ hb⟩
  have hzero : u 0 = ⟨0,hb⟩ := by simp [u]
  have hstep (i : Fin k) : u i.succ = ⟨((u i.castSucc).val + w i)%b,Nat.mod_lt _ hb⟩ := by
    apply Fin.ext
    change DiskCovering.Exact.Root.BoundedCompositions.«prefix» w (i.val+1)%b =
      ((DiskCovering.Exact.Root.BoundedCompositions.«prefix» w i.val%b)+w i)%b
    rw [DiskCovering.Exact.Root.BoundedCompositions.prefix_succ w i.val i.isLt, Nat.mod_add_mod]
  have h := Residual.TenSupportCheck.walk_eq
    (fun (a : Fin b) d => ⟨(a.val+d)%b,Nat.mod_lt _ hb⟩) ⟨0,hb⟩ w u hzero hstep
  simp only [supportWalk, h, u, DiskCovering.N27.Lower.Classification.OrderedSupportWords.support, Fin.val_castSucc]

private theorem encode_cons {n : ℕ} (cap first : ℕ) (w : Fin n → ℕ) :
    encode cap (Fin.cons first w) = first + (cap+1)*encode cap w := by
  unfold encode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ac_rfl

/-- Keep the visited digits and their exact encoded key during the traversal. -/
def checkArray (cap : ℕ) :
    ℕ → ℕ → Array ℕ → ℕ → ℕ → (Array ℕ → ℕ → Bool) → Bool
  | 0,total,digits,key,_,p => if total=0 then p digits key else true
  | n+1,total,digits,key,place,p =>
    if (n+1)*cap < total then true else
      (List.range (min cap total+1)).all (fun first =>
        checkArray cap n (total-first) (digits.push first)
          (key+place*first) (place*(cap+1)) p)

theorem checkArray_eq (cap n total : ℕ) (digits : Array ℕ) (key place : ℕ)
    (p : Array ℕ → ℕ → Bool) :
    checkArray cap n total digits key place p =
      DiskCovering.Exact.Root.BoundedCompositions.checkAllWords cap n total
        (fun w => p (digits ++ (List.ofFn w).toArray) (key+place*encode cap w)) := by
  induction n generalizing total digits key place with
  | zero => simp [checkArray, DiskCovering.Exact.Root.BoundedCompositions.checkAllWords, encode]
  | succ n ih =>
    rw [checkArray]
    split
    · rename_i large
      symm
      apply (DiskCovering.Exact.Root.BoundedCompositions.checkAllWords_eq _ _ _ _).mpr
      intro w hw
      obtain ⟨each,sum⟩ := (DiskCovering.Exact.Root.BoundedCompositions.mem_words _ _ _ _).mp hw
      have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum] at le
      have le' : total ≤ (n+1)*cap := le
      exact False.elim ((Nat.not_lt_of_ge le') large)
    · rw [DiskCovering.Exact.Root.BoundedCompositions.checkAllWords]
      apply congrArg (List.all (List.range (min cap total+1)))
      funext first
      rw [ih]
      congr 1
      funext w
      apply congrArg₂ p
      · apply Array.toList_inj.mp
        simp [List.ofFn_succ, List.append_assoc]
      · rw [encode_cons]
        ring

private theorem digit_eq {k : ℕ} (w : Fin k → ℕ) (i : Fin k) :
    (List.ofFn w).toArray[i.val]! = w i := by
  have hi : i.val < (List.ofFn w).toArray.size := by simp
  rw [getElem!_pos (c := (List.ofFn w).toArray) (i := i.val) hi]
  simp

def Table.checkFast {b k m : ℕ} (t : Table) (hb : 0<b) (hk : 0<k)
    (cap : ℕ) (valid : (Fin k → ℕ) → Bool) : Bool :=
  let targets := Vector.ofFn (fun i : Fin (m+1) => supportWalk hb (t.word (k:=k) cap i))
  decide (t.targets.size=m+1 ∧ t.keys.size=t.routes.size) &&
    checkArray cap k b #[] 0 1 (fun digits key =>
      let w (i : Fin k) := digits[i.val]!
      if valid w then
        let e := t.entryCode (m:=m) hb hk key
        let target := supportWalk hb w
        let source := targets.get e.1
        decide (Relabels e.2 (fun j => source.get j.castSucc) (fun j => target.get j.castSucc))
      else true)

@[csimp] theorem Table.check_eq_fast : @Table.check = @Table.checkFast := by
  funext b k m t hb hk cap valid
  simp only [Table.check, Table.checkFast, checkArray_eq, Array.empty_append, digit_eq,
    Nat.one_mul, Nat.zero_add, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, supportWalk_get, Table.support, Table.entry]
  rfl

theorem Table.complete {b k m : ℕ} (t : Table) (hb : 0<b) (hk : 0<k)
    (cap : ℕ) (valid : (Fin k → ℕ) → Bool)
    (hcheck : t.check (m:=m) hb hk cap valid=true)
    (w : Fin k → ℕ) (hw : w∈DiskCovering.Exact.Root.BoundedCompositions.words cap k b)
    (hv : valid w=true) :
    Relabels (t.entry (m:=m) hb hk cap w).2
      (t.support hb cap (t.entry (m:=m) hb hk cap w).1) (DiskCovering.N27.Lower.Classification.OrderedSupportWords.support hb w) := by
  have hc := (DiskCovering.Exact.Root.BoundedCompositions.checkAllWords_eq cap k b _).mp
    (Bool.and_eq_true_iff.mp hcheck).2 w hw
  simp only [hv,↓reduceIte] at hc
  exact of_decide_eq_true hc

end DiskCovering.N27.Lower.Classification.OrderedSupportCatalogue
