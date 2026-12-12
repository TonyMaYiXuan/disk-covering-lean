module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N25.Lower.Exact.IntegerLinearCertificate
public import DiskCovering.N25.Lower.B15.K9.Exterior.WordCircuit

@[expose] public section

/-! A concrete proposal for each bounded nine-digit composition is either
one strictly smaller physical dihedral image, one surviving word, or a
placement of a certified negative circuit. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordCircuit
open DiskCovering.N25.Lower.Exact.LinearCertificate.IntegerPartition DiskCovering.Exact.Certificate.CompactData
open scoped BigOperators

def digits (key : Nat) : Word := fun i => key / 5^(8-i.val)%5
def raw (v : List Nat) : Word := fun i => v.getD i.val 0
def shellFrame (k : Nat) : CyclicMap 9 := ⟨⟨(k/2)%9,by omega⟩,k%2==1⟩
def outerFrame (k : Nat) : CyclicMap 15 := ⟨⟨(k/2)%15,by omega⟩,k%2==1⟩

structure Cut where
  pattern : Nat
  frame : Nat
  legs : Nat
  deriving Inhabited

def readCut : Reader Cut := fun c => do
  let (p,c) ← readNat c
  let (m,c) ← readNat c
  let (f,c) ← readNat c
  return (⟨p,m,f⟩,c)

def readBlock : Reader (Array Cut × List Nat) := fun c => do
  let (ps,c) ← readArray readCut c
  let (ks,c) ← readList readNat c
  return ((ps,ks),c)

def packedLegs (n : Nat) (k : Nat) : Array (Fin 9 × Fin 9) :=
  Array.ofFn fun i : Fin n =>
    let pair := k/81^i.val
    (⟨pair%9,by omega⟩,⟨(pair/9)%9,by omega⟩)

structure Table where
  patterns : Array (Array Jump)
  words : Array Nat

def check (T : Table) (cuts : Array Cut) (v : List Nat) (k : Nat) : Bool :=
  let w := raw v
  if k<18 then decide (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.code (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.atShell (shellFrame k) w)<DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.code w)
  else if h : k-18<T.words.size then
    (List.finRange 9).all (fun i => decide (digits T.words[k-18] i=w i))
  else
    let idx := k-18-T.words.size
    if hi : idx<cuts.size then
      let cut := cuts[idx]
      if hp : cut.pattern<T.patterns.size then
        let path := T.patterns[cut.pattern]
        checkPlacement path w (outerFrame cut.frame) (packedLegs path.size cut.legs)
      else false
    else false

def matchRows (T : Table) (ps : Array Cut) : List (List Nat) → List Nat → Bool
  | [],[] => true
  | x::xs,j::js => check T ps x j && matchRows T ps xs js
  | _,_ => false

def candidates (a b : Nat) : List (List Nat) :=
  ((compositions 7 (15-a-b)).map (fun t => a::b::t)).filter (fun v => v.all (fun x=>decide (x≤4)))

def gate (T : Table) (a b : Nat) (p : Payload) : Bool :=
  match DiskCovering.Exact.Certificate.PackedData.parse p readBlock with
  | none => false
  | some (cuts,hints) => matchRows T cuts (candidates a b) hints

def Survives (T : Table) (w : Word) : Prop := ∃i : Fin T.words.size,w=digits T.words[i]

def Covers (T : Table) (a b : Nat) : Prop := ∀v∈candidates a b,
  DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.Minimal (raw v) → ∀x, Realizes (raw v) x → Survives T (raw v)

theorem fitted (T : Table) (patterns : T.patterns.all valid=true)
    (cuts : Array Cut) (v : List Nat) (k : Nat) (fit : check T cuts v k=true)
    (mini : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.Minimal (raw v)) (x : Fin 15→ℝ) (pay : Realizes (raw v) x) :
    Survives T (raw v) := by
  by_cases hint : k<18
  · have smaller : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.code (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.atShell (shellFrame k) (raw v))<DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.code (raw v) :=
      of_decide_eq_true (by simpa only [check,ite_eq_left hint] using fit)
    exact (not_lt_of_ge (mini (shellFrame k)) smaller).elim
  by_cases h : k-18<T.words.size
  · have bound := (by simpa only [check,ite_eq_right hint,dite_eq_left h] using fit :
      (List.finRange 9).all (fun i => decide (digits T.words[k-18] i=raw v i))=true)
    refine ⟨⟨k-18,h⟩,?_⟩
    funext i
    exact (of_decide_eq_true (List.all_eq_true.mp bound i (List.mem_finRange i))).symm
  let idx := k-18-T.words.size
  by_cases hi : idx<cuts.size
  · dsimp only [idx] at hi
    simp only [check,ite_eq_right hint,dite_eq_right h,dite_eq_left hi] at fit
    let cut := cuts[idx]
    by_cases hp : cut.pattern<T.patterns.size
    · dsimp only [cut,idx] at hp
      have place : checkPlacement T.patterns[cut.pattern] (raw v) (outerFrame cut.frame)
          (packedLegs T.patterns[cut.pattern].size cut.legs)=true := by
        dsimp only [cut,idx]
        simpa only [dite_eq_left hp] using fit
      exact (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordCircuit.impossible _ (Array.all_eq_true.mp patterns cut.pattern hp) pay _ _ place).elim
    · dsimp only [cut,idx] at hp
      simp only [dite_eq_right hp] at fit
      contradiction
  · dsimp only [idx] at hi
    simp only [check,ite_eq_right hint,dite_eq_right h,dite_eq_right hi] at fit
    contradiction

theorem gate_sound (T : Table) (patterns : T.patterns.all valid=true)
    (a b : Nat) (p : Payload) (checked : gate T a b p=true) : Covers T a b := by
  have walk (cuts : Array Cut) (vs : List (List Nat)) (ks : List Nat)
      (hh : matchRows T cuts vs ks=true) : ∀v∈vs,∃k,check T cuts v k=true := by
    induction vs generalizing ks with
    | nil => simp
    | cons v vs ih =>
      cases ks with
      | nil => simp [matchRows] at hh
      | cons k ks =>
        obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp hh
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact ⟨k,head⟩
        · exact ih ks tail _ hw
  cases d : DiskCovering.Exact.Certificate.PackedData.parse p readBlock with
  | none => simp [gate,d] at checked
  | some info =>
    obtain ⟨ps,hints⟩ := info
    have known := walk ps (candidates a b) hints (by simpa only [gate,d] using checked)
    intro v hv minimal x paid
    obtain ⟨k,hk⟩ := known v hv
    exact fitted T patterns ps v k hk minimal x paid

def tail (w : Word) : List Nat := [w 2,w 3,w 4,w 5,w 6,w 7,w 8]
def values (w : Word) : List Nat := w 0::w 1::tail w

theorem values_word (w : Word) : raw (values w)=w := by
  funext i
  fin_cases i <;> rfl

theorem membership {w : Word} (adm : w∈DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.admissible) :
    values w∈candidates (w 0) (w 1) := by
  unfold DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.admissible at adm
  rw [DiskCovering.Exact.Root.BoundedCompositions.mem_words] at adm
  obtain ⟨bounds,total⟩ := adm
  have t := total
  rw [Fin.sum_univ_succ,Fin.sum_univ_eight] at t
  simp only [show (0 : Fin 8).succ=1 from rfl,show (1 : Fin 8).succ=2 from rfl,
    show (2 : Fin 8).succ=3 from rfl,show (3 : Fin 8).succ=4 from rfl,
    show (4 : Fin 8).succ=5 from rfl,show (5 : Fin 8).succ=6 from rfl,
    show (6 : Fin 8).succ=7 from rfl,show (7 : Fin 8).succ=8 from rfl] at t
  have amount : (tail w).sum=15-w 0-w 1 := by
    change w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+0))))))=15-w 0-w 1
    omega
  have m := compositions_complete (tail w)
  rw [amount,show (tail w).length=7 from rfl] at m
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨tail w,m,rfl⟩,?_⟩
  apply List.all_eq_true.mpr
  intro z hz
  simp only [values,tail,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact decide_eq_true (bounds _)

theorem reduction (T : Table) (all : ∀a b : Fin 5,Covers T a.val b.val)
    {w : Word} (member : w∈DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.admissible) (minimal : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.Minimal w)
    (x : Fin 15→ℝ) (realized : Realizes w x) : Survives T w := by
  have mem' := member
  unfold DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.CanonicalWord.admissible at mem'
  rw [DiskCovering.Exact.Root.BoundedCompositions.mem_words] at mem'
  have bh := mem'.1
  have bound := all ⟨w 0,by have := bh 0; omega⟩ ⟨w 1,by have := bh 1; omega⟩ (values w) (membership member)
  rw [values_word] at bound
  exact bound minimal x realized

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WordTest
