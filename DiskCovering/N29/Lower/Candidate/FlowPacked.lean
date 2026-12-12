module

public import DiskCovering.N29.Lower.Candidate.FlowIndices
meta import DiskCovering.N29.Lower.Candidate.FlowIndices

@[expose] public section

/-! Exact centered integer assembly of one symmetric degree-six coefficient.
The decoder only uses a proved carry-free bound and the actual four-parameter
scalar. Shape, sign and row ordering are checked on the physical root data. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Candidate.FlowVariance
open scoped BigOperators
def half : Int := 2^159
def base : Int := 2^160

def pack : (n : ℕ)→(Fin n→Int)→Int
  | 0,_ => 0
  | n+1,v => v 0 + pack n (fun i => v i.succ)*base
def first (x : Int) := (x+half)%base-half
def rest (x : Int) := (x+half)/base
def read : ℕ→Int→Int
  | 0,x => first x
  | k+1,x => read k (rest x)

private theorem step {a : Int} (ha : |a|<half) (b : Int) :
    first (a+b*base)=a ∧ rest (a+b*base)=b := by
  have bounds := abs_lt.mp ha
  have two : base=half+half := by decide
  have h₁ : 0≤a+half := by omega
  have h₂ : a+half<base := by omega
  have nz : base≠0 := by decide
  have e : a+b*base+half=(a+half)+b*base := by ring
  simp only [first,rest,e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h₁ h₂,
    Int.add_mul_ediv_right _ _ nz,Int.ediv_eq_zero_of_lt h₁ h₂]; omega

theorem read_pack (n : ℕ) (v : Fin n→Int) (bound : ∀ i,|v i|<half) (i : Fin n) :
    read i.val (pack n v)=v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (step (bound 0) _).1
    · change read j.val (rest (v 0+_*base))=v j.succ
      rw [(step (bound 0) _).2]
      exact ih (fun l => v l.succ) (fun l => bound l.succ) j

theorem pack_sum {ι : Type*} [Fintype ι] (n : ℕ) (A : ι→Fin n→Int) :
    pack n (fun j => ∑ i,A i j)=∑ i,pack n (A i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,Finset.sum_add_distrib,←Finset.sum_mul]
    rw [ih (fun i j => A i j.succ)]

theorem pack_mul (n : ℕ) (c : Int) (v : Fin n→Int) :
    pack n (fun i => c*v i)=c*pack n v := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih (fun i => v i.succ)]; ring

def entries : Array (Fin 16×Fin 16) :=
  ((List.finRange 16).flatMap fun i => ((List.finRange 16).filter fun j => decide (i≤j)).map (fun j => (i,j))).toArray
def pair (u : Fin 136) := entries.getD u.val (0,0)
def slot (i j : Fin 16) : Fin 136 :=
  ⟨DiskCovering.N29.Lower.Candidate.FlowBlock.upperSlot (min i.val j.val) (max i.val j.val)%136,by omega⟩

theorem pair_slot : ∀ i j,pair (slot i j)=(min i j,max i j) := by native_decide
def productAt (m : Active) (u : Fin 136) := cf m (pair u).1*cf m (pair u).2
@[noinline] def packedModes : Vector Int 9452 := Vector.ofFn fun m => pack 136 (productAt m)
@[noinline] def scalarTable := Exact.Certificate.FiniteTable.materialize fun (m : Active) (a : Fin 43) =>
  (parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) a.val
@[noinline] def codeTable := Exact.Certificate.FiniteTable.materialize fun (m : Active) (j : Anchor) => DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.code (sign m j)

def getCode (t : Fin 6→Anchor) (m : Active) :=
  ∑ i,codeTable.get m (t i)

set_option maxRecDepth 4096 in
theorem getCode_eq (t : Fin 6→Anchor) (m : Active) : getCode t m=DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.address (shape m t) := by
  simp only [getCode,codeTable,Exact.Certificate.FiniteTable.materialize_get,DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.address,shape,Function.comp_apply]

theorem code_bound (t : Fin 6→Anchor) (m : Active) : getCode t m<43 := by
  rw [getCode_eq,DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.address]
  have h : ∀ s : DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.Sign, DiskCovering.N29.Lower.Candidate.FlowRoot.Polar.code s≤7 := by decide
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 6) _ => h (shape m t i))
  simpa using Nat.lt_succ_of_le sum

def scalar (t : Fin 6→Anchor) (m : Active) := scalarTable.get m ⟨getCode t m,code_bound t m⟩
theorem scalar_eq (t : Fin 6→Anchor) (m : Active) :
    scalar t m=(parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) (symmetricAddress m (tupleIndex t)) := by
  rw [scalar, scalarTable, Exact.Certificate.FiniteTable.materialize_get]
  exact congrArg (fun a => (parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) a)
    ((getCode_eq t m).trans (address_tuple m t).symm)

def uniformCheck : Bool :=
  decide (∀ (m : Active) (a : Fin 43),|scalarTable.get m a|≤10^35) &&
    decide (∀ (m : Active) (i : Fin 16),|cf m i|≤100)
theorem uniform_checked : uniformCheck=true := by native_decide

def coefficient (t : Fin 6→Anchor) (u : Fin 136) := ∑ m : Active,scalar t m*productAt m u

private theorem abs_sum_le_card {I : Type} [Fintype I] (f : I → Int) (C : Int)
    (h : ∀ i, |f i| ≤ C) : |∑ i, f i| ≤ (Fintype.card I:Int)*C := by
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ Finset.univ
    _ ≤ ∑ _i : I, C := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

private theorem coefficient_small (t : Fin 6→Anchor) (u : Fin 136) : |coefficient t u|<half := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp uniform_checked
  have A : ∀ (m : Active) (a : Fin 43),|scalarTable.get m a|≤10^35 := of_decide_eq_true a
  have B : ∀ (m : Active) (i : Fin 16),|cf m i|≤100 := of_decide_eq_true b
  have each (m : Active) : |scalar t m*productAt m u|≤(10^35:ℤ)*(100*100) := by
    rw [abs_mul,productAt,abs_mul]
    apply mul_le_mul (A m _) _ (by positivity) (by positivity)
    exact mul_le_mul (B m _) (B m _) (abs_nonneg _) (by norm_num)
  have total : |coefficient t u| ≤ ((9452:ℕ):ℤ)*(10^35*(100*100)) := by
    simpa only [coefficient, Fintype.card_fin] using
      abs_sum_le_card (fun m => scalar t m*productAt m u) _ each
  exact total.trans_lt (by norm_num [half])

def integerRow (t : Fin 6→Anchor) : Int := ∑ m : Active, scalar t m*packedModes.get m

/-- Read the six anchors once and use the same mode rows throughout the integer fold. -/
@[noinline] def integerRowFold (t : List Anchor) : Int :=
  (List.finRange 9452).foldl (fun acc m =>
    let codes := codeTable.rows.get m
    let scalars := scalarTable.rows.get m
    let address := (t.map codes.get).sum
    acc + scalars.toArray.getD address 0 * packedModes.get m) 0

private theorem vector_getD_eq {n : Nat} (v : Vector Int n) (i : Fin n) :
    v.toArray.getD i.val 0 = v.get i :=
  (Array.getElem_eq_getD 0).symm

def integerRowExecutable (t : Fin 6 → Anchor) : Int := integerRowFold (List.ofFn t)

set_option maxRecDepth 4096 in
@[csimp] theorem integerRow_eq_fold : integerRow = integerRowExecutable := by
  funext t
  symm
  unfold integerRowExecutable integerRowFold integerRow
  rw [← List.foldl_map, ← List.sum_eq_foldl, Fin.sum_univ_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  have ha : ((List.ofFn t).map (codeTable.rows.get m).get).sum = getCode t m := by
    simp only [getCode, Fin.sum_univ_def, List.ofFn_eq_map,
      Exact.Certificate.FiniteTable.FiniteMatrix.get, List.map_map]
    rfl
  rw [ha, vector_getD_eq (scalarTable.rows.get m) ⟨getCode t m, code_bound t m⟩]
  rfl

private theorem raw_row (t : Fin 6→Anchor) : integerRow t=pack 136 (coefficient t) := by
  unfold integerRow coefficient
  rw [pack_sum]
  simp only [packedModes,Exact.Certificate.FiniteTable.vector_get_ofFn,pack_mul]

/-- Integer numerator on the same row and the same symmetric projection;
the signed digits recover a full integer identity even when negative. -/
theorem get_entry (t : Fin 6→Anchor) (i j : Fin 16) :
    read (slot i j).val (integerRow t) =
      (∑ m : Active,(parts m).scalar (DiskCovering.N29.Lower.Candidate.FlowBlockData.polarWords.decode.getD #[]) (symmetricAddress m (tupleIndex t))*
        cf m i*cf m j) := by
  rw [raw_row,read_pack _ _ (coefficient_small t)]
  unfold coefficient
  apply Finset.sum_congr rfl
  intro m _
  rw [scalar_eq,productAt,pair_slot]
  rcases le_total i j with h|h
  · simp only [min_eq_left h,max_eq_right h]; ring
  · simp only [min_eq_right h,max_eq_left h]; ring

/-- Take the signed digits in one pass through the same quotient chain. -/
def unpack : Nat → Int → List Int
  | 0, _ => []
  | n + 1, z => first z :: unpack n (rest z)

private theorem unpack_length (n : Nat) (z : Int) : (unpack n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [unpack, List.length_cons, ih]

private theorem unpack_get (n : Nat) (z : Int) (k : Nat) (h : k < (unpack n z).length) :
    (unpack n z)[k] = read k z := by
  induction n generalizing z k with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact ih (rest z) k (by
        have hk : k + 1 < n + 1 := by simpa only [unpack_length] using h
        simpa only [unpack_length] using Nat.lt_of_succ_lt_succ hk)

/-- Decode one packed row, irrespective of how its integer was assembled. -/
@[noinline] def decodePacked (z : Int) : Vector Int 136 :=
  ⟨(unpack 136 z).toArray, by simp only [List.size_toArray, unpack_length]⟩

@[noinline] def decoded (s : Slot) : Vector Int 136 := decodePacked (integerRow (tuple s))

private theorem decoded_get (s : Slot) (i : Fin 136) :
    (decoded s).get i = read i.val (integerRow (tuple s)) := by
  let z := integerRow (tuple s)
  have hi : i.val < (unpack 136 z).toArray.size := by
    simpa only [List.size_toArray, unpack_length] using i.isLt
  change (unpack 136 z).toArray[i.val]'hi = read i.val z
  rw [List.getElem_toArray]
  apply unpack_get

def matrixOfRow (v : Vector Int 136) : Matrix (Fin 16) (Fin 16) ℚ :=
  fun i j => ((v.get (slot i j):ℤ):ℚ)/10^28 - if i=j then 1/10000 else 0

def rationalMatrix (s : Slot) : Matrix (Fin 16) (Fin 16) ℚ := matrixOfRow (decoded s)

theorem rationalMatrix_eq (s : Slot) : rationalMatrix s=shiftedAt (index s) := by
  ext i j
  simp only [rationalMatrix,matrixOfRow,decoded_get,get_entry,index,shiftedAt]

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
