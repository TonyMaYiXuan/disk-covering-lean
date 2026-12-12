module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroRestoredPhysical
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedBook

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroJointGram
open Energy.Schur.Exact.HermitianSchur Classification.UnifiedKernels.HermitianBudget MarkedEars.MarkedGram

abbrev Tables := HTable × HTable
def smallGrid : ℤ:=2^30

/-- Retain all original signed measurements when forming anchor suggestions. Every
proposed diagonal is independently checked on the full 88-coordinate form. -/
def ratToScaled (q : ℚ) : Int :=
  (q.num * smallGrid) / q.den

def anchorMatrix (ts : Terms 88) : Tables := Id.run do
  let mut ar : Array Int := Array.replicate (88 * 88) 0
  let mut ai : Array Int := Array.replicate (88 * 88) 0
  for (c, a) in ts do
    let cf := ratToScaled c
    match a with
    | .norm i =>
      let idx := i.val * 88 + i.val
      ar := ar.set! idx (ar[idx]! + 2 * cf)
    | .rod i j =>
      let ii := i.val * 88 + i.val
      let jj := j.val * 88 + j.val
      let ij := i.val * 88 + j.val
      let ji := j.val * 88 + i.val
      ar := ar.set! ii (ar[ii]! + 2 * cf)
      ar := ar.set! jj (ar[jj]! + 2 * cf)
      ar := ar.set! ij (ar[ij]! - 2 * cf)
      ar := ar.set! ji (ar[ji]! - 2 * cf)
    | .cross i j =>
      let ij := i.val * 88 + j.val
      let ji := j.val * 88 + i.val
      ai := ai.set! ij (ai[ij]! + cf)
      ai := ai.set! ji (ai[ji]! - cf)
  for k in [0:71] do
    let p := ar[k * 88 + k]!
    if p > 0 then
      let mut act : Array Nat := #[]
      for i in [k+1:88] do
        let rik := ar[k * 88 + i]!
        let iik := ai[k * 88 + i]!
        if rik != 0 || iik != 0 then
          act := act.push i
      for idx1 in [0:act.size] do
        let i := act[idx1]!
        let aki := ar[k * 88 + i]!
        let bki := ai[k * 88 + i]!
        let aii := ar[i * 88 + i]! - (aki * aki + bki * bki) / p
        ar := ar.set! (i * 88 + i) aii
        for idx2 in [idx1+1:act.size] do
          let j := act[idx2]!
          let akj := ar[k * 88 + j]!
          let bkj := ai[k * 88 + j]!
          let da := (aki * akj + bki * bkj) / p
          let db := (aki * bkj - bki * akj) / p
          let aij := ar[i * 88 + j]! - da
          let bij := ai[i * 88 + j]! - db
          ar := ar.set! (i * 88 + j) aij
          ar := ar.set! (j * 88 + i) aij
          ai := ai.set! (i * 88 + j) bij
          ai := ai.set! (j * 88 + i) (-bij)
  let m1 := Array.ofFn fun i : Fin 17 => Array.ofFn fun j : Fin 17 =>
    (-ar[(i.val + 71) * 88 + (j.val + 71)]!) / 2
  let m2 := Array.ofFn fun i : Fin 17 => Array.ofFn fun j : Fin 17 =>
    (-ai[(i.val + 71) * 88 + (j.val + 71)]!) / 2
  return (m1, m2)

def applyRow (A : Tables) (V : ZMatrix) (i : Nat) (diag : Bool) : ZRow :=
  Array.ofFn fun k : Fin 8=>(List.range 17).foldl (fun sum j=>
    if j=i ∧ diag=false then sum else
      let a:=(A.1.getD i #[]).getD j 0
      let b:=(A.2.getD i #[]).getD j 0
      let v:=V.getD j #[]
      let h:=if k.val%2=0 then -b*v.getD (k.val+1) 0 else b*v.getD (k.val-1) 0
      sum+a*v.getD k.val 0+h) 0

def sweep (A : Tables) (V : ZMatrix) : ZMatrix:=Id.run do
  let mut x:=V
  for i in [0:17] do
    let dst:=normalize (applyRow A x i false)
    let old:=x.getD i #[]
    x:=x.set! i (normalize ((dst.zip old).map fun (a,b)=>33*a-13*b))
  return x

def suggestion (A : Tables) (V : ZMatrix) (prior : List Int) : List Int :=
  (List.range 17).map fun i=>
    let z:=V.getD i #[]
    let h:=MarkedEars.MarkedGram.dot (applyRow A V i true) z
    prior.getD i 0+(h*2^44)/(smallGrid*MarkedEars.MarkedGram.dot z z)

/-- Stop at the first accepted original matrix.  The target diagonal need not satisfy
any property of the finite Gram iteration apart from this matrix test. -/
def search (A : Tables) (prior : List Int) (test : List Int→Bool) :
    List Nat → Nat → ZMatrix → Bool
  | [],_,_ => false
  | stop::rest,last,V =>
    let next:=(List.range (stop-last)).foldl (fun W _=>sweep A W) V
    test (suggestion A next prior) || search A prior test rest stop next

theorem search_sound {A : Tables} {prior : List Int} {test : List Int→Bool}
    {stops : List Nat} {last : Nat} {V : ZMatrix}
    (h : search A prior test stops last V=true) : ∃d,test d=true:=by
  induction stops generalizing last V with
  | nil=>simp [search] at h
  | cons stop rest ih=>
    rcases Bool.or_eq_true_iff.mp h with first|later
    · exact ⟨_,first⟩
    · exact ih later

def accepts (ts : Terms 88) (prior : List Int) (test : List Int→Bool) :=
  search (anchorMatrix ts) prior test [1,2,4,8,16,32,64,96,160] 0 MarkedEars.MarkedBook.seed

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroJointGram
