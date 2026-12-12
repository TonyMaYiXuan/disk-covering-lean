module

public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Layout
public import DiskCovering.N30.Lower.B18.Caps.RodPrice
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource Classification.UnifiedKernels.SparseStars Energy.Schur.Exact.HermitianSchur
open scoped BigOperators

def parseNat (x : String) := x.toNat?.getD 0
def items (x : String) := x.splitOn " "
def parsePrice (line : String) : Price :=
  match line.splitOn "|" with
  | [s,b,d,q] =>
    let ws:=(items q).foldl (fun (cs : Array Nat) x=>
      let n:=parseNat x
      cs.setIfInBounds (n%156) (n/156)) (Array.replicate 156 0)
    ⟨Fin.ofNat 9 (parseNat s),b=="1",ws,((items d).map (fun n=>n.toInt?.getD 0)).toArray⟩
  | _=>default


def readSparseWeightCS : Exact.Certificate.CompactStream.Reader (Nat × Nat) := fun c => do
  let (idx, c) ← Exact.Certificate.CompactStream.readNat c
  let (wt, c) ← Exact.Certificate.CompactStream.readNat c
  return ((idx, wt), c)

def readUnequalPriceCS : Exact.Certificate.CompactStream.Reader Price := fun c => do
  let (s, c) ← Exact.Certificate.CompactStream.readNat c
  let (b, c) ← Exact.Certificate.CompactStream.readNat c
  let (ds, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
  let (qs, c) ← Exact.Certificate.CompactStream.readList readSparseWeightCS c
  let ws := qs.foldl (fun (cs : Array Nat) (idx, wt) => cs.setIfInBounds idx wt) (Array.replicate 156 0)
  return (⟨Fin.ofNat 9 s, b == 1, ws, ds⟩, c)

def parsePricesCS (p : Exact.Certificate.CompactStream.Payload) : List Price :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readUnequalPriceCS)).getD []

def decodeChoices (line : String) : List Nat :=
  if line.isEmpty then [] else (items line).map parseNat

def decodeChoicesCS (p : Exact.Certificate.CompactStream.Payload) : List Nat :=
  (Exact.Certificate.CompactStream.parse p
    (Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat)).getD []

def pivots := (List.range 70).map (fun i=>87-i)
def coeff (es : List Edge) := (es.map (fun e=>e.2.2)).sum

def retained : List Edge → Terms 18
  | []=>[]
  | (a,b,w)::es=>
    if h : a<18 ∧ b<18 then ((w:ℚ),.rod ⟨a,h.1⟩ ⟨b,h.2⟩)::retained es else retained es

def diag (d : Array Int) (is : List (Fin 18)) : Terms 18 :=
  is.map (fun i=>((d.getD i.val 0:ℚ),.norm i))
def diagSum (d : Array Int) (is : List (Fin 18)) := (is.map (fun i=>d.getD i.val 0)).sum
def cycle := Classification.UnifiedKernels.OriginalTerms.polygon (n:=18) 0 ((List.finRange 18).map (fun i=>(i,i+1)))
def target (es : List Edge) (d : Array Int) := (retained (run pivots es) ++ diag d (List.finRange 18)) ++
  Classification.UnifiedKernels.HermitianBudget.scale (-(scale:ℚ)) cycle

def numerical (k : Input) (p : Price) :=
  let (ws,d):=takeRods k p
  let es:=charges k ws
  decide ((coeff es:ℚ)*upperRadiusQ^2+(diagSum d (List.finRange 18):ℚ)<(scale:ℚ)*B17.FourDeep.anchorFloor) &&
    Energy.Schur.Exact.HermitianSchur.check (target es d)

def paid (book : Array Price) : List Input → List Nat → Bool
  | [],[]=>true
  | k::ks,i::choices=>
    match book[i]? with
    | some p=>numerical k p && paid book ks choices
    | none=>false
  | _,_=>false

def blockWith (book : Array Price) (a b : Fin 5) (choices : List Nat) := paid book (members a b) choices

private theorem retained_le (z : Nat→Point) (es : List Edge) :
    eval (fun i : Fin 18=>z i.val) (retained es) ≤ cost z es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    obtain ⟨a,b,w⟩:=e
    have pos : 0≤(w:ℝ)*sqDist (z a) (z b):=by unfold sqDist;positivity
    by_cases fit : a<18 ∧ b<18
    · simp only [retained,dite_eq_left fit,cost,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_natCast]
      linarith only [ih]
    · simp only [retained,dite_eq_right fit,cost];linarith only [ih,pos]

theorem cost_le (z : Nat→Point) (es : List Edge) (bound : ℝ)
    (each : ∀e∈es,sqDist (z e.1) (z e.2.1)≤bound) : cost z es≤(coeff es:ℝ)*bound := by
  induction es with
  | nil=>simp [cost,coeff]
  | cons e es ih=>
    obtain ⟨a,b,w⟩:=e
    have here:=mul_le_mul_of_nonneg_left (each (a,b,w) List.mem_cons_self) (Nat.cast_nonneg w)
    have tail:=ih (fun x m=>each x (List.mem_cons_of_mem _ m))
    simp only [cost,coeff,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at *
    exact add_le_add here tail

private theorem is_original (k : Input) (ws : List Nat) (e : Edge) (mem : e∈charges k ws) :
    (e.1,e.2.1)∈wireRows (physicalRows k) := by
  obtain ⟨⟨⟨a,b⟩,w⟩,raw,selected⟩:=List.mem_filterMap.mp mem
  have h:=(List.of_mem_zip raw).1
  dsimp only at selected
  by_cases hw : w=0
  · simp [hw] at selected
  · simp only [hw,↓reduceIte,Option.some.injEq] at selected
    exact selected ▸ h

private theorem diagonal_eq (z : Fin 18→Point) (d : Array Int) (is : List (Fin 18))
    (unit : ∀i,sqNorm (z i)=1) : eval z (diag d is)=(diagSum d is:ℝ) := by
  induction is with
  | nil=>simp [diag,diagSum,eval]
  | cons a as ih=>
    simp only [diag,diagSum,List.map_cons,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,unit,mul_one,List.sum_cons,Int.cast_add,Rat.cast_intCast] at ih ⊢
    rw [ih]

private theorem cycle_eq (z : Fin 18→Point) :
    eval z cycle=(1/2)*∑i : Fin 18,cross (z i) (z (i+1)) := by
  rw [cycle,Classification.UnifiedKernels.OriginalTerms.eval_polygon,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp only [Function.comp_apply,Rat.cast_zero,zero_mul,add_zero,div_eq_mul_inv,one_mul,←Finset.sum_mul]
  rw [mul_comm]

theorem measured_price {ρ : ℝ} (k : Input) (A : Caps.B18Actual.CapRodPrice.Measurements ρ (physicalRows k))
    (nonneg : 0≤ρ) (fit : ρ≤upperRadius) (p : Price) (accepted : numerical k p=true) :
    False := by
  let es:=charges k (takeRods k p).1
  let d:=(takeRods k p).2
  change (decide ((coeff es:ℚ)*upperRadiusQ^2+(diagSum d (List.finRange 18):ℚ)<(scale:ℚ)*B17.FourDeep.anchorFloor)
    && Energy.Schur.Exact.HermitianSchur.check (target es d))=true at accepted
  obtain ⟨strict,verified⟩:=Bool.and_eq_true_iff.mp accepted
  let z:=fun i : Fin 18=>A.point i.val
  have rad:=pow_le_pow_left₀ nonneg fit 2
  have bound:=cost_le A.point es (upperRadius^2) (fun e h=>
    (A.wires _ (is_original k _ e h)).trans rad)
  have response:=(retained_le A.point (run pivots es)).trans ((run_cost A.point pivots es).trans bound)
  have norms (i : Fin 18) : sqNorm (z i)=1:=A.unit i
  have check:=Energy.Schur.Exact.HermitianSchur.check_sound _ verified z
  rw [target,Classification.UnifiedKernels.HermitianBudget.eval_append,Classification.UnifiedKernels.HermitianBudget.eval_append,Classification.UnifiedKernels.HermitianBudget.eval_scale,
    diagonal_eq z d _ norms,cycle_eq] at check
  have fee : (coeff es:ℝ)*upperRadius^2+(diagSum d (List.finRange 18):ℝ)<(scale:ℝ)*(B17.FourDeep.anchorFloor:ℝ):=by
    unfold upperRadius; exact_mod_cast (of_decide_eq_true strict)
  have floor:=(mul_le_mul_of_nonneg_left A.area (Nat.cast_nonneg (α:=ℝ) scale))
  push_cast at check
  change eval z (retained (run pivots es))≤_ at response
  change (scale:ℝ)*(B17.FourDeep.anchorFloor:ℝ)≤(scale:ℝ)*((1/2)*∑i : Fin 18,cross (z i) (z (i+1))) at floor
  linarith only [response,fee,check,floor]

theorem original {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (k : Input) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (physicalRows k)) (p : Price) (accepted : numerical k p=true) :
    False :=
  measured_price k (Caps.B18Actual.CapRodPrice.measurements A) V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le p accepted

theorem lookup (book : Array Price) (ks : List Input) (ids : List Nat) (ok : paid book ks ids=true)
    (k : Input) (mem : k∈ks) : ∃p,numerical k p=true := by
  induction ks generalizing ids with
  | nil=>simp at mem
  | cons j js ih=>
    cases ids with
    | nil=>contradiction
    | cons i rest=>
      cases e : book[i]? with
      | none=>simp [paid,e] at ok
      | some p=>
        have h : numerical j p=true ∧ paid book js rest=true:=Bool.and_eq_true_iff.mp (by simpa only [paid,e] using ok)
        rcases List.mem_cons.mp mem with rfl|on
        · exact ⟨p,h.1⟩
        · exact ih rest h.2 on

end DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal
