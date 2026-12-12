module

public import DiskCovering.N24.Lower.B15.Circle.RadialFrame
public import DiskCovering.N24.Lower.B15.Circle.RadialData
public import DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope
meta import DiskCovering.N24.Lower.B15.Circle.RadialFrame
meta import DiskCovering.N24.Lower.B15.Circle.RadialData
meta import DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.RadiusPrice
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur
open scoped BigOperators

abbrev Trial := DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.TrialIndex
abbrev Bin := Fin 512
def words := DiskCovering.N24.Lower.B15.Circle.RadialData.radials.decode.getD #[]
def seeds := DiskCovering.N24.Lower.B15.Circle.RadialData.specialSeeds.decode.getD #[]
def extraWords := DiskCovering.N24.Lower.B15.Circle.RaisedData.networks.decode.getD #[]
def extraSeeds := DiskCovering.N24.Lower.B15.Circle.RaisedData.tangents.decode.getD #[]
attribute [irreducible] words seeds extraWords extraSeeds

def word (m : Trial) (n : ℕ) := if m.val < 8 then (words.getD (72*m.val+n) 0).toNat
  else (extraWords.getD (72*(m.val-8)+n) 0).toNat
def required (m : Trial) := word m 0
def tag (m : Trial) : Core := ⟨word m 1%39,by omega⟩
def price (m : Trial) : ℚ := (word m 2:ℚ)/(word m 3:ℚ)
def mass (m : Trial) (e : Rod) := word m (4+e.val)
def stiff (m : Trial) (p : Pair) := word m (44+p.val)
def weight (m : Trial) (p : Pair) : ℚ := (stiff m p:ℚ)/massScale
def checkNetwork (m : Trial) :=
  match runIndices order (net (rod (tag m)) (mass m)) with
  | none => false
  | some out=>decide (∀ i j : V,out i j=net portPair (stiff m) i j)
theorem networkChecks : ∀ m,checkNetwork m=true ∧ WellFormed (net (rod (tag m)) (mass m)) ∧
    ∑ e,mass m e≤massScale := by native_decide
def cell (k : Bin) : Radial.DirectPrice.Bin := ⟨8*k.val,by omega⟩
def coarse (k : Radial.DirectPrice.Bin) : Bin := ⟨k.val/8,by omega⟩
def lo (k : Bin) := Radial.DirectPrice.tmin (cell k)
def hi (k : Bin) : ℚ := (k.val+1:ℚ)*Radial.SevenGapData.cap/512
theorem grid : ∀ k : Radial.DirectPrice.Bin,
    lo (coarse k)≤Radial.DirectPrice.tmin k ∧ Radial.DirectPrice.high k≤hi (coarse k) := by native_decide

def rank (v : Index) := ∑ k : Fin 5,((v k).val + k.val).choose (k.val+1)
def reference (m : Trial) (v : Index) : Port → ℚ :=
  if 8 ≤ m.val then fun i =>
    (extraSeeds.getD (8*(792*(m.val-8)+rank v)+i.val) 0 : ℚ)/10000
  else
   let key:=792*m.val+rank v
   match (List.range (seeds.size/9)).find? (fun n=>decide (seeds.getD (9*n) (-1)=(key:Int))) with
   | none => fun _=>23/10
   | some n => fun i=>(seeds.getD (9*n+1+i.val) 0:ℚ)/10000
def co (v : Index) (p : Pair) : ℚ := 1-(chord p (count v p):ℚ)/(2*coeffScale)
def slope (m : Trial) (v : Index) (s : Port → ℚ) (i : Port) : ℚ :=
  ∑ p : Pair,
    let l := (pair p).1
    let r := (pair p).2
    (if i=l then weight m p*(s l-co v p*s r) else 0)+
    (if i=r then weight m p*(s r-co v p*s l) else 0)
def loss (m : Trial) (v : Index) := 2*∑ p,weight m p*max 0 (|co v p|-1)
def cost (q h : ℚ) (k : Bin) := 2*h*(if 0≤h then lo k else 3)-q*hi k
private def adjacent (i j : Bin) : Bin :=
  if i≤j then ⟨min 511 (i.val+1),by omega⟩ else ⟨i.val-1,by omega⟩

private def steps (i j : Bin) : ℚ := if i≤j then (j.val-i.val:ℕ) else (i.val-j.val:ℕ)

private theorem convex_grid : ∀ i j : Bin,
    steps i j*(lo (adjacent i j)-lo i) ≤ lo j-lo i ∧
    steps i j*(hi (adjacent i j)-hi i) = hi j-hi i := by native_decide

private def bestBin (q h : ℚ) : ℕ → Bin → Bin → Bin
  | 0,a,_ => a
  | d+1,a,b =>
    let m : Bin := ⟨(a.val+b.val)/2,by omega⟩
    let s : Bin := ⟨min 511 (m.val+1),by omega⟩
    if cost q h m ≤ cost q h s then bestBin q h d a m else bestBin q h d s b

@[no_expose] def search (q h : ℚ) := bestBin q h 9 0 511

def localMinimum (q h : ℚ) (i : Bin) := decide (
  cost q h i ≤ cost q h ⟨min 511 (i.val+1),by omega⟩ ∧
  cost q h i ≤ cost q h ⟨i.val-1,by omega⟩)

private theorem global_of_local {q h : ℚ} {i : Bin} (good : localMinimum q h i =true) (j : Bin) :
    cost q h i ≤ cost q h j := by
  have local' := of_decide_eq_true good
  have near : cost q h i ≤ cost q h (adjacent i j) := by
    unfold adjacent; split
    · exact local'.1
    · exact local'.2
  have non : 0≤steps i j := by unfold steps;split <;> positivity
  have ⟨r,a⟩:=convex_grid i j
  have ds:=mul_le_mul_of_nonneg_left near non
  have ar:=congrArg (q*·) a
  by_cases pos : 0≤h
  · simp only [cost,ite_eq_left pos] at ds ⊢
    have w:=mul_le_mul_of_nonneg_left r (show 0≤2*h by positivity)
    nlinarith only [ds,w,ar]
  · simp only [cost,ite_eq_right pos] at ds ⊢
    nlinarith only [ds,ar]

def minPay (q h : ℚ) :=
  let i:=search q h
  if localMinimum q h i then cost q h i
  else (List.finRange 512).foldr (fun k acc=>min (cost q h k) acc) (cost q h 0)
def need (m : Trial) : ℚ := 1-(15-(required m:ℚ))*Radial.SevenGapData.cap
def score (m : Trial) (v : Index) (s : Port → ℚ) :=
  (∑ i : Port,
    let h := slope m v s i
    minPay (price m) h-h*s i)-loss m v+price m*need m
def margin (m : Trial) (v : Index) : ℤ := DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.lower m 5 (DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.counts v)

def test (m : Trial) (v : Index) :=
  let s:=reference m v
  decide (0≤price m ∧ (∀ i, 2≤s i ∧ s i≤3) ∧ 1+(margin m v:ℚ)/100000≤score m v s)

set_option maxRecDepth 20000 in
private theorem sorted_cases : ∀ (m : Trial) (a b c d e : Port),
    a≤b → b≤c → c≤d → d≤e → test m (tuple a b c d e)=true := by native_decide

theorem priced (m : Trial) (v : Index) : ∃ s : Port → ℚ, 0≤price m ∧
    (∀ i,2≤s i ∧ s i≤3) ∧ 1+(margin m v:ℚ)/100000≤score m v s := by
  obtain ⟨ab,bc,cd,de⟩:=sorted_order v
  have tr:=sorted_cases m _ _ _ _ _ ab bc cd de
  have eq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4)=sorted v := by
    funext k; fin_cases k <;> rfl
  rw [eq] at tr
  have cn : count (sorted v)=count v := by
    funext p; exact ((sorted_perm v).filter _).length_eq.symm
  have hs : DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.counts (sorted v) = DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.counts v := by
    funext p
    let f := fun q : Port => if q = p then 1 else (0:ℕ)
    have eq := ((sorted_perm v).map f).sum_eq.symm
    change (∑ j, f (sorted v j)) = ∑ j, f (v j)
    simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_apply] using eq
  refine ⟨reference m (sorted v),?_⟩
  simpa only [test,decide_eq_true_eq,score,loss,slope,co,cn,margin,hs] using tr

private theorem fold_le {L : List Bin} {k : Bin} (h : k∈L) (f : Bin → ℚ) (c : ℚ) :
    L.foldr (fun a acc=>min (f a) acc) c≤f k := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minPay_le (q h : ℚ) (k : Bin) : minPay q h≤cost q h k :=
by
  change (if localMinimum q h (search q h) then cost q h (search q h)
    else (List.finRange 512).foldr (fun k acc=>min (cost q h k) acc) (cost q h 0)) ≤ cost q h k
  split
  · exact global_of_local (by assumption) k
  · exact fold_le (List.mem_finRange k) _ _

end DiskCovering.N24.Lower.B15.Circle.RadiusPrice
