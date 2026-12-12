module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual
public import DiskCovering.Exact.Interval.GapAngleBox
public import DiskCovering.Energy.Analytic.QuadraticSimplex
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Simplex.SimplexCopositive
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual
meta import DiskCovering.Energy.Simplex.SimplexCopositive

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof
open Root (upperRadiusQ)
open NineAnnulus.Chart DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange Exact.Interval Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget
open scoped BigOperators

abbrev I:=Fin 17
abbrev Pair:={p : I×I // p.1<p.2}
def pairList : List Pair:=(List.finRange 17).flatMap fun i=>(List.finRange 17).filterMap fun j=>
  if h:i<j then some ⟨(i,j),h⟩ else none
theorem pair_list_ok : pairList.Nodup ∧ pairList.toFinset=Finset.univ:=by native_decide
structure Row where
  re : ℤ
  im : ℤ
  eta : ℚ
  tree : Tree
  deriving Inhabited
structure Certificate where
  rods : Array ℕ
  outside : ℕ
  inside : ℕ
  diagonal : Array ℤ
  ref : Array ℚ
  scales : Array ℕ
  target : ℚ
  pairs : Array Row
  matrix : Array (Array ℤ)

def cap : ℚ:=11/25
def coord (c : Certificate) (i : I) := c.ref.getD i.val 0
def slot (e : Pair) := e.val.1.val*(33-e.val.1.val)/2+e.val.2.val-e.val.1.val-1
def row (c : Certificate) (e : Pair) := c.pairs.getD (slot e) default
def cosWeight (c : Certificate) (e : Pair) : ℚ:=(row c e).re/2^30
def sinWeight (c : Certificate) (e : Pair) : ℚ:=-((row c e).im:ℚ)/2^30
def anchor (c : Certificate) (e : Pair):=coord c e.val.2-coord c e.val.1
def trace (c : Certificate) : ℚ:=∑i : I,(c.diagonal.getD i.val 0:ℚ)/2^30
def delta (e : Pair) := e.val.2.val-e.val.1.val
def hits (e : Pair) (p : I) := e.val.1.val≤p.val ∧ p.val<e.val.2.val
instance (e p) : Decidable (hits e p):=by unfold hits;infer_instance
def circle : Exact.Interval.GapAngleBox 17:=⟨fun _=>0,fun _=>cap⟩
def window (e : Pair) : ℚ×ℚ:=Exact.Interval.GapAngleBox.pairSegmentBounds circle (2*Energy.Analytic.GapSimplex.piLower) (2*Energy.Analytic.GapSimplex.piUpper) e.val.1.val e.val.2.val
def slack : Bounds:=⟨17*cap-2*Energy.Analytic.GapSimplex.piUpper,17*cap-2*Energy.Analytic.GapSimplex.piLower⟩
def displacement (c : Certificate) (e : Pair) (p : I) : Bounds :=
  addBounds (pointBounds ((delta e:ℚ)*cap-anchor c e)) (if hits e p then negBounds slack else pointBounds 0)
def field (c : Certificate) (e : Pair) (derivative : Bool) : Bounds :=
  if derivative then evalBox (sinWeight c e) (-(cosWeight c e)) (anchor c e)
  else evalBox (cosWeight c e) (sinWeight c e) (anchor c e)
def polarLower (value slope : Bounds) (eta : ℚ) (p q : Bounds) : ℚ :=
  2*value.lo+(mulBounds slope (addBounds p q)).lo+(scaleBounds (mulBounds p q) eta).lo
def coeff (c : Certificate) (k l : I) : ℚ:=
  trace c-c.target+∑e : Pair,polarLower (field c e false) (field c e true) (row c e).eta (displacement c e k) (displacement c e l)
def matrix (c : Certificate) (k l : I) : ℚ:=((c.matrix.getD k.val #[]).getD l.val 0:ℚ)/2^26
def options (c : Certificate) (e : Pair):=let w:=window e
  decide (-7≤w.1 ∧ w.1≤anchor c e ∧ anchor c e≤w.2 ∧ w.2≤7) &&
  DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange.check (-(cosWeight c e)) (-(sinWeight c e)) (row c e).eta w.1 w.2 (row c e).tree
def price (c : Certificate) : Price:=⟨128,c.rods,Array.replicate 17 0,c.outside,c.inside⟩
def entries (c : Certificate) : List (Classification.UnifiedKernels.OriginalTerms.Entry 69):=
  (List.ofFn (fun j : I=>⟨pin j,pin j,(c.diagonal.getD j.val 0:ℚ)/2^30,0⟩)) ++
    pairList.map fun e=>⟨pin e.val.1,pin e.val.2,cosWeight c e,-sinWeight c e⟩

def coeffCheck (c : Certificate) : Bool:=
  let cached:=pairList.map fun e=>
    (field c e false,field c e true,(row c e).eta,Array.ofFn (displacement c e))
  decide (∀k l : I,matrix c k l ≤ trace c-c.target+
    (cached.map (fun (a,b,h,z)=>polarLower a b h (z.getD k.val (pointBounds 0)) (z.getD l.val (pointBounds 0)))).sum)
def accept (c : Certificate):=(decide (c.rods.size=112 ∧ c.pairs.size=136 ∧ c.diagonal.size=17) &&
    Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ c.target (system (word DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual.angular) (price c)) (Classification.UnifiedKernels.OriginalTerms.blockTerms (entries c))) &&
  (decide (∀e,options c e=true) && (coeffCheck c &&
    Energy.Simplex.SimplexCopositive.check (matrix c) (fun k=>(c.scales.getD k.val 0:ℚ))))

theorem sum_list {R : Type*} [AddCommMonoid R] (f : Pair→R) :
    (pairList.map f).sum=∑x,f x:=by
  have step (l : List Pair) (h : l.Nodup) : (l.map f).sum=∑x∈l.toFinset,f x:=by
    induction l with
    | nil=>simp
    | cons a l ih=>
      have hh:=List.nodup_cons.mp h
      simp [ih hh.2,hh.1]
  simpa only [pair_list_ok.2] using step pairList pair_list_ok.1

theorem coeff_le (c : Certificate) (ok : coeffCheck c=true) (i j : I) : matrix c i j≤coeff c i j:=by
  unfold coeffCheck at ok
  generalize hcached : (pairList.map fun e => (field c e false, field c e true, (row c e).eta, Array.ofFn (displacement c e))) = cached at ok
  have h := (of_decide_eq_true ok) i j
  rw [←hcached] at h
  simpa [coeff,List.map_map,Function.comp_apply,sum_list] using h

theorem polar_le (c : Certificate) (e : Pair) (ha : |anchor c e|≤7) (i j : I) (z : I→ℝ)
    (hz : ∀k,Contains (displacement c e k) (z k)) :
    (polarLower (field c e false) (field c e true) (row c e).eta (displacement c e i) (displacement c e j):ℝ)≤
      Energy.Analytic.QuadraticSimplex.polar z (2*eval (cosWeight c e) (sinWeight c e) (anchor c e))
      (2*eval (sinWeight c e) (-(cosWeight c e):ℚ) (anchor c e)) (row c e).eta i j:=by
  have v:=value_mem (cosWeight c e) (sinWeight c e) _ ha
  have s:=value_mem (sinWeight c e) (-(cosWeight c e)) _ ha
  have lin:=(mulBounds_contains s (addBounds_contains (hz i) (hz j))).1
  have quad:=(scaleBounds_contains (mulBounds_contains (hz i) (hz j)) (row c e).eta).1
  simp only [polarLower,field,ite_true,Bool.false_eq_true,ite_false,Energy.Analytic.QuadraticSimplex.polar];push_cast at lin ⊢
  nlinarith only [v.1,lin,quad]

end DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof
