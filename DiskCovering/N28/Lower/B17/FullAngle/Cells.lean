module

public import DiskCovering.N28.Lower.B17.FullAngle.Lines
public import DiskCovering.Energy.Graph.BoundaryResponse

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FullAngle
open Geometry.Basic (length)
open scoped BigOperators
abbrev I := Fin 17
abbrev E := Fin 136
abbrev ROD : ℚ := 10^12

structure Cut where
  left : I
  right : I
  cap : Int
  deriving Inhabited

def Cut.holds (r : Cut) (x : I → ℝ) : Prop := x r.right-x r.left ≤ (r.cap:ℝ)/(T:ℝ)
def Feasible (cs : List Cut) (x : I → ℝ) := ∀ c ∈ cs, c.holds x

def pathSum (cs : List Cut) (i j : I) : List Nat → Option Int
  | [] => if i=j then some 0 else none
  | k::ks => do
    let c ← cs[k]?
    if c.left != i then none else
      return c.cap + (← pathSum cs c.right j ks)

theorem path_sound {cs : List Cut} {x : I → ℝ} (hx : Feasible cs x)
    {i j : I} (ks : List Nat) {cap : Int} (h : pathSum cs i j ks=some cap) :
    x j-x i ≤ (cap:ℝ)/(T:ℝ) := by
  induction ks generalizing i cap with
  | nil =>
    by_cases e : i=j
    · subst j
      have hc : cap=0 := by simpa [pathSum] using h.symm
      simp [hc]
    · simp [pathSum,e] at h
  | cons k ks ih =>
    cases he : cs[k]? with
    | none => simp [pathSum,he] at h
    | some c =>
      by_cases hl : c.left=i
      · cases hp : pathSum cs c.right j ks with
        | none => simp [pathSum,he,hl,hp] at h
        | some v =>
          have hcap : c.cap+v=cap := by simpa [pathSum,he,hl,hp] using h
          have ha:=hx c (List.mem_of_getElem? he)
          have hb:=ih hp
          unfold Cut.holds at ha
          rw [hl] at ha
          rw [← hcap,Int.cast_add,add_div]
          linarith
      · simp [pathSum,he,hl] at h

def pairTable : Array (I × I) := ((List.finRange 17).flatMap fun i =>
  ((List.finRange 17).filter fun j => i.val<j.val).map fun j => (i,j)).toArray

def pair (e : E) : I × I := pairTable.getD e.val (0,0)
def zeroLine : Line := ⟨0,0,0,0⟩

structure Support where
  index : Nat
  reversePath : List Nat
  forwardPath : List Nat
  deriving Inhabited

def Support.line (s : Support) : Line := lines.getD s.index zeroLine
def supportOK (cs : List Cut) (e : E) (s : Support) : Bool :=
  let l:=s.line
  decide (s.index<lines.size ∧ pathSum cs (pair e).2 (pair e).1 s.reversePath=some (-(l.lo:Int)) ∧
    pathSum cs (pair e).1 (pair e).2 s.forwardPath=some (l.hi:Int))

theorem support_bound {cs : List Cut} {x : I → ℝ} (hx : Feasible cs x)
    (e : E) (s : Support) (ok : supportOK cs e s = true) :
    (s.line.offset:ℝ)+(s.line.slope:ℝ)*(x (pair e).2-x (pair e).1) ≤
      1-Real.cos (2*Real.pi*(x (pair e).2-x (pair e).1)) := by
  obtain ⟨hi,h₁,h₂⟩ : s.index<lines.size ∧
      pathSum cs (pair e).2 (pair e).1 s.reversePath=some (-(s.line.lo:Int)) ∧
      pathSum cs (pair e).1 (pair e).2 s.forwardPath=some (s.line.hi:Int) := of_decide_eq_true ok
  have hm : s.line ∈ lines.toList := by
    simp [Support.line,Array.getD_eq_getD_getElem?,hi]
  have hl:=path_sound hx s.reversePath h₁
  have hh:=path_sound hx s.forwardPath h₂
  apply line_lower (List.all_eq_true.mp lines_checked _ hm)
  · unfold Line.low
    push_cast at hl ⊢
    linarith
  · simpa [Line.high] using hh

structure Aff where
  constant : ℚ
  coeff : I → ℚ

def Aff.zero : Aff := ⟨0,fun _ => 0⟩
def Aff.plus (a b : Aff) : Aff := ⟨a.constant+b.constant,fun i => a.coeff i+b.coeff i⟩
def affineTerm (i j : I) (factor c m : ℚ) : Aff :=
  ⟨factor*c,fun k => (if k=j then factor*m else 0)-(if k=i then factor*m else 0)⟩
def combine (fs : List Aff) := fs.foldr Aff.plus Aff.zero
noncomputable def Aff.eval (a : Aff) (x : I → ℝ) := (a.constant:ℝ)+∑ i,(a.coeff i:ℝ)*x i

theorem term_eval (i j : I) (f c m : ℚ) (x : I → ℝ) :
    (affineTerm i j f c m).eval x = (f:ℝ)*((c:ℝ)+(m:ℝ)*(x j-x i)) := by
  simp only [Aff.eval, affineTerm, Rat.cast_mul, Rat.cast_sub, apply_ite (fun q : ℚ => (q : ℝ)),
    Rat.cast_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem plus_eval (a b : Aff) (x : I → ℝ) :
    (a.plus b).eval x = a.eval x+b.eval x := by
  simp [Aff.eval,Aff.plus,add_mul,Finset.sum_add_distrib]
  ring

theorem combine_eval (fs : List Aff) (x : I → ℝ) :
    (combine fs).eval x=(fs.map fun a => a.eval x).sum := by
  induction fs with
  | nil => simp [combine,Aff.zero,Aff.eval]
  | cons a fs ih =>
    change (a.plus (combine fs)).eval x=a.eval x+_
    rw [plus_eval, ih, ← List.sum_eq_foldr]

def Aff.floor (a : Aff) : ℚ := a.constant+∑ i, if i=0 then 0 else min 0 (a.coeff i)

theorem floor_le (a : Aff) {x : I → ℝ} (h0 : x 0=0) (hx : ∀ i, 0≤x i ∧ x i≤1) :
    (a.floor:ℝ) ≤ a.eval x := by
  unfold Aff.floor Aff.eval
  push_cast
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : i=0
  · subst i; simp [h0]
  · by_cases hc : 0≤a.coeff i
    · have hr : (0:ℝ)≤a.coeff i := by exact_mod_cast hc
      simpa [hz,min_eq_left hc,min_eq_left hr] using mul_nonneg hr (hx i).1
    · have hc' : (a.coeff i:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      simpa [hz,min_eq_right (le_of_not_ge hc),min_eq_right hc'] using mul_le_mul_of_nonpos_left (hx i).2 hc'

structure Leaf where
  supports : Array Support
  dual : List (Nat × Nat)

def Leaf.at (b : Leaf) (e : E) := b.supports.getD e.val default
def weight (c : Array Nat) (e : E) : ℚ := 2*(c.getD e.val 0:ℚ)/ROD

def primary (c : Array Nat) (b : Leaf) (e : E) : Aff :=
  let l := (b.at e).line
  affineTerm (pair e).1 (pair e).2 (weight c e) l.offset l.slope

def secondary (cs : List Cut) (v : Nat × Nat) : Aff :=
  let h := cs.getD v.1 default
  affineTerm h.left h.right ((v.2:ℚ)/P) (-(h.cap:ℚ)/T) 1

def price (cs : List Cut) (c : Array Nat) (b : Leaf) : Aff :=
  (combine (List.ofFn (primary c b))).plus (combine (b.dual.map (secondary cs)))

def leafOK (cs : List Cut) (c : Array Nat) (b : Leaf) (cost : ℚ) := decide (
  b.supports.size=136 ∧ (∀ e : E, supportOK cs e (b.at e)=true) ∧
  (∀ v ∈ b.dual, v.1<cs.length) ∧ cost<(price cs c b).floor)

noncomputable def chordCost (c : Array Nat) (x : I → ℝ) : ℝ :=
  ∑ e : E,(weight c e:ℝ)*(1-Real.cos (2*Real.pi*(x (pair e).2-x (pair e).1)))

private theorem dual_le (cs : List Cut) (ds : List (Nat × Nat)) (x : I → ℝ) (hx : Feasible cs x)
    (hi : ∀ v ∈ ds,v.1<cs.length) : (combine (ds.map (secondary cs))).eval x ≤ 0 := by
  rw [combine_eval,List.map_map]
  induction ds with
  | nil => simp
  | cons v vs ih =>
    let k := v.1
    have hk : k<cs.length := hi v List.mem_cons_self
    let h:=cs[k]
    have hg := hx h (List.getElem_mem hk)
    have he : cs.getD k default=h := by simp [List.getD_eq_getElem?_getD,h,hk]
    have hf (t : Nat × Nat) := fun (ht : t ∈ vs) => hi t (List.mem_cons_of_mem _ ht)
    have hh := ih hf
    have hd : (secondary cs v).eval x ≤ 0 := by
      unfold secondary
      rw [show cs.getD v.1 default=h from he,term_eval]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      unfold Cut.holds at hg
      push_cast
      linarith only [hg]
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    linarith only [hd,hh]

theorem leaf_sound {cs : List Cut} {c : Array Nat} {b : Leaf} {cost : ℚ} (ok : leafOK cs c b cost=true)
    {x : I → ℝ} (hx : Feasible cs x) (h0 : x 0=0) (hh : ∀ i,0≤x i ∧ x i≤1) :
    (cost:ℝ) < chordCost c x := by
  obtain ⟨_,hs,hd,hprice⟩ : b.supports.size=136 ∧ (∀ e : E, supportOK cs e (b.at e)=true) ∧
      (∀ v ∈ b.dual,v.1<cs.length) ∧ cost<(price cs c b).floor := of_decide_eq_true ok
  have h₁ := floor_le (price cs c b) h0 hh
  have h₂ : (combine (List.ofFn (primary c b))).eval x ≤ chordCost c x := by
    rw [combine_eval,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_le_sum
    intro e _
    change (primary c b e).eval x ≤ _
    rw [primary,term_eval]
    exact mul_le_mul_of_nonneg_left (support_bound hx e (b.at e) (hs e)) (by unfold weight ROD; positivity)
  have h₃ := dual_le cs b.dual x hx hd
  rw [price,plus_eval] at h₁
  exact (show (cost:ℝ)<((price cs c b).floor:ℝ) by exact_mod_cast hprice).trans_le
    (h₁.trans (by linarith only [h₂,h₃]))

inductive Tree where
  | leaf (b : Leaf)
  | split (i j : I) (t : Int) (l r : Tree)

def reverseCut (i j : I) (t : Int) : Cut := ⟨j,i,-t⟩
def testTree (c : Array Nat) (cost : ℚ) : List Cut → Tree → Bool
  | cs,.leaf b => leafOK cs c b cost
  | cs,.split i j t l r => testTree c cost (cs++[⟨i,j,t⟩]) l && testTree c cost (cs++[reverseCut i j t]) r

theorem tree_sound (tr : Tree) {c : Array Nat} {cost : ℚ} {cs : List Cut}
    (h : testTree c cost cs tr=true) {x : I → ℝ} (hx : Feasible cs x)
    (h0 : x 0=0) (hbox : ∀ i,0≤x i ∧ x i≤1) : (cost:ℝ)<chordCost c x := by
  induction tr generalizing cs with
  | leaf b => exact leaf_sound h hx h0 hbox
  | split i j t l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hb : x j-x i ≤ (t:ℝ)/(T:ℝ)
    · apply ihl hl
      intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact hx k hk
      · obtain rfl := List.mem_singleton.mp hk
        exact hb
    · apply ihr hr
      intro k hk
      rcases List.mem_append.mp hk with hk|hk
      · exact hx k hk
      · obtain rfl := List.mem_singleton.mp hk
        change x i-x j ≤ ((-t:Int):ℝ)/(T:ℝ)
        push_cast
        linarith only [lt_of_not_ge hb]

end DiskCovering.N28.Lower.B17.FullAngle
