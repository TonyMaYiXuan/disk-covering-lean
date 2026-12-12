module

public import DiskCovering.N25.Lower.B15.NonWheel.PathGeometry
public import DiskCovering.N25.Lower.B15.NonWheel.PriceModel

@[expose] public section

/-! Short graph paths and addition of phase differences share one
finite derivation. Each tightening carries the previously proved upper
bound which eliminates the complementary circular arc. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PathProgram
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior K9.Exterior.NineExterior.WindowReplay K9.Exterior.NineExterior.WindowFrame
open DiskCovering.N25.Lower.B15.NonWheel.PathGeometry

structure Bound where
  a : I
  b : I
  weight : Int

def zero : Bound := ⟨0,0,0⟩
def read : Nat → List Bound → Bound
  | _,[]=>zero
  | 0,v::_=>v
  | i+1,_::xs=>read i xs

inductive Op where
  | rise (a : I)
  | back (a : I)
  | add (first last : Nat)
  | reduce (prior : Nat) (p : Path)
  deriving Inhabited

def Op.eval (edges : Site→Site→Bool) (s : List Bound) : Op → Bound
  | .rise a=>⟨a,nextOuter a,ticks 0-seam a (nextOuter a)⟩
  | .back a=>⟨nextOuter a,a,seam a (nextOuter a)⟩
  | .add i j=>
    let l := read i s
    let r := read j s
    if l.b=r.a then ⟨l.a,r.b,l.weight+r.weight⟩ else zero
  | .reduce j p=>
    let prev := read j s
    if p.valid edges && decide (p.a=prev.a ∧ p.b=prev.b ∧
        prev.weight+seam p.a p.b≤scale-ticks p.cost) then
      ⟨p.a,p.b,ticks p.cost-seam p.a p.b⟩ else zero

def close (edges : Site→Site→Bool) (s : List Bound) : List Op → Bool
  | []=>let last := read 0 s; decide (last.a=last.b ∧ last.weight<0)
  | h::hs=>close edges (h.eval edges s::s) hs

abbrev Pair := Site × Site

def links (es : List Pair) (a b : Site) := decide (a=b ∨ (a,b)∈es ∨ (b,a)∈es)

structure Row where
  need : List Pair
  proof : List Op

def Row.valid (r : Row) : Bool := close (links r.need) [] r.proof

def Row.fires (r : Row) (m : K8.Annulus.EightAnnulus.Layout.Map) (w : Word) (t : Core) (tip : Option I) : Bool :=
  r.need.all (fun e=>DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph.edge w (fun a b=>decide (t.edge a b)) tip (m.apply e.1) (m.apply e.2))

noncomputable section

def Bound.holds (x : I→ℝ) (b : Bound) : Prop := x b.b-x b.a≤(b.weight:ℝ)

structure Semantics (edges : Site→Site→Bool) (x : I→ℝ) : Prop where
  lo : ∀a,0≤gap x a (nextOuter a)
  hi : ∀a,gap x a (nextOuter a)≤(ticks 0 : ℝ)
  path : ∀p : Path,p.valid edges=true →
    gap x p.a p.b≤(ticks p.cost:ℝ) ∨ (scale:ℝ)-(ticks p.cost:ℝ)<gap x p.a p.b

theorem zero_ok (x : I→ℝ) : zero.holds x := by simp [zero,Bound.holds]

theorem read_ok (x : I→ℝ) (s : List Bound) (ok : ∀v∈s,v.holds x) (j : Nat) : (read j s).holds x := by
  induction s generalizing j with
  | nil=>cases j <;> exact zero_ok x
  | cons v vs ih=>cases j with
    | zero=>exact ok v (by simp)
    | succ k=>exact ih (fun h hh=>ok h (List.mem_cons_of_mem _ hh)) k

theorem Op.sound {edges : Site→Site→Bool} {x : I→ℝ} (physical : Semantics edges x)
    (s : List Bound) (ok : ∀v∈s,v.holds x) (op : Op) : (op.eval edges s).holds x := by
  cases op with
  | rise a=>
    have v := physical.hi a
    change x (nextOuter a)-x a≤((ticks 0-seam a (nextOuter a):Int):ℝ)
    rw [Int.cast_sub,seam_eq]; dsimp only [gap] at v; linarith only [v]
  | back a=>
    have v := physical.lo a
    change x a-x (nextOuter a)≤(seam a (nextOuter a):ℝ)
    rw [seam_eq]; dsimp only [gap] at v; linarith only [v]
  | add i j=>
    have l := read_ok x s ok i; have r := read_ok x s ok j
    dsimp only [Op.eval]
    split_ifs with bound
    · dsimp only [Bound.holds] at l r ⊢
      rw [bound] at l; push_cast; linarith only [l,r]
    · exact zero_ok x
  | reduce i p=>
    dsimp only [Op.eval]
    split_ifs with test
    · obtain ⟨real,num⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨a,b,cost⟩ := of_decide_eq_true num
      have h := read_ok x s ok i
      dsimp only [Bound.holds] at h ⊢
      rw [←a,←b] at h
      have price : ((read i s).weight:ℝ)+(seam p.a p.b:ℝ)≤(scale:ℝ)-(ticks p.cost:ℝ) := by exact_mod_cast cost
      have disj := physical.path p real
      dsimp only [gap] at disj
      rw [Int.cast_sub,seam_eq] at ⊢
      rw [seam_eq] at price
      rcases disj with l|r
      · linarith only [l]
      · linarith only [r,h,price]
    · exact zero_ok x

theorem close_false {edges : Site→Site→Bool} {x : I→ℝ} (physical : Semantics edges x)
    (s : List Bound) (ok : ∀v∈s,v.holds x) (program : List Op) : close edges s program=false := by
  induction program generalizing s with
  | nil=>
    have h := read_ok x s ok 0
    apply decide_eq_false
    rintro ⟨eqn,neg⟩
    dsimp only [Bound.holds] at h
    rw [eqn,sub_self] at h
    exact (not_lt_of_ge h) (by exact_mod_cast neg)
  | cons op ops ih=>
    apply ih
    intro v mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact op.sound physical s ok
    · exact ok v rest

theorem forbidden_if {ρ : ℝ} {C : Prepared25 ρ} {w : Word} {T : SparseOriginal C w}
    (_ : K9.Exterior.NineExterior.FanBook.Book C T) (r : Row) (m : K8.Annulus.EightAnnulus.Layout.Map) (checked : r.valid=true)
    (edges : ∀a b,(a,b)∈r.need → K8.Annulus.EightAnnulus.Touch C (T.site (m.apply a)) (T.site (m.apply b))) : False := by
  obtain ⟨outer,number⟩ := T.order
  let Q := place T m
  let frame := compose outer m.owners
  have coord (i : I) : (Q.ownerIndex i).val=frame.index i.val :=
    (number (image m.owners i)).trans (compose_index outer m.owners i).symm
  let x := K9.Exterior.NineExterior.NormalizedWindows.angles C T.count frame
  have real (a b : Site) (yes : links r.need a b=true) : K8.Annulus.EightAnnulus.Touch C (Q.site a) (Q.site b) := by
    obtain eqn|here|opposite := of_decide_eq_true yes
    · exact Or.inl (congrArg Q.site eqn)
    · exact edges _ _ here
    · exact (edges _ _ opposite).elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
  have physical : Semantics (links r.need) x := by
    refine ⟨fun a=>K9.Exterior.NineExterior.NormalizedWindows.gap_nonneg C T.count frame a _,?_,fun p=>DiskCovering.N25.Lower.B15.NonWheel.PathGeometry.dichotomy Q frame coord p _ real⟩
    intro a
    let m := K9.Exterior.NineExterior.NormalizedWindows.switches frame
    let u := original C T.count (start m a (nextOuter a))
    let v := original C T.count (stop m a (nextOuter a))
    have unit : width a (nextOuter a)=1 := by
      change width a (a+1)=1
      have := a.isLt
      simp only [width,Fin.val_add]
      split_ifs <;> omega
    have ww : width u v=1 := by
      simpa only [u,v,width,original,Fin.val_cast,T.count] using (width_change m a (nextOuter a)).trans unit
    dsimp only [x]
    rw [K9.Exterior.NineExterior.NormalizedWindows.gap_original,ticks_eq]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(scale:ℝ) by norm_num [scale])
    simpa only [ww,Nat.cast_one,one_mul] using turn_le C u v
  have bad := close_false physical [] (by simp) r.proof
  change close (links r.need) [] r.proof=true at checked
  rw [bad] at checked
  contradiction

end
end DiskCovering.N25.Lower.B15.NonWheel.PathProgram
