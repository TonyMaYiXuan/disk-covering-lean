module

public import DiskCovering.N27.Lower.B17.Area17.Tangent
public import DiskCovering.N27.Lower.B17.Area.Block002
public import DiskCovering.N27.Lower.B17.Area.Block003

import DiskCovering.N27.Lower.B17.Area17.MountCheck
meta import DiskCovering.N27.Lower.B17.Area17.MountCheck

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Tangent

open PhaseClosure Area

structure Branch where
  priced : Priced
  pure : Bool
  localFaces : List (Nat×Nat)
  lines : List Line
  deriving DecidableEq, Repr

def Branch.mount (b : Branch) : Mount :=
  let m := sectorMount b.priced.shape.word b.pure
  ⟨false,m.ports++(b.localFaces.map (fun u => Port.fan u.1 u.2)).toArray⟩

def Branch.allFans (b : Branch) := extra b.priced.shape.word b.pure ++ b.localFaces

def unitFan (w : List Nat) (u : Nat×Nat) : Bool :=
  decide (u.1<w.length ∧ w.getD u.1 0=1 ∧ u.2=0)

structure Clause where
  word : List Nat
  demands : List (Nat×Nat)
  deriving DecidableEq, Repr

def Branch.clause (b : Branch) : Clause :=
  ⟨b.priced.shape.word,b.allFans.filter (fun u => !unitFan b.priced.shape.word u)⟩

def bank := HermitianRows.join [Signed17.Block000.certified,Signed17.Block001.certified,
  Signed17.Block002.certified,Signed17.Block003.certified]

def systems := bank.val.toArray

def accepts (b : Branch) : Bool :=
  let s := b.priced.shape
  match systems[b.priced.key]? with
  | none => false
  | some (k,sys) => decide
      (k=b.priced.key ∧ b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
       4≤s.word.length ∧ Account s.word ∧ b.mount.Binds s s.word b.allFans ∧
       ∀ a∈b.lines,a.Matches s b.mount)

@[noinline, no_expose] def checkRowsOn (rows : Array (Nat × Hermitian.System 80))
    (xs : List Branch) : Bool :=
  xs.all fun b =>
    let s := b.priced.shape
    let m := b.mount
    match rows[b.priced.key]? with
    | none => false
    | some (k, sys) =>
      decide (k = b.priced.key ∧
        b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
        4 ≤ s.word.length ∧ Account s.word) &&
      m.checkBinding s s.word b.allFans [] &&
      b.lines.all (fun a => decide (a.Matches s m))

theorem checkRowsOn_eq (xs : List Branch) : checkRowsOn systems xs = xs.all accepts := by
  unfold checkRowsOn
  apply congrArg (fun test : Branch → Bool => xs.all test)
  funext b
  cases h : systems[b.priced.key]? with
  | none => simp [accepts, h]
  | some pair =>
    rcases pair with ⟨k, sys⟩
    apply Bool.eq_iff_iff.mpr
    simp [accepts, h, Mount.checkBinding_eq_true, List.all_eq_true, and_assoc]

def Blocks (c : Clause) : Prop :=
  ∀ {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C), C.ownerCycle.count=17 →
  c.word=P.word → (∀ u∈c.demands,HasSpoke P u.1 u.2) → False

theorem sound (b : Branch) (h : accepts b=true) : Blocks b.clause := by
  let s := b.priced.shape
  cases hsys : systems[b.priced.key]? with
  | none => simp [accepts,hsys] at h
  | some row =>
    rcases row with ⟨key,sys⟩
    obtain ⟨_,algebra,hk,ha,hm,hl⟩ := (of_decide_eq_true (by simpa [accepts,hsys,s] using h) :
      key=b.priced.key ∧ b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
      4≤s.word.length ∧ Account s.word ∧ b.mount.Binds s s.word b.allFans ∧ ∀ a∈b.lines,a.Matches s b.mount)
    have member : (key,sys)∈bank.val := by simpa [systems] using Array.mem_of_getElem? hsys
    intro R C P hc hw actual
    change s.word=P.word at hw
    have all (u) (hu : u∈b.allFans) : HasSpoke P u.1 u.2 := by
      by_cases unit : unitFan s.word u=true
      · obtain ⟨hj,hd,ht⟩ := (of_decide_eq_true unit : u.1<s.word.length ∧ s.word.getD u.1 0=1 ∧ u.2=0)
        rw [ht]
        exact unit_spoke P hc u.1 (hw ▸ hj) (hw ▸ hd)
      · have hu0 : unitFan s.word u = false := Bool.eq_false_of_not_eq_true unit
        exact actual _ (List.mem_filter.mpr ⟨hu,by
          change (!unitFan s.word u) = true
          simp [hu0]⟩)
    let m := b.mount
    have placed := placed_extended s P.word m b.allFans (by simpa only [hw] using hm) (original P hc)
      (fun u hu => fan_price P hc u (all u hu)) (fun _ _ v => actual_sector_area P hc v)
    exact row_with_extra b.priced sys (bank.property _ member) _ _ algebra _
      C.coveringRadius C.radius_nonneg C.below_upper.le placed
      (total_pay P hc (hw ▸ hk) (hw ▸ ha) s hw m b.lines hl)

abbrev Checked := {cs : List Clause // ∀ c∈cs, Blocks c}

def checked (xs : List Branch) (h : xs.all accepts=true) : Checked := by
  refine ⟨xs.map Branch.clause,?_⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact sound b (List.all_eq_true.mp h b hb)

def join (ls : List Checked) : Checked := by
  refine ⟨ls.flatMap Subtype.val,?_⟩
  intro c hc
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hc
  exact g.property c h

end DiskCovering.N27.Classification.Area17.Tangent
