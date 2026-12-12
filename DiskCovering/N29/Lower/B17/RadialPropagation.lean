module

public import DiskCovering.N29.Lower.B17.RadialCycle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation
open Geometry.Basic (length length_nonneg)
open DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
structure Wall where
  key : Nat
  level : ℚ
  lower : Bool
  deriving Inhabited,DecidableEq
def Wall.flip (w : Wall) : Wall := {w with lower:=!w.lower}
def Wall.cut (w : Wall) : Cut := ⟨w.key,if w.lower then ⟨w.level,outerRadius⟩ else ⟨0,w.level⟩⟩
def Holds {G : List (Nat×Nat)} (M : Model G) (w : Wall) : Prop :=
  if w.lower then (w.level:ℝ)≤length (place M.toOriginal w.key) else length (place M.toOriginal w.key)≤(w.level:ℝ)
def Assumed {G : List (Nat×Nat)} (M : Model G) (xs : List Wall) : Prop := ∀ z∈xs,Holds M z

theorem reverse_of_false {G : List (Nat×Nat)} (M : Model G) (x : Wall) (fail : ¬Holds M x) : Holds M x.flip := by
  obtain ⟨k,v,b⟩ := x
  cases b <;> simp [Holds,Wall.flip] at fail ⊢ <;> exact le_of_lt fail

theorem toward_cut {G : List (Nat×Nat)} (M : Model G) (x : Wall) (paid : Holds M x) :
    Inside x.cut.bounds (length (place M.toOriginal x.cut.key)) := by
  obtain ⟨k,v,b⟩ := x
  cases b
  · exact ⟨by simpa [Wall.cut] using length_nonneg (place M.toOriginal k),paid⟩
  · refine ⟨paid,?_⟩
    change length (place M.toOriginal k)≤(outerRadius:ℝ)
    rw [show (outerRadius:ℝ)=Q by norm_num [outerRadius,Q]]
    exact M.wall k

structure Refutation where
  assumptions : List Wall
  family : Family
  deriving Inhabited
def verified (book : List Tariff) (r : Refutation) := check (r.assumptions.map Wall.cut) book r.family
def available (w : List Int) (ctx : List Wall) (r : Refutation) :=
  supports w r.family && r.assumptions.all (fun a=>decide (a∈ctx))
structure Action where
  receipt : Nat
  keep : Option Wall
  deriving Inhabited

def run (w : List Int) (bank : Array Refutation) : List Wall→List Action→Bool
  | _,[]=> false
  | ctx,a::next=> match bank[a.receipt]?,a.keep with
    | none,_=>false
    | some r,none=>available w ctx r
    | some r,some u=>available w (u.flip::ctx) r && run w bank (u::ctx) next

theorem cell {w : List Int} (M : Model (rods faces w)) (book : List Tariff) (tariffs : book.all good=true)
    (r : Refutation) (paid : verified book r=true) (ctx : List Wall) (seen : available w ctx r=true) (real : Assumed M ctx) : False := by
  obtain ⟨graph,contains⟩ := Bool.and_eq_true_iff.mp seen
  refine exclude M graph _ ?_ book tariffs paid
  intro c mem
  obtain ⟨a,used,rfl⟩ := List.mem_map.mp mem
  exact toward_cut M a (real a (of_decide_eq_true (List.all_eq_true.mp contains a used)))

theorem impossible {w : List Int} (M : Model (rods faces w)) (book : List Tariff) (tariffs : book.all good=true)
    (bank : Array Refutation) (checks : bank.toList.all (verified book)=true)
    (ctx : List Wall) (real : Assumed M ctx) (commands : List Action) (ok : run w bank ctx commands=true) : False := by
  induction commands generalizing ctx with
  | nil => simp only [run,Bool.false_eq_true] at ok
  | cons a xs ih =>
    cases get : bank[a.receipt]? with
    | none => simp only [run,get,Bool.false_eq_true] at ok
    | some r =>
      have mem := Array.mem_of_getElem? get
      have pass := List.all_eq_true.mp checks r (by simpa using mem)
      cases goal : a.keep with
      | none =>
        simp only [run,get,goal] at ok
        exact cell M book tariffs r pass ctx ok real
      | some k =>
        simp only [run,get,goal] at ok
        obtain ⟨charge,more⟩ := Bool.and_eq_true_iff.mp ok
        have h : Holds M k := by
          by_contra fail
          apply cell M book tariffs r pass (k.flip::ctx) charge
          intro z hz
          rcases List.mem_cons.mp hz with same|past
          · subst z;exact reverse_of_false M k fail
          · exact real z past
        refine ih (k::ctx) ?_ more
        intro z hz
        rcases List.mem_cons.mp hz with same|past
        · subst z;exact h
        · exact real z past
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox.Propagation
