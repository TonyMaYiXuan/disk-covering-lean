module

public import DiskCovering.N29.Lower.B17.VariablePins

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
structure Edge where
  start : Station
  stop : Station
  path : List Nat
  cap : ℚ
  carry : ℤ
  price : ℚ
  deriving DecidableEq,Inhabited

def peak (e : Edge) : ℚ := coarse e.start.reference e.stop.reference+e.start.allowance+e.stop.allowance
def edgeTest (w : List (Nat×Nat)) (e : Edge) : Bool :=
  anchorTest w e.start && anchorTest w e.stop && (if e.path.isEmpty then decide (peak e≤e.price) else
    pathTest w e.start.key e.stop.key e.path &&
    test e.start.grade e.stop.grade (e.path.length-1) e.cap &&
    decide (peak e+e.cap<(e.carry:ℚ)+1 ∧ min (peak e) (e.cap+(e.carry:ℚ))≤e.price))

def cycleTest (w : List (Nat×Nat)) (es : List Edge) :=
  es.all (edgeTest w) && decide ((es.map Edge.start).Perm (es.map Edge.stop) ∧ (es.map Edge.price).sum<0)

noncomputable section
def angle {w : List (Nat×Nat)} (M : Original w) (s : Station) : ℝ :=
  if h : anchorTest w s=true then (station M s h).2.choose else 0

theorem angle_spec {w : List (Nat×Nat)} (M : Original w) (s : Station) (valid : anchorTest w s=true) :
    place M s.key=vsmul (length (place M s.key)) (Geometry.UnitDiskVoronoi.boundaryPoint (angle M s)) ∧
    |angle M s-M.phase s.reference|≤(s.allowance:ℝ) := by simpa [angle,valid] using (station M s valid).2.choose_spec

theorem edge_sound {w : List (Nat×Nat)} (M : Original w) (e : Edge) (valid : edgeTest w e=true) :
    angle M e.stop-angle M e.start≤(e.price:ℝ) := by
  obtain ⟨pins,route⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp pins
  obtain ⟨lpos,lb⟩ := angle_spec M e.start ls
  obtain ⟨rpos,rb⟩ := angle_spec M e.stop rs
  have middle := reference_bound M.winding e.start.reference e.stop.reference
  have top : angle M e.stop-angle M e.start≤(peak e:ℝ) := by
    simp only [peak,Rat.cast_add];linarith only [middle,(abs_le.mp lb).1,(abs_le.mp rb).2]
  split at route
  next _ => exact top.trans (by exact_mod_cast of_decide_eq_true route)
  next _ =>
    obtain ⟨cert,bud⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨path,cosine⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨low,high⟩ := of_decide_eq_true bud
    exact lifted_bound e.carry top (modulo cosine (station M e.start ls).1 (station M e.stop rs).1 lpos rpos (short M path)) low high

theorem impossible {w : List (Nat×Nat)} (M : Original w) (es : List Edge)
    (valid : cycleTest w es=true) : False := by
  obtain ⟨rows,budget⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨same,negative⟩ := of_decide_eq_true budget
  have total (xs : List Edge) (valid : xs.all (edgeTest w)=true) :
      ((xs.map Edge.stop).map (angle M)).sum≤((xs.map Edge.start).map (angle M)).sum+((xs.map Edge.price).sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp valid
      have e := edge_sound M x first
      have g := ih last
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      linarith only [e,g]
  have v := total es rows
  rw [(same.map (angle M)).sum_eq] at v
  have neg : (((es.map Edge.price).sum:ℚ):ℝ)<0 := by exact_mod_cast negative
  linarith only [v,neg]
end
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
