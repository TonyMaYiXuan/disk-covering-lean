module

public import DiskCovering.N29.Lower.B17.SecondCycleModel

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondFrontier
structure Edge where
  start : Pin
  stop : Pin
  path : List Nat
  cap : ℚ
  carry : ℤ
  price : ℚ
  deriving DecidableEq,Inhabited

def peak (e : Edge) : ℚ := coarse e.start.ref e.stop.ref+eps e.start.inside+eps e.stop.inside
def test (w : List Int) (a b : Bool) (e : Edge) : Bool :=
  pinTest w a b e.start && pinTest w a b e.stop && (if e.path.isEmpty then decide (peak e≤e.price) else
    pathTest (graph w a b) e.start.key e.stop.key e.path &&
    arcTest e.start.inside e.stop.inside (e.path.length-1) e.cap &&
    decide (peak e+e.cap<(e.carry:ℚ)+1 ∧ min (peak e) (e.cap+(e.carry:ℚ))≤e.price))

def cycleTest (w : List Int) (a b : Bool) (es : List Edge) :=
  es.all (test w a b) && decide ((es.map Edge.start).Perm (es.map Edge.stop) ∧ (es.map Edge.price).sum<0)

noncomputable section
def angle {w : List Int} {a b : Bool} (M : Model w a b) (s : Pin) : ℝ :=
  if h : pinTest w a b s=true then (pin_sound M s h).choose else 0

theorem angle_spec {w : List Int} {a b : Bool} (M : Model w a b) (s : Pin) (valid : pinTest w a b s=true) :
    M.z s.key=vsmul (radiusOf s.inside:ℝ) (Geometry.UnitDiskVoronoi.boundaryPoint (angle M s)) ∧
    |angle M s-M.u s.ref|≤(eps s.inside:ℝ) := by simpa [angle,valid] using (pin_sound M s valid).choose_spec

theorem edge_sound {w : List Int} {a b : Bool} (M : Model w a b) (e : Edge) (valid : test w a b e=true) :
    angle M e.stop-angle M e.start≤(e.price:ℝ) := by
  obtain ⟨pins,route⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp pins
  obtain ⟨lpos,lb⟩ := angle_spec M e.start ls
  obtain ⟨rpos,rb⟩ := angle_spec M e.stop rs
  have middle := reference_bound M.phases e.start.ref e.stop.ref
  have top : angle M e.stop-angle M e.start≤(peak e:ℝ) := by
    simp only [peak,Rat.cast_add];linarith only [middle,(abs_le.mp lb).1,(abs_le.mp rb).2]
  split at route
  next _ => exact top.trans (by exact_mod_cast of_decide_eq_true route)
  next _ =>
    obtain ⟨cert,bud⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨path,cosine⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨low,high⟩ := of_decide_eq_true bud
    exact lifted_bound e.carry top (modulo_bound cosine lpos rpos (rod_path M path)) low high

theorem impossible {w : List Int} {a b : Bool} (M : Model w a b) (es : List Edge)
    (valid : cycleTest w a b es=true) : False := by
  obtain ⟨rows,budget⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨same,negative⟩ := of_decide_eq_true budget
  have total (xs : List Edge) (valid : xs.all (test w a b)=true) :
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
end DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
