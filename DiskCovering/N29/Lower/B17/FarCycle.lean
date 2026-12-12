module

public import DiskCovering.N29.Lower.B17.FarPin

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
open Geometry.Basic (length vsmul)
open DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
def edgeTest (w : List (Nat×Nat)) (far : Nat) (e : Edge) : Bool :=
  checkPin w far e.start && checkPin w far e.stop && (if e.path.isEmpty then decide (peak e≤e.price) else
    DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric.pathTest w e.start.key e.stop.key e.path &&
    test e.start.grade e.stop.grade (e.path.length-1) e.cap &&
    decide (peak e+e.cap<(e.carry:ℚ)+1 ∧ min (peak e) (e.cap+(e.carry:ℚ))≤e.price))

def certified (w : List (Nat×Nat)) (far : Nat) (es : List Edge) :=
  es.all (edgeTest w far) && decide ((es.map VariableRadius.Edge.start).Perm (es.map VariableRadius.Edge.stop) ∧ (es.map VariableRadius.Edge.price).sum<0)

noncomputable section
def potential {w : List (Nat×Nat)} {far : Nat} (M : Model w far) (s : Station) : ℝ :=
  if h : checkPin w far s=true then (phase M s h).2.choose else 0

theorem angle_spec {w : List (Nat×Nat)} {far : Nat} (M : Model w far) (s : Station) (valid : checkPin w far s=true) :
    place M.toOriginal s.key=vsmul (length (place M.toOriginal s.key)) (Geometry.UnitDiskVoronoi.boundaryPoint (potential M s)) ∧
    |potential M s-M.phase s.reference|≤(s.allowance:ℝ) := by simpa [potential,valid] using (phase M s valid).2.choose_spec

theorem edge_sound {w : List (Nat×Nat)} {far : Nat} (M : Model w far) (e : Edge) (valid : edgeTest w far e=true) :
    potential M e.stop-potential M e.start≤(e.price:ℝ) := by
  obtain ⟨pins,route⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp pins
  obtain ⟨lpos,lb⟩ := angle_spec M e.start ls
  obtain ⟨rpos,rb⟩ := angle_spec M e.stop rs
  have middle := DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric.reference_bound M.winding e.start.reference e.stop.reference
  have top : potential M e.stop-potential M e.start≤(peak e:ℝ) := by
    simp only [peak,Rat.cast_add];linarith only [middle,(abs_le.mp lb).1,(abs_le.mp rb).2]
  split at route
  next _ => exact top.trans (by exact_mod_cast of_decide_eq_true route)
  next _ =>
    obtain ⟨cert,bud⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨path,cosine⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨low,high⟩ := of_decide_eq_true bud
    exact DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric.lifted_bound e.carry top (modulo cosine (phase M e.start ls).1 (phase M e.stop rs).1 lpos rpos (short M.toOriginal path)) low high

theorem impossible {w : List (Nat×Nat)} {far : Nat} (M : Model w far) (es : List Edge)
    (valid : certified w far es=true) : False := by
  obtain ⟨rows,budget⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨same,negative⟩ := of_decide_eq_true budget
  have total (xs : List Edge) (valid : xs.all (edgeTest w far)=true) :
      ((xs.map VariableRadius.Edge.stop).map (potential M)).sum≤((xs.map VariableRadius.Edge.start).map (potential M)).sum+((xs.map VariableRadius.Edge.price).sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp valid
      have e := edge_sound M x first
      have g := ih last
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      linarith only [e,g]
  have v := total es rows
  rw [(same.map (potential M)).sum_eq] at v
  have neg : (((es.map VariableRadius.Edge.price).sum:ℚ):ℝ)<0 := by exact_mod_cast negative
  linarith only [v,neg]
end
end DiskCovering.N29.Lower.B17.B17Unit22.FarCycle
