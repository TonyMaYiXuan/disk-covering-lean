module

public import DiskCovering.N29.Lower.B17.RadialDomain
public import DiskCovering.N29.Lower.B17.VariableFamily

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
open Geometry.Basic (length length_vsub_swap vsmul)
open DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
def edge (G : List (Nat×Nat)) (cs : List Cut) (book : List Tariff) (e : Edge) : Bool :=
  pin G cs book e.start && pin G cs book e.stop && (if e.path.isEmpty then decide (peak e≤e.price) else
    pathTest G e.start.key e.stop.key e.path &&
    quoted book (band e.start.key e.start.grade cs) (band e.stop.key e.stop.grade cs) (e.path.length-1) e.cap &&
    decide (peak e+e.cap<(e.carry:ℚ)+1 ∧ min (peak e) (e.cap+(e.carry:ℚ))≤e.price))

def check (cs : List Cut) (book : List Tariff) (f : Family) :=
  f.cycle.all (edge f.legs cs book) && decide
      ((f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.start).Perm (f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.stop) ∧ (f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.price).sum<0)

noncomputable section
variable {G : List (Nat×Nat)} (M : Model G) (cs : List Cut) (real : Feasible M cs)
    (book : List Tariff) (paid : book.all good=true)

def phase (s : Station) : ℝ := if h : pin G cs book s=true then (station M cs real book paid s h).2.choose else 0

theorem phase_spec (s : Station) (ok : pin G cs book s=true) :
    place M.toOriginal s.key=vsmul (length (place M.toOriginal s.key)) (Geometry.UnitDiskVoronoi.boundaryPoint (phase M cs real book paid s)) ∧
    |phase M cs real book paid s-M.phase s.reference|≤(s.allowance:ℝ) := by
  simpa [phase,ok] using (station M cs real book paid s ok).2.choose_spec

theorem cost (e : Edge) (valid : edge G cs book e=true) :
    phase M cs real book paid e.stop-phase M cs real book paid e.start≤(e.price:ℝ) := by
  obtain ⟨pins,route⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ls,rs⟩ := Bool.and_eq_true_iff.mp pins
  obtain ⟨lpos,lb⟩ := phase_spec M cs real book paid e.start ls
  obtain ⟨rpos,rb⟩ := phase_spec M cs real book paid e.stop rs
  have mid := reference_bound M.winding e.start.reference e.stop.reference
  have top : phase M cs real book paid e.stop-phase M cs real book paid e.start≤(peak e:ℝ) := by
    simp only [peak,Rat.cast_add];linarith only [mid,(abs_le.mp lb).1,(abs_le.mp rb).2]
  split at route
  next _ => exact top.trans (by exact_mod_cast of_decide_eq_true route)
  next _ =>
    obtain ⟨cert,bud⟩ := Bool.and_eq_true_iff.mp route
    obtain ⟨path,stamp⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨lo,hi⟩ := of_decide_eq_true bud
    exact lifted_bound e.carry top (modulo (price paid stamp) (station M cs real book paid e.start ls).1
      (station M cs real book paid e.stop rs).1 lpos rpos (short M.toOriginal path)) lo hi

theorem impossible {f : Family} (M : Model f.legs) (cs : List Cut) (real : Feasible M cs)
    (book : List Tariff) (paid : book.all good=true) (valid : check cs book f=true) : False := by
  obtain ⟨rows,budget⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨same,negative⟩ := of_decide_eq_true budget
  let θ := phase M cs real book paid
  have total (xs : List Edge) (valid : xs.all (edge f.legs cs book)=true) :
      ((xs.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.stop).map θ).sum≤((xs.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.start).map θ).sum+((xs.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.price).sum:ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp valid
      have e := cost M cs real book paid x first
      have g := ih last
      simp only [List.map_cons,List.sum_cons,Rat.cast_add]
      change θ x.stop-θ x.start≤(x.price:ℝ) at e
      linarith only [e,g]
  have v := total f.cycle rows
  rw [(same.map θ).sum_eq] at v
  have neg : (((f.cycle.map DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.Edge.price).sum:ℚ):ℝ)<0 := by exact_mod_cast negative
  linarith only [v,neg]

theorem exclude {w : List Int} (M : Model (rods faces w)) {f : Family} (topology : supports w f=true)
    (cs : List Cut) (real : Feasible M cs) (book : List Tariff) (paid : book.all good=true)
    (valid : check cs book f=true) : False := by
  let move : Original f.legs := ⟨M.point,M.phase,M.winding,by
    intro e em
    rcases of_decide_eq_true topology e em with direct | reverse
    · exact M.rodsOK e direct
    · rw [length_vsub_swap];exact M.rodsOK (e.2,e.1) reverse⟩
  let N : Model f.legs := ⟨move,fun i=>M.wall i⟩
  exact impossible N cs (fun c hc=>real c hc) book paid valid
end
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
