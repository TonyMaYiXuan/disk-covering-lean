module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Geometry
public import DiskCovering.N25.Lower.B16.Plane.Schedules

@[expose] public section

/-! A geometric row is evaluated at its sparse list of named columns.
The receipt identifies every such row, bound and derived cut with the
already checked packed spatial program. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.Replay

open DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

noncomputable def value (x : Nat→ℝ) (form : Form) : ℝ :=
  ∑ j : Fin form.size,(form[j].2:ℝ)*x form[j].1

def paid (x : Nat→ℝ) (r : Row) : Prop := value x r.form≤(r.upper:ℝ)

def legal (n : Nat) (r : Row) : Bool :=
  (List.finRange r.form.size).all fun j => decide (r.form[j].1<n)

private theorem eval_sparse (n : Nat) (x : Nat→ℝ) (r : Row) (h : legal n r=true) :
    eval n r.form (fun i => x i.val)=value x r.form := by
  dsimp only [eval,coefficient,value]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have hv : r.form[k].1<n := of_decide_eq_true
    (List.all_eq_true.mp h k (List.mem_finRange k))
  let t : Fin n:=⟨r.form[k].1,hv⟩
  rw [Finset.sum_eq_single t]
  · simp [t]
  · intro j _ different
    have off : r.form[k.val].1 ≠ j.val := by
      intro equal
      have hkj : r.form[k].1 = j.val := by
        rw [Fin.getElem_fin]
        exact equal
      exact different (Fin.ext hkj.symm)
    simp [off]
  · simp

def pays (x : Nat→ℝ) : List Row → Prop
  | [] => True
  | r::rs => paid x r ∧ pays x rs

theorem pays_mem {x : Nat→ℝ} {rs : List Row} (h : pays x rs) {r : Row} (hr : r∈rs) :
    paid x r := by
  induction rs with
  | nil => simp at hr
  | cons a t ih =>
    rcases List.mem_cons.mp hr with rfl|z
    · exact h.1
    · exact ih h.2 z

theorem pays_append {x : Nat→ℝ} (a b : List Row) (ha : pays x a) (hb : pays x b) :
    pays x (a++b) := by
  induction a with
  | nil => exact hb
  | cons r t ih => exact ⟨ha.1,ih ha.2⟩

structure View where
  lower : Array ℚ
  upper : Array ℚ
  rows : List Row
  cuts : List Row

def View.check (v : View) (s : DiskCovering.N25.Lower.B16.Plane.Program.Stage) : Bool :=
  decide (s.bounds.lower=v.lower ∧ s.bounds.upper=v.upper ∧
    s.rows.toList=v.rows ∧ s.cuts.map DiskCovering.N25.Lower.Exact.LinearCertificate.Combination.row=v.cuts) &&
    (v.rows++v.cuts).all (legal v.lower.size)

def View.inside (v : View) (x : Nat→ℝ) : Prop :=
  ∀ i : Fin v.lower.size,(v.lower[i]:ℝ)≤x i.val ∧ x i.val≤(v.upper.getD i.val 0:ℝ)

theorem feasible {s : DiskCovering.N25.Lower.B16.Plane.Program.Stage} (v : View) (h : v.check s=true) (x : Nat→ℝ)
    (box : v.inside x) (rows : pays x v.rows) : DiskCovering.N25.Lower.B16.Plane.Program.Feasible s (fun i => x i.val) := by
  obtain ⟨facts,valid⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨lo,hi,hs,hc⟩:=of_decide_eq_true facts
  constructor
  · intro j
    have q : j.val<v.lower.size := by rw [←lo]; exact j.isLt
    have lb:=box ⟨j.val,q⟩
    simpa only [←lo,←hi,Fin.getElem_fin] using lb
  · intro r member
    rw [hs] at member
    have ok := List.all_eq_true.mp valid r (List.mem_append_left _ member)
    rw [←lo] at ok
    change eval _ _ _≤_
    rw [eval_sparse _ _ _ ok]
    exact pays_mem rows member

theorem result {k d t : Nat} {last : Bool} (s : DiskCovering.N25.Lower.B16.Plane.Program.Checked k d t last)
    (v : View) (h : v.check s.stage=true) (x : Nat→ℝ) (box : v.inside x)
    (rows : pays x v.rows) (q : Row) (mem : q∈v.cuts) : paid x q := by
  obtain ⟨facts,valid⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨lo,hi,hs,hc⟩:=of_decide_eq_true facts
  rw [←hc] at mem
  obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
  have bound := DiskCovering.N25.Lower.B16.Plane.Program.cut_sound s.checked _ (feasible v h x box rows) c member
  have inside : c.row∈v.cuts := by rw [←hc]; exact List.mem_map.mpr ⟨c,member,rfl⟩
  have ok:=List.all_eq_true.mp valid c.row (List.mem_append_right _ inside)
  rw [←lo] at ok
  change eval _ _ _≤_ at bound
  rw [eval_sparse _ _ _ ok] at bound
  exact bound

theorem closing {k d t : Nat} (s : DiskCovering.N25.Lower.B16.Plane.Program.Checked k d t true)
    (v : View) (h : v.check s.stage=true) (x : Nat→ℝ) (box : v.inside x)
    (rows : pays x v.rows) : False :=
  DiskCovering.N25.Lower.B16.Plane.Program.closes s.checked _ (feasible v h x box rows)

end DiskCovering.N25.Lower.B16.Plane.Contraction.Replay
