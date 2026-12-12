module

public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLensGeometry
public import DiskCovering.N20.Lower.Classification.NormalForms.WindowsSound

@[expose] public section

/-! Every owner in the original fan-neighbor array has an actual model
face incident to the same circle vertex. This constructs RootArcFamily
from a complete physical cap/fan model, preserving the one origin-serving
center and its individual true face witnesses throughout the lens filter.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms
open Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.N20.Lower.Classification.CoreEnumeration Residual.Forest Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.AngularGeometry DiskCovering.N20.Lower.Classification.NormalForms.WindowGeometry DiskCovering.N20.Lower.Classification.NormalForms.RootedGeometry
open DiskCovering.N20.Lower.Classification.NormalForms.Windows DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
noncomputable section

theorem fanOwners_range (B : ℕ) (hB : 0 < B) (position : ℕ) (fan : Fan)
    (o : ℕ) (ho : o ∈ fanOwners B position fan) : o < B := by
  induction fan generalizing position with
  | nil =>
    have he : o=position%B := by simpa [fanOwners] using ho
    rw [he]
    exact Nat.mod_lt _ hB
  | cons cap rest ih =>
    rcases Finset.mem_insert.mp ho with he | he
    · rw [he]
      exact Nat.mod_lt _ hB
    · exact ih (position+cap.removed+1) he

theorem neighborRows_length (B position : ℕ) (fans : FanRow) :
    (neighborRows B position fans).length=fans.length := by
  induction fans generalizing position with
  | nil => rfl
  | cons fan rest ih => simp [neighborRows,ih]

theorem fanNeighbors_size (B : ℕ) (fans : FanRow) :
    (fanNeighbors B fans).size=fans.length := by simp [fanNeighbors,neighborRows_length]

theorem neighborRows_range (B : ℕ) (hB : 0 < B) (position : ℕ) (fans : FanRow) :
    ∀ ns ∈ neighborRows B position fans,∀ o ∈ ns,o < B := by
  induction fans generalizing position with
  | nil => simp [neighborRows]
  | cons fan rest ih =>
    intro ns hns o ho
    rcases List.mem_cons.mp hns with he | he
    · subst ns
      exact fanOwners_range B hB position fan o (by simpa using ho)
    · exact ih (position+weight fan) ns he o ho

theorem fanNeighbors_range (B : ℕ) (hB : 0 < B) (fans : FanRow) :
    ∀ ns ∈ fanNeighbors B fans,∀ o ∈ ns,o < B := by
  simpa [fanNeighbors] using neighborRows_range B hB 0 fans

theorem fanOwners_connection (B owner position : ℕ) (fan : Fan) (K : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (hfaces : (capRun B owner position fan).1 ⊆ K)
    (hstart : Connection B K position owner) :
    ∀ o ∈ fanOwners B position fan,∃ f ∈ K,o ∈ f ∧ owner ∈ f := by
  induction fan generalizing position with
  | nil =>
    intro o ho
    have he : o=position%B := by simpa [fanOwners] using ho
    subst o
    exact hstart
  | cons cap rest ih =>
    have hf : triangle (position%B) ((position+cap.removed+1)%B) owner ∈ K :=
      hfaces (by simpa [Nat.add_assoc] using capRun_root B owner position cap rest)
    have hnext : Connection B K (position+cap.removed+1) owner := by
      exact ⟨_,hf,by simp [triangle],by simp [triangle]⟩
    have htail : (capRun B owner (position+cap.removed+1) rest).1 ⊆ K :=
      (capRun_subset_tail B owner position cap rest).trans hfaces
    intro o ho
    rcases Finset.mem_insert.mp ho with he | he
    · subst o
      exact hstart
    · exact ih (position+cap.removed+1) htail hnext o he

theorem neighborRows_connection (B k index position : ℕ) (fans : FanRow) (K : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (hfaces : (annulusRun B k index position fans).1 ⊆ K)
    (j : ℕ) (hj : j < fans.length) :
    ∀ o ∈ (neighborRows B position fans).getD j [],
      ∃ f ∈ K,o ∈ f ∧ B+(index+j) ∈ f := by
  induction fans generalizing index position j with
  | nil => simp at hj
  | cons fan rest ih =>
    have hguard : triangle (position%B) (B+(index+k-1)%k) (B+index) ∈ K :=
      hfaces (by simp [annulusRun])
    have hstart : Connection B K position (B+index) :=
      ⟨_,hguard,by simp [triangle],by simp [triangle]⟩
    have hcap : (capRun B (B+index) position fan).1 ⊆ K := by
      intro f hf
      exact hfaces (by simp [annulusRun,hf])
    have hrest : (annulusRun B k (index+1) (position+weight fan) rest).1 ⊆ K := by
      intro f hf
      apply hfaces
      simp only [annulusRun,capRun_position]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hf)
    cases j with
    | zero =>
      intro o ho
      have hmem : o ∈ fanOwners B position fan := by simpa [neighborRows] using ho
      simpa only [Nat.add_zero] using
        fanOwners_connection B (B+index) position fan K hcap hstart o hmem
    | succ j =>
      have hj' : j < rest.length := by simpa using hj
      have h := ih (index+1) (position+weight fan) hrest j hj'
      simpa only [neighborRows,List.getD_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using h

theorem fanNeighbors_connection (B k : ℕ) (p : Parameter) (j : ℕ)
    (hj : j < p.fans.length) :
    ∀ o ∈ (fanNeighbors B p.fans).getD j [],
      ∃ f ∈ model B k p,o ∈ f ∧ B+j ∈ f := by
  have hsub : (annulusRun B k 0 0 p.fans).1 ⊆ model B k p :=
    Finset.subset_union_right
  have h := neighborRows_connection B k 0 0 p.fans (model B k p) hsub j hj
  simpa [fanNeighbors] using h

private theorem length_sqDist_le {p q : Point} {r : ℝ} (hr : 0 ≤ r)
    (h : length (vsub p q) ≤ r) : sqDist p q ≤ r^2 := by
  have hnonnegative := length_nonneg (vsub p q)
  have hsq := length_sq (vsub p q)
  change length (vsub p q)^2=sqDist p q at hsq
  nlinarith

/-- Every fan endpoint is attached through an original common model face,
not through independently chosen pair-distance witnesses. -/
def originArcFamily {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) (hr : 0 ≤ r) (j : ℕ) (hj : j < p.fans.length) :
    RootArcFamily u ((fanNeighbors (n+1) p.fans).getD j []) (x.center ((n+1)+j)) r := by
  classical
  let ns := (fanNeighbors (n+1) p.fans).getD j []
  have hface (o : Owner (n+1) ns) :
      ∃ w : Point,sqDist w (x.center ((n+1)+j)) ≤ r^2 ∧
        sqDist w (x.center o.val.val) ≤ r^2 := by
    obtain ⟨f,hf,hof,hjf⟩ := fanNeighbors_connection (n+1) k p j hj o.val.val o.property
    obtain ⟨w,hw⟩ := x.faces f hf
    exact ⟨w,hw _ hjf,hw _ hof⟩
  choose witness hwroot hwouter using hface
  let arc (o : Owner (n+1) ns) : RootArc (x.center ((n+1)+j)) r := {
    outer := x.center o.val.val
    witness := witness o
    lo := WindowGeometry.lift u ((o.val.val : ℤ)-1)
    hi := WindowGeometry.lift u (o.val.val : ℤ)
    ordered := by
      have h := WindowGeometry.lift_step u hn hu ((o.val.val : ℤ)-1)
      have he : (o.val.val : ℤ)-1+1=o.val.val := by omega
      rw [he] at h
      linarith [h.1]
    short := by
      have h := WindowGeometry.lift_step u hn hu ((o.val.val : ℤ)-1)
      have he : (o.val.val : ℤ)-1+1=o.val.val := by omega
      simpa only [he] using h.2
    root_rod := hwroot o
    outer_rod := hwouter o
    left_rod := by
      have h := x.right ((o.val.val : ℤ)-1)
      have he : (o.val.val : ℤ)-1+1=o.val.val := by omega
      rw [he] at h
      have hmod : ((o.val.val : ℤ)%(n+1 : ℕ)).toNat=o.val.val := by
        have holt := o.val.isLt
        rcases hn with ⟨hl,hh⟩
        interval_cases n <;> omega
      rw [hmod] at h
      exact length_sqDist_le hr h
    right_rod := by
      have h := x.left (o.val.val : ℤ)
      have hmod : ((o.val.val : ℤ)%(n+1 : ℕ)).toNat=o.val.val := by
        have holt := o.val.isLt
        rcases hn with ⟨hl,hh⟩
        interval_cases n <;> omega
      rw [hmod] at h
      exact length_sqDist_le hr h }
  exact ⟨arc,fun _ => rfl,fun _ => rfl⟩

theorem fanNeighbors_entry_mem (B : ℕ) (fans : FanRow) (j : ℕ) (hj : j < fans.length) :
    (fanNeighbors B fans).getD j [] ∈ fanNeighbors B fans := by
  have hsize : j < (fanNeighbors B fans).size := by rwa [fanNeighbors_size]
  simp only [Array.getD,hsize,dite_eq_left]
  exact Array.getElem_mem hsize

/-- One actual circle vertex covering the origin makes the entire original
originAccept filter succeed. No lens, shortest-window, price or propagation
condition remains as an extra input on the physical model. -/
theorem originAccept_of_model {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (j : ℕ) (hj : j < p.fans.length) (hroot : length (x.center ((n+1)+j)) ≤ r)
    (M : RawMatrix) (hM : OriginLens.Realizes (n+1) M (phase u))
    (hshape : MatrixShape (n+1) M) :
    originAccept (n+1) (fanNeighbors (n+1) p.fans) M=true := by
  let ns := (fanNeighbors (n+1) p.fans).getD j []
  let family := originArcFamily x hn hu hr j hj
  have hchoice : originChoice (n+1) ns M=true :=
    originChoice_of_raw_family u hn hu ns family hr hrU hroot M hM
  exact originAccept_of_choice (n+1) (fanNeighbors (n+1) p.fans) M
    ⟨by omega,by omega⟩ hshape (fanNeighbors_range (n+1) (by omega) p.fans)
    ns (fanNeighbors_entry_mem (n+1) p.fans j hj) hchoice

theorem originAccept_of_origin_vertex {n k : ℕ} {p : Parameter} {u : Fin n → ℝ} {r : ℝ}
    (x : Realized n k p u r) (hn : 11 ≤ n ∧ n ≤ 13)
    (hu : OrderedAngles u) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (hroot : ∃ j,j < p.fans.length ∧ length (x.center ((n+1)+j)) ≤ r)
    (M : RawMatrix) (hM : OriginLens.Realizes (n+1) M (phase u))
    (hshape : MatrixShape (n+1) M) :
    originAccept (n+1) (fanNeighbors (n+1) p.fans) M=true := by
  obtain ⟨j,hj,hroot⟩ := hroot
  exact originAccept_of_model x hn hu hr hrU j hj hroot M hM hshape

end
end DiskCovering.N20.Lower.Classification.NormalForms
