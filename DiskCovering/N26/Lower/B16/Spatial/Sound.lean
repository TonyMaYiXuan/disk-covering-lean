module

public import DiskCovering.N26.Lower.B16.Spatial.Rows

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Spatial.Residual.B16Spatial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg sqNorm vsub)
open Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric Uniform.Residual.B16Uniform DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi Exact.Certificate.CompactStream DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
open scoped BigOperators

structure System where
  faces : Faces
  rows : Array (Constraint × Nat)

def System.packet (j : System) : Uniform.Residual.B16Uniform.Packet := ⟨j.faces,[]⟩
def System.source (j : System) (i : Fin j.rows.size) : Row 152 := j.rows[i].1.row
def System.prices (j : System) := (List.finRange j.rows.size).map fun i => (i,j.rows[i].2)

def System.ok (j : System) : Bool :=
  let M := closed j.packet.faces
  (List.finRange j.rows.size).all (fun i => j.rows[i].1.ok j.packet M) &&
    DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.check j.source (fun _ => 1) j.prices

structure Job where
  ps : List Anchor
  rows : Array (Constraint × Nat)

def Job.system (j : Job) : System := ⟨ringFaces j.ps,j.rows⟩
def Job.ok (j : Job) : Bool := j.system.ok

noncomputable section
open scoped Classical
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (j : System) (T : RealizationOf D j.faces)

def position (θ : Anchor → ℝ) (v : Vertex) := rotatePoint (gauge θ) (placement T j.packet v)

theorem bound (θ : Anchor → ℝ) (v : Vertex) : sqNorm (position j T θ v)≤1 := by
  rw [position,sqNorm_rotatePoint]
  exact placement_in_disk T j.packet v

theorem component_box (θ : Anchor → ℝ) (i : Fin 152) : |values (position j T θ) i|≤1 := by
  unfold values
  split
  · exact (unit_components _ (bound j T θ _)).1
  · exact (unit_components _ (bound j T θ _)).2

theorem pinned {θ : Anchor → ℝ} (h : ∀i,q T i=unitAt (θ i)) (i : Anchor) :
    position j T θ (pinIx i)=boundaryPoint (phase θ i) := by
  rw [position,at_pin]
  exact rotate_pin T h i

private theorem all_faces : present j.packet j.faces=true :=
  List.all_eq_true.mpr fun _ h => decide_eq_true h

theorem row_valid (cap : R≤workingUpper) {θ : Anchor → ℝ} (ord : PhysicalGaps θ)
    (pt : ∀i,q T i=unitAt (θ i)) (r : Constraint) (ok : r.ok j.packet (closed j.packet.faces)=true) :
    r.row.value (values (position j T θ))≤(r.row.bound:ℝ) := by
  let Z := position j T θ
  cases r with
  | rod u d =>
    obtain ⟨⟨someEnds,corn⟩,unit⟩ : ((Uniform.Residual.B16Uniform.endpoints u).isSome=true ∧ cornerOK j.packet u=true) ∧ d.ok=true := by
      simpa only [Constraint.ok,Bool.and_eq_true] using ok
    cases ep : Uniform.Residual.B16Uniform.endpoints u with
    | none => simp [ep] at someEnds
    | some ends =>
      obtain ⟨a,b⟩ := ends
      have chk : follow j.packet a b [(false,u)]=true := by simp [follow,ep,corn]
      have dist := road_length T j.packet (all_faces j) cap a b [(false,u)] chk
      have short : length (vsub (Z a) (Z b))≤workingUpper := by
        simpa [Z,position,length_vsub_rotatePoint] using dist
      have prod := (dot_le_length_mul d.point (vsub (Z a) (Z b))).trans
        (mul_le_mul (norm_bound d unit) short (length_nonneg _) (Nat.cast_nonneg _))
      have pay := Int.le_ceil ((d.size:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u)
      have paid : (d.size:ℝ)*workingUpper≤(⌈(d.size:ℚ)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u⌉:ℝ) := by
        have val : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
        rw [←val]; exact_mod_cast pay
      change dot d.point (vsub (Z a) (Z b))≤_ at prod
      rw [rowValue]
      simp only [Constraint.row,ep,Option.getD_some,List.map_append,List.sum_append,plane_terms,minus_dot]
      change dot d.point (Z a)+ -(dot d.point (Z b))≤_
      rw [show dot d.point (Z a)+ -(dot d.point (Z b))=dot d.point (vsub (Z a) (Z b)) by
        simp only [dot,vsub]; ring]
      exact prod.trans paid
  | unit i d =>
    have hlen := length_le_of_sq_le (by norm_num : (0:ℝ)≤1) (by simpa using bound j T θ (pinIx i))
    have up := (dot_le_length_mul d.point (Z (pinIx i))).trans
      (mul_le_mul (norm_bound d ok) hlen (length_nonneg _) (Nat.cast_nonneg _))
    rw [rowValue]
    simpa only [Constraint.row,plane_terms,Int.cast_natCast,mul_one] using up
  | lower c =>
    rw [rowValue]
    simp only [Constraint.row,plane_terms,minus_dot,pinned j T pt]
    exact normalized_pin (closed j.packet.faces) ok (pin_band T cap ord pt c.pin)

include T in
theorem system_excludes (cap : R≤workingUpper) (ok : j.ok=true) : False := by
  obtain ⟨θ,ord,pt⟩ := ordered T cap
  obtain ⟨checked,current⟩ := Bool.and_eq_true_iff.mp ok
  apply DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.sound j.source (fun _ => 1) j.prices current (values (position j T θ))
  · exact fun i => by simpa only [Nat.cast_one] using component_box j T θ i
  · intro i
    exact row_valid j T cap ord pt j.rows[i].1 (List.all_eq_true.mp checked _ (List.mem_finRange _))

theorem job_excludes (j : Job) (T : RealizationOf D (ringFaces j.ps))
    (cap : R≤workingUpper) (ok : j.ok=true) : False := system_excludes j.system T cap ok

end
end DiskCovering.N26.Lower.B16.Spatial.Residual.B16Spatial
