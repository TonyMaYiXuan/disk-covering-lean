module

public import DiskCovering.N29.Lower.Candidate.FlowRootVirtualWork
meta import DiskCovering.N29.Lower.Candidate.FlowRootVirtualWork

@[expose] public section

/-! Restore all 58 independent site variations from the 29-dimensional
reflection slice. The full scalar objective is reflection-invariant before
differentiation. No assumption of reflection symmetry is made on a velocity. -/
namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (cross dot sqNorm vsub)
open Geometry.Circle (mirror)
open Upper.Root Root DiskCovering.N29.Lower.Candidate.FlowRootData
open scoped BigOperators Topology
noncomputable section

def contactMass (f : Fin 41) : ℝ := exactRoot (weightIndex (orbit f))/(orbitSize (orbit f):ℝ)
def objective (p : Sites) := ∑ f : Fin 41, contactMass f * contactAt p (contact f)
def work (d : Sites) := ∑ f : Fin 41, contactMass f * pointWork centers d (contact f)
def path (d : Sites) (t : ℝ) : Sites := fun i => centers i+t • d i

theorem objective_velocity (d : Sites) : HasDerivAt (fun t => objective (path d t)) (2*work d) 0 := by
  have zero : path d 0=centers := by funext i; simp [path]
  have hx (i : Fin 29) : HasDerivAt (fun t => (path d t i).1) (d i).1 0 := by
    simpa [path,smul_eq_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (d i).1).const_add (centers i).1
  have hy (i : Fin 29) : HasDerivAt (fun t => (path d t i).2) (d i).2 0 := by
    simpa [path,smul_eq_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (d i).2).const_add (centers i).2
  have each (f : Fin 41) := (contact_velocity (path d) d (contact f) (by simpa only [zero] using root_regular f) hx hy).const_mul (contactMass f)
  have H := HasDerivAt.fun_sum (fun f (_ : f ∈ Finset.univ) => each f)
  rw [zero] at H
  unfold objective work; rw [Finset.mul_sum]
  convert H using 1
  apply Finset.sum_congr rfl; intro f _; ring

private def reflectEquiv : Fin 41 ≃ Fin 41 :=
  ⟨reflected,reflected,fun i => (critical_labels.2.1 i).1,fun i => (critical_labels.2.1 i).1⟩

theorem invariant_objective (p : Sites) : objective (mirrorSites p)=objective p := by
  unfold objective
  conv_rhs => rw [← Equiv.sum_comp reflectEquiv (fun f => contactMass f*contactAt p (contact f))]
  apply Finset.sum_congr rfl; intro f _
  change contactMass f*contactAt (mirrorSites p) (contact f) =
    contactMass (reflected f)*contactAt p (contact (reflected f))
  simp only [reflected_contact,contactMass,(critical_labels.2.1 f).2]

private theorem reflect_path (d : Sites) (t : ℝ) : mirrorSites (path d t)=path (mirrorSites d) t := by
  have h := same_sites exactRoot
  funext i
  have hi : mirror (centers (mirrorLabel i))=centers i := congrFun h i
  have p1 := congrArg Prod.fst hi
  have p2 := congrArg Prod.snd hi
  apply Prod.ext <;> simp [mirrorSites,path,mirror,smul_eq_mul] at p1 p2 ⊢ <;> linarith

theorem mirror_work (d : Sites) : work (mirrorSites d)=work d := by
  have he (t : ℝ) : objective (path (mirrorSites d) t)=objective (path d t) := by
    rw [← reflect_path,invariant_objective]
  have h := objective_velocity (mirrorSites d)
  simp_rw [he] at h
  linarith only [h.unique (objective_velocity d)]

private theorem reduced (z : State) : objective (Root.center z) =
    ∑ k : Fin 22, exactRoot (weightIndex k)*Root.value k z := by
  let q (f : Fin 41) (k : Fin 22) : ℚ := if orbit f=k then (orbitSize k:ℚ)⁻¹ else 0
  have cnt : ∀ k, (∑ f, q f k)=1 := by native_decide
  have h (f : Fin 41) : contactMass f * contactAt (Root.center z) (contact f) =
      ∑ k : Fin 22, (q f k:ℝ)*(exactRoot (weightIndex k)*Root.value k z) := by
    rw [full_value, Finset.sum_eq_single (orbit f)]
    · simp [q, contactMass, div_eq_mul_inv, mul_left_comm, mul_assoc]
    · intro k _ hk
      simp [q, Ne.symm hk]
    · simp
  unfold objective
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_mul,← Rat.cast_sum,cnt,Rat.cast_one,one_mul]

private theorem value_diff (k : Fin 22) : DifferentiableAt ℝ (Root.value k) exactRoot := by
  have hh := root_regular (representative k)
  have coord (i : Fin 29) : DifferentiableAt ℝ (fun z : State => Root.center z i) exactRoot := by
    have hslot (s : Slot) : DifferentiableAt ℝ (fun z : State => s.eval z) exactRoot := by
      cases s <;> dsimp [Slot.eval] <;> fun_prop
    exact (hslot _).prodMk (hslot _)
  cases eq : contact (representative k) with
  | triangle a b c =>
    rw [eq] at hh
    have hD : (4:ℝ)*cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a))^2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ hh)
    change DifferentiableAt ℝ (fun z : State => (contact (representative k)).value z) exactRoot
    rw [eq]
    dsimp only [Contact.value,triangle]
    let den (z : State) := (4:ℝ) * cross (vsub (center z b) (center z a))
      (vsub (center z c) (center z a))^2
    have hden : DifferentiableAt ℝ den exactRoot := by
      unfold den cross vsub
      fun_prop (disch := solve_by_elim)
    have hInv : DifferentiableAt ℝ (fun z => (den z)⁻¹) exactRoot :=
      (differentiableAt_inv_iff.mpr (show den exactRoot ≠ 0 from hD)).comp exactRoot hden
    change DifferentiableAt ℝ (fun z =>
      sqDist (center z a) (center z b) * sqDist (center z a) (center z c) *
        sqDist (center z b) (center z c) / den z) exactRoot
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.fun_mul
    · unfold sqDist
      fun_prop (disch := solve_by_elim)
    · exact hInv
  | seam a b =>
    rw [eq] at hh
    have hd : sqDist (centers a) (centers b)≠0 := hh.1.ne'
    have hr : sqDist (centers a) (centers b)-
        ((sqNorm (centers b)-sqNorm (centers a))/2)*((sqNorm (centers b)-sqNorm (centers a))/2)≠0 := hh.2.1.ne'
    change DifferentiableAt ℝ (fun z : State => (contact (representative k)).value z) exactRoot
    rw [eq]
    dsimp only [Contact.value,seam]
    simp only [sqDist, sqNorm, cross] at hd hr ⊢
    fun_prop (disch := solve_by_elim)

theorem work_symmetric_zero (d : Sites) : work (physicalVelocity d)=0 := by
  let u := pack d
  let B (k : Fin 22) (i : Fin 52) := fderiv ℝ (Root.value k) exactRoot (Pi.single i (1:ℝ))
  have slopes (k : Fin 22) := Root.AffineDirectionalDerivative.hasDerivAt_affine
    (value_diff k) (B k) u (fun i => Root.AffineDirectionalDerivative.coordinate_hasDerivAt (value_diff k) i)
  have h := HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
    (slopes k).const_mul (exactRoot (weightIndex k)))
  have rid (t : ℝ) : objective (path (physicalVelocity d) t) =
      ∑ k : Fin 22,exactRoot (weightIndex k)*Root.value k (exactRoot+t • u) := by
    have hpath : path (physicalVelocity d) t = Root.center (exactRoot+t • u) :=
      (symmetric_path exactRoot d t).symm
    rw [hpath]
    exact reduced _
  have hv := objective_velocity (physicalVelocity d)
  simp_rw [rid] at hv
  have eq := hv.unique h
  have terms (i : Fin 52) : (∑ k : Fin 22, exactRoot (weightIndex k)*(B k i*u i)) = 0 := by
    by_cases hi : i.val<29
    · let j : Fin 29 := ⟨i.val,hi⟩
      have he : paramIndex j=i := Fin.ext rfl
      have hk := exactRoot_spec.2.2.1 j
      simp only [partialValue,he] at hk
      simp only [← mul_assoc,← Finset.sum_mul,B,hk,zero_mul]
    · simp [u,pack,hi]
  simp only [Finset.mul_sum] at eq
  rw [Finset.sum_comm] at eq
  simp_rw [terms] at eq
  simp only [Finset.sum_const_zero] at eq
  linarith only [eq]

theorem work_zero (d : Sites) : work d=0 := by
  have H := work_symmetric_zero d
  have add : work (physicalVelocity d)=work d+work (mirrorSites d) := by
    unfold work pointWork
    simp_rw [show ∀ f j,dot (vsub (centers (localSite (contact f) j)) (witnessAt centers (contact f)))
        (physicalVelocity d (localSite (contact f) j)) =
      dot (vsub (centers (localSite (contact f) j)) (witnessAt centers (contact f))) (d (localSite (contact f) j))+
      dot (vsub (centers (localSite (contact f) j)) (witnessAt centers (contact f)))
        (mirrorSites d (localSite (contact f) j)) from fun _ _ => by dsimp [physicalVelocity,dot]; ring]
    simp only [mul_add,Finset.sum_add_distrib]
  rw [add,mirror_work] at H
  linarith

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
