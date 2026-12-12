module

public import DiskCovering.N29.Lower.Candidate.FlowRootAngles
public import DiskCovering.N29.Lower.Candidate.FlowRootHessian
public import DiskCovering.N29.Lower.Candidate.FlowBlock
public import DiskCovering.N29.Lower.Classification.ArcLength
public import DiskCovering.N29.Upper.SeamBounds
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot
open Geometry.Basic (cross length length_vsub_swap length_vsub_triangle vsub)
open Upper.Root Root DiskCovering.N29.Lower.Candidate.FlowVariance Geometry.Wheel.PolarChordDistance Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def q (i : Fin 17) := Upper.anchor exactRoot i
private def ray (a : ℝ) : Point := (Real.cos a,Real.sin a)
private theorem unit_q (i : Fin 17) : length (q i)=1 := by
  change length (Upper.anchor exactRoot i)=1
  rw [length,(Upper.anchor_incidence exactRoot_spec.1 exactRoot_spec.2 i).1,Real.sqrt_one]

def rootBase : ℝ := Geometry.CentralPatch.DiskRayCone.phase (q 0)
def rootTurns : V := fun i => Geometry.Basic.SignedAngle.turn (q i) (q (Upper.next i))

private theorem scaled_turn (i : Fin 17) :
    2*Real.pi*rootTurns i = Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i)) := by
  unfold rootTurns Geometry.Basic.SignedAngle.turn
  field_simp [Real.pi_ne_zero]

private theorem principal (i : Fin 17) :
    0<Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i)) ∧ Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i))≤Real.pi := by
  have hc : 0<cross (q i) (q (Upper.next i)) := Upper.adjacent_positive exactRoot_spec.1 i
  have hangle := Geometry.Basic.VectorAngle.angle_mem_Icc (q i) (q (Upper.next i))
  have hv : Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i)) = Geometry.Basic.VectorAngle.angle (q i) (q (Upper.next i)) :=
    ite_eq_left hc.le
  have hz : Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i))≠0 := by
    intro h
    have h' := Geometry.Basic.SignedAngle.cross_value (q i) (q (Upper.next i))
    rw [h,Real.sin_zero,mul_zero] at h'
    exact hc.ne' h'
  have hv₀ : 0≤Geometry.Basic.SignedAngle.value (q i) (q (Upper.next i)) := by rw [hv]; exact hangle.1
  exact ⟨lt_of_le_of_ne hv₀ hz.symm,hv.trans_le hangle.2⟩

theorem root_turns_positive (i : Fin 17) : 0<rootTurns i :=
  div_pos (principal i).1 (by positivity)

private theorem step_phase (i : Fin 17) (a : ℝ) (h : q i=ray a) :
    q (Upper.next i)=ray (a+2*Real.pi*rootTurns i) := by
  have hrep : q i=polarPoint (length (q i)) a := by simpa [unit_q,polarPoint,ray] using h
  have he := Geometry.Basic.SignedAngle.second_endpoint_phase (q := q (Upper.next i))
    (show 0<length (q i) by rw [unit_q]; norm_num) hrep
  simpa only [unit_q,polarPoint,one_mul,ray,scaled_turn] using he

private theorem shared_chord (i : Fin 17) : length (vsub (q i) (q (Upper.next i))) ≤ 2*radius := by
  have ha := (Upper.anchor_incidence exactRoot_spec.1 exactRoot_spec.2 i).2.2
  have hb := (Upper.anchor_incidence exactRoot_spec.1 exactRoot_spec.2 (Upper.next i)).2.1
  let p := center exactRoot (owner (Upper.next i))
  have h1 : length (vsub (q i) p) ≤ radius := length_le_radius_of_sqDist_le radius_pos_lt_cap.1.le ha.le
  have h2 : length (vsub (q (Upper.next i)) p) ≤ radius :=
    length_le_radius_of_sqDist_le radius_pos_lt_cap.1.le hb.le
  have he := length_vsub_triangle (q i) p (q (Upper.next i))
  rw [length_vsub_swap p (q (Upper.next i))] at he
  linarith

private theorem ray_phase (i : Fin 17) : q i=ray (Geometry.CentralPatch.DiskRayCone.phase (q i)) := by
  simpa only [unit_q,polarPoint,one_mul,ray] using
    Geometry.CentralPatch.DiskRayCone.phase_rep (q i) (show 0<length (q i) by rw [unit_q]; norm_num)

theorem root_turns_bounds (i : Fin 17) : 0≤rootTurns i ∧ rootTurns i≤DiskCovering.N29.Lower.Candidate.FlowBlock.cap := by
  let u := Geometry.CentralPatch.DiskRayCone.phase (q i)/(2*Real.pi)
  let v := u+rootTurns i
  have hup : 2*Real.pi*u=Geometry.CentralPatch.DiskRayCone.phase (q i) := by dsimp [u]; field_simp [Real.pi_ne_zero]
  have hvp : 2*Real.pi*v=Geometry.CentralPatch.DiskRayCone.phase (q i)+2*Real.pi*rootTurns i := by
    dsimp only [v]; rw [mul_add,hup]
  have hq1 : boundaryPoint u=q i := by simpa only [boundaryPoint,ray,hup] using (ray_phase i).symm
  have hq2 : boundaryPoint v=q (Upper.next i) := by
    simpa only [boundaryPoint,ray,hvp] using
      (step_phase i (Geometry.CentralPatch.DiskRayCone.phase (q i)) (ray_phase i)).symm
  have half : rootTurns i≤1/2 := by
    change Geometry.Basic.SignedAngle.value _ _/(2*Real.pi) ≤ 1/2
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [(principal i).2]
  have hvu : v-u=rootTurns i := by dsimp [v]; ring
  have cap : (DiskCovering.N29.Lower.Classification.arcTurnCap : ℝ)=DiskCovering.N29.Lower.Candidate.FlowBlock.cap := by
    norm_num [DiskCovering.N29.Lower.Classification.arcTurnCap,DiskCovering.N29.Lower.Candidate.FlowBlock.cap]
  have h := Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 2 (Root.cap : ℝ) (DiskCovering.N29.Lower.Classification.arcTurnCap : ℝ)
    radius u v (by norm_num [DiskCovering.N29.Lower.Classification.arcTurnCap]) (by norm_num [DiskCovering.N29.Lower.Classification.arcTurnCap])
    radius_pos_lt_cap.2.le (by rw [hvu]; exact (root_turns_positive i).le) (by rw [hvu]; linarith)
    (by rw [hvu]; norm_num [DiskCovering.N29.Lower.Classification.arcTurnCap]; linarith)
    (by rw [hq1,hq2]; simpa using shared_chord i)
    (by simpa using mul_lt_mul_of_pos_left DiskCovering.N29.Lower.Classification.arc_sine_margin (show (0:ℝ)<2 by norm_num))
  exact ⟨(root_turns_positive i).le,by simpa only [← cap,hvu] using h.le⟩

private theorem lift_succ (i : Fin 16) :
    lifted rootBase rootTurns i.succ = lifted rootBase rootTurns i.castSucc + 2*Real.pi*rootTurns i.castSucc := by
  have h := Energy.Graph.Exact.ClosedTurnGaps.prefix_step rootTurns i.castSucc
  change Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns (i.val+1) -
    Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns i.val = rootTurns i.castSucc at h
  change rootBase+2*Real.pi*Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns (i.val+1) =
    rootBase+2*Real.pi*Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns i.val+2*Real.pi*rootTurns i.castSucc
  rw [show Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns (i.val+1) =
    Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns i.val+rootTurns i.castSucc by linarith]
  ring

theorem root_anchor_phase (i : Fin 17) : Upper.anchor exactRoot i =
    (Real.cos (lifted rootBase rootTurns i),Real.sin (lifted rootBase rootTurns i)) := by
  change q i=ray (lifted rootBase rootTurns i)
  induction i using Fin.induction with
  | zero => simpa [lifted,rootBase] using ray_phase 0
  | succ i ih =>
    have hnext : ∀ j : Fin 16,Upper.next j.castSucc=j.succ := by decide +kernel
    rw [lift_succ,← hnext i]
    exact step_phase i.castSucc _ ih

theorem root_turns_sum : ∑ j,rootTurns j=1 := by
  let total := ∑ j,rootTurns j
  have hstep := Energy.Graph.Exact.ClosedTurnGaps.prefix_step rootTurns (16 : Fin 17)
  change Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns 17 - Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns 16 =
    rootTurns 16 at hstep
  rw [Energy.Graph.Exact.ClosedTurnGaps.prefix_all] at hstep
  have hsum : lifted rootBase rootTurns 16+2*Real.pi*rootTurns 16 = rootBase+2*Real.pi*total := by
    change rootBase+2*Real.pi*Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns 16+
      2*Real.pi*rootTurns 16 = rootBase+2*Real.pi*total
    change total-Energy.Graph.Exact.ClosedTurnGaps.prefixSum rootTurns 16=rootTurns 16 at hstep
    rw [← hstep]; ring
  have closed := step_phase 16 (lifted rootBase rootTurns 16) (root_anchor_phase 16)
  have hn : Upper.next (16 : Fin 17)=0 := by decide +kernel
  rw [hn,hsum,show q 0=ray rootBase from ray_phase 0] at closed
  have hc : Real.cos rootBase = Real.cos (rootBase+2*Real.pi*total) := congrArg Prod.fst closed
  have hs : Real.sin rootBase = Real.sin (rootBase+2*Real.pi*total) := congrArg Prod.snd closed
  have he : Real.cos (2*Real.pi*total)=1 := by
    rw [show 2*Real.pi*total=(rootBase+2*Real.pi*total)-rootBase by ring,
      Real.cos_sub,← hc,← hs]
    nlinarith only [Real.sin_sq_add_cos_sq rootBase]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp he
  have tk : (k:ℝ)=total := by
    apply mul_right_cancel₀ (show 2*Real.pi≠0 by positivity)
    calc (k:ℝ)*(2*Real.pi) = 2*Real.pi*total := hk
         _ = _ := by ring
  have pos : 0<total := Finset.sum_pos (fun j _ => root_turns_positive j) Finset.univ_nonempty
  have hcap : total ≤ ∑ _j : Fin 17,DiskCovering.N29.Lower.Candidate.FlowBlock.cap :=
    Finset.sum_le_sum (fun j _ => (root_turns_bounds j).2)
  have small : total<2 := by
    norm_num [DiskCovering.N29.Lower.Candidate.FlowBlock.cap] at hcap
    linarith
  have hk₀ : (0:ℤ)<k := by exact_mod_cast (tk.symm ▸ pos : (0:ℝ)<k)
  have hk₂ : k<(2:ℤ) := by exact_mod_cast (tk.symm ▸ small : (k:ℝ)<2)
  have hk₁ : k=1 := by omega
  change total=1
  rw [← tk,hk₁]; norm_num

end
end DiskCovering.N29.Lower.Candidate.FlowRoot
