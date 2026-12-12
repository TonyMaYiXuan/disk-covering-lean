module

public import DiskCovering.N29.Lower.Classification.OriginalEdgeEmbedding
public import DiskCovering.N29.Lower.Classification.OriginalFaceSeparation

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (blend sqDist_pos)
open Set Topology Geometry.Basic.PlaneTriangleTopology Geometry.Rod.AngularHolonomy Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section

/-- The closed straight segments joining the consecutive *original* owners. -/
def rimTrace {n : ℕ} (d : Fin n→Point) (R : Finset (Fin n × Fin n)) : Set Point :=
  {p | ∃ e∈R,∃ t∈Icc (0:ℝ) 1,p=blend t (d e.1) (d e.2)}

theorem GeometricDisk.frontier_subset {n : ℕ} {d : Fin n→Point} {K : DiagramLabels n}
    {a : Orientation K} (H : GeometricDisk d a) (hinj : Function.Injective d) :
    frontier (polygonDomain d K.2) ⊆ rimTrace d K.2 := by
  intro p hp
  by_contra bad
  let f := fun q => ∑ e∈K.2,edgeTurn d q e
  let D := polygonDomain d K.2
  let P := fun q => OffSiteLines d q
  have term (e : Fin n × Fin n) (he : e∈K.2) : ContinuousAt (fun q => edgeTurn d q e) p := by
    have avoid (t : ℝ) (h₀ : 0≤t) (h₁ : t≤1) : blend t (d e.1) (d e.2) ≠p :=
      fun eq => bad ⟨e,he,t,⟨h₀,h₁⟩,eq.symm⟩
    apply continuousAt_signedAngle (fun q => Geometry.Basic.vsub (d e.1) q) (fun q => Geometry.Basic.vsub (d e.2) q)
    · fun_prop [Geometry.Basic.vsub]
    · fun_prop [Geometry.Basic.vsub]
    · apply Real.sqrt_pos.mpr ∘ sqDist_pos
      simpa [blend] using avoid 1 (by norm_num) (by norm_num)
    · apply Real.sqrt_pos.mpr ∘ sqDist_pos
      simpa [blend] using avoid 0 (by norm_num) (by norm_num)
    · exact angle_zero_of_segment_avoids avoid
  have finite (S : Finset (Fin n×Fin n)) (hS : S⊆K.2) : ContinuousAt (fun q => ∑ e∈S,edgeTurn d q e) p := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert e S he ih =>
      simp only [Finset.sum_insert he]
      exact (term e (hS (Finset.mem_insert_self e S))).add
        (ih (fun v hv => hS (Finset.mem_insert_of_mem hv)))
  have continuous : ContinuousAt f p := finite _ (fun _ h => h)
  have cl : IsClosed D := isClosed_closure
  have pc : p∈D := cl.closure_eq ▸ hp.1
  have inside : p∈closure {q | P q ∧ 0<f q} := pc
  have fi : f p=2*Real.pi := by
    have h := continuous.continuousWithinAt.mem_closure (t:={2*Real.pi}) inside (by
      rintro q ⟨off,positive⟩
      have eq := H.degree q off
      split at eq
      · exact eq
      · change 0<f q at positive; exact (ne_of_gt positive eq).elim)
    simpa only [closure_singleton,mem_singleton_iff] using h
  have outside : p∈closure {q | q∉D ∧ P q} := by
    have hh : p∈closure Dᶜ := by
      change p∈frontier D at hp; rw [frontier_eq_closure_inter_closure] at hp; exact hp.2
    apply mem_closure_iff.mpr
    intro U hU hu
    obtain ⟨q,hq⟩ := mem_closure_iff.mp hh U hU hu
    obtain ⟨x,hx,off⟩ := choose_off_lines hinj (hU.inter cl.isOpen_compl) ⟨q,hq⟩
    exact ⟨x,hx.1,hx.2,off⟩
  have fo : f p=0 := by
    have h := continuous.continuousWithinAt.mem_closure (t:={(0:ℝ)}) outside (by
      rintro q ⟨hq,off⟩
      have hq' : q ∉ polygonDomain d K.2 := hq
      have eq := H.degree q off
      rw [ite_eq_right hq'] at eq
      exact eq)
    simpa only [closure_singleton,mem_singleton_iff] using h
  linarith only [fo,fi,Real.pi_pos]

end
end DiskCovering.N29.Lower.Classification
