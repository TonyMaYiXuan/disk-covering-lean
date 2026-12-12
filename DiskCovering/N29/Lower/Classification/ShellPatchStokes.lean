module

public import DiskCovering.N29.Lower.Classification.OriginalFaceArea
public import DiskCovering.N29.Lower.Classification.ShellPatchWinding
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.BlockStokes
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {K : DiagramLabels n}

theorem closed {m : ℕ} (a : Orientation K) (Q : Finset (Fin n)) (v : Fin m→Fin n) :
    IsClosed {s : (Fin n→Point)×ℝ | Identity a Q s.1 v} := by
  have term (f : Finset (Fin n)) : Continuous (fun s : (Fin n→Point)×ℝ => mass a s.1 f) := by
    unfold mass
    split
    · fun_prop [tripleArea,orient,cross,vsub]
    · exact continuous_const
  exact isClosed_eq (by fun_prop [cross]) (continuous_finsetSum _ (fun f _ => term f))

theorem sample {e : Fin n→Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (root : InteriorVertex e) (P : Data e (originalBlock root)) (a : Orientation K)
    (same : voronoiFaces e=K.1) : Identity a (originalBlock root) e P.vertex := by
  let F := faces e (originalBlock root)
  let E := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  let g := fun ij : Fin n×Fin n => cross (e ij.1) (e ij.2)
  have img : F.image Subtype.val=onBlock K.1 (originalBlock root) := by
    ext f
    constructor
    · intro hf
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨same ▸ x.property,(Finset.mem_filter.mp hx).2⟩
    · intro hf
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_image.mpr ⟨⟨f,same.symm ▸ mem⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩,rfl⟩
  have cost (f : VoronoiFace e) : DiskCovering.N29.Lower.Classification.FifteenStar.flux e f=mass a e f.val := by
    have mem : f.val∈K.1 := same ▸ f.property
    let t := positiveTriangle f
    let s := a.val ⟨f.val,mem⟩
    have ht := positiveTriangle_valid h f
    have hv : t.vertices=({s.1,s.2.1,s.2.2}:Finset (Fin n)) :=
      (positiveTriangle_vertices f).trans (a.property.1 ⟨f.val,mem⟩).1.symm
    have sq := DiskCovering.N29.Lower.Classification.FifteenStar.reorder e (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.a∈t.vertices))
      (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.b∈t.vertices))
      (hv ▸ (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] : t.c∈t.vertices)) ht.1.1 ht.2.1.1 ht.2.2.1
    rw [DiskCovering.N29.Lower.Classification.FifteenStar.flux_orientation h,mass,dite_eq_left mem]
    apply (sq_eq_sq₀ (positiveTriangle_positive h f).le (abs_nonneg _)).mp
    simpa only [sq_abs,tripleArea] using sq
  have H := sum_faces_eq_boundary F E g
    (fun f _ f' _ i hi hj => directed_edge_unique h f f' i hi hj) (fun ij _ => by dsimp [g,cross]; ring)
  change (∑ f∈F,DiskCovering.N29.Lower.Classification.FifteenStar.flux e f)=∑ ij∈rim e (originalBlock root),g ij at H
  rw [P.rim_complete,Finset.sum_image (fun i _ j _ eq => P.vertex.injective (congrArg Prod.fst eq))] at H
  unfold Identity
  rw [←img,Finset.sum_image Subtype.val_injective.injOn,←H]
  exact Finset.sum_congr rfl (fun f _ => cost f)

end
end DiskCovering.N29.Lower.Classification.BlockStokes

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross length)
open Geometry.Rod (orient)
open Set Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement
open scoped Classical BigOperators

private def orientedShell {n b : ℕ} (K : DiagramLabels n) (Q : Finset (Fin n))
    (d : Fin n → Point) (v o : Fin b → Fin n) : Prop :=
  (∀ T : Orientation K, BlockStokes.Identity T Q d v) ∧
    (∀ i, 0 ≤ orient (d (v (finRotate b i))) (d (v i)) (d (o i))) ∧ ShellWinding d v

private theorem orientedShell_cast {n a b : ℕ} (h : a = b) (K : DiagramLabels n)
    (Q : Finset (Fin n)) (d : Fin n → Point) (v o : Fin a → Fin n) :
    orientedShell K Q d (v ∘ finCongr h.symm) (o ∘ finCongr h.symm) ↔
      orientedShell K Q d v o := by
  subst b
  rfl

private theorem orientedShell_closed {n b : ℕ} (K : DiagramLabels n) (Q : Finset (Fin n))
    (v o : Fin b → Fin n) : IsClosed {d | orientedShell K Q d v o} := by
  rw [show {d | orientedShell K Q d v o} =
    (⋂ T : Orientation K, {d | BlockStokes.Identity T Q d v}) ∩
      ((⋂ i : Fin b, {d | 0 ≤ orient (d (v (finRotate b i))) (d (v i)) (d (o i))}) ∩
        {d | ShellWinding d v}) by
    ext x; simp [orientedShell]]
  refine (isClosed_iInter fun T => ?_).inter ((isClosed_iInter fun i => ?_).inter
    (ShellWinding.closed v))
  · exact (BlockStokes.closed T Q v).preimage
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  · exact isClosed_le continuous_const (by fun_prop [orient, cross, Geometry.Basic.vsub])

private theorem orientedShell_sample {n : ℕ} {d e : Fin n → Point} {mark : Fin n → Rim}
    {r ε : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hattach : n < (positiveOwners d).card + Q.card + 4)
    (ha : Approximation d e mark r ε) (C : BoundaryCycle e) (v : InteriorVertex e)
    (hρ : r + 2*ε < 2/9) (hF : voronoiFaces e = K.1)
    (hs : v.val ∉ shellSites e) (hQ : originalBlock v = Q) :
    ∃ P : ShellPatch (positiveOwners d) Q K.1, orientedShell K Q e P.vertices P.supporter := by
  subst Q
  have deep := ha.deep_subset_originalBlock v hattach
  have ht := A.ten
  have hmin : 3 ≤ (originalBlock v).card := by omega
  obtain ⟨B⟩ := Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized v hs deep hmin
  let P := ShellPatch.of_sample B ha C hρ hF hs deep hmin A.eight
  refine ⟨P, (fun T => BlockStokes.sample ha.normalized v B T hF), ?_,
    ShellWinding.sample ha.normalized hρ C v deep B⟩
  change ∀ i : Fin B.size, 0 ≤ orient (e (B.vertex (finRotate B.size i))) (e (B.vertex i)) (e (B.support i))
  intro i
  obtain ⟨z,hz,_,_,_,az,bz,sgn⟩ := directed_edge_owners ha.normalized (B.outsideFace i) (B.outside_edge i)
  rw [B.outside_vertices] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with (eq | eq | eq)
  · exact (az eq.symm).elim
  · exact (bz eq.symm).elim
  · exact eq ▸ sgn.le

/-- The same original shell carries its face identities, outward orientation,
and exactly one positive turn. -/
theorem Autonomous.oriented_winding_patch {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hattach : n < (positiveOwners d).card + Q.card + 4) :
    ∃ P : ShellPatch (positiveOwners d) Q K.1,
      (∀ T : Orientation K, BlockStokes.Identity T Q d P.vertices) ∧
      (∀ i, 0 ≤ orient (d (P.vertices (finRotate P.size i))) (d (P.vertices i)) (d (P.supporter i))) ∧
      (∀ i, (1:ℝ)/3 ≤ length (d (P.vertices i))) ∧
      (∑ i, signedIncrement (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) =
        2*Real.pi := by
  classical
  let b := (ownerShell Q (positiveOwners d) (diskEdges K.1)).card
  let Labels := {g : (Fin b → Fin n) × (Fin b → Fin n) //
    ∃ (P : ShellPatch (positiveOwners d) Q K.1) (h : P.size = b),
      ((P.vertices : Fin P.size → Fin n) ∘ finCongr h.symm, P.supporter ∘ finCongr h.symm) = g}
  let S : Set (Fin n → Point) := ⋃ w : Labels, {x | orientedShell K Q x w.val.1 w.val.2}
  have closed : IsClosed S := isClosed_iUnion_of_finite
    fun w : Labels => orientedShell_closed K Q w.val.1 w.val.2
  have mem : d ∈ S := closed.closure_subset (Metric.mem_closure_iff.mpr (by
    intro δ hδ
    obtain ⟨ε,_,hε,hρ,e,C,v,ha,hF,_,hs,_,hQ⟩ := A.samples (δ/2) (by positivity)
    obtain ⟨P, good⟩ := orientedShell_sample A hattach ha C v hρ hF hs hQ
    have h : P.size = b := P.size_eq
    let w : Labels := ⟨_,P,h,rfl⟩
    refine ⟨e,mem_iUnion.mpr ⟨w,(orientedShell_cast h K Q e P.vertices P.supporter).mpr good⟩,?_⟩
    exact (dist_pi_lt_iff hδ).mpr fun i => (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i])))
  obtain ⟨w,good⟩ := mem_iUnion.mp mem
  obtain ⟨P,h,eq⟩ := w.property
  change orientedShell K Q d w.val.1 w.val.2 at good
  rw [← eq] at good
  obtain ⟨stokes, outward, wind⟩ := (orientedShell_cast h K Q d P.vertices P.supporter).mp good
  exact ⟨P, stokes, outward, wind.1.1, wind.2⟩

/-- Keep one physical shell, with the same inner and outer faces, when
passing the shoelace identity and outward orientation to the original cover. -/
theorem Autonomous.oriented_patch {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hattach : n < (positiveOwners d).card + Q.card + 4) :
    ∃ P : ShellPatch (positiveOwners d) Q K.1,
      (∀ T : Orientation K, BlockStokes.Identity T Q d P.vertices) ∧
        ∀ i, 0 ≤ orient (d (P.vertices (finRotate P.size i))) (d (P.vertices i)) (d (P.supporter i)) := by
  obtain ⟨P, stokes, outward, _, _⟩ := A.oriented_winding_patch hattach
  exact ⟨P, stokes, outward⟩

end DiskCovering.N29.Lower.Classification
