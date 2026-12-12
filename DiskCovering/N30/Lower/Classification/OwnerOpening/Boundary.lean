module

public import DiskCovering.N30.Lower.Classification.LimitFaces
public import DiskCovering.Geometry.Circle.CircleIntersection
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerOpening
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (blend blend_distance_difference sqDist_pos sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.FiniteComplex (unit_disk_compact)
open DiskCovering.Geometry.UnitDiskVoronoi (StrictNearest VoronoiCell private_centers_injective unitBoundaryCells)
open Filter Set
open scoped Topology Classical
noncomputable section

def strictOwners {n : ℕ} (c : Fin n→Point) := Finset.univ.filter
  (fun i=>∃ p,sqNorm p=1 ∧ StrictNearest c i p)

def shrink {n : ℕ} (c : Fin n→Point) (s : ℝ) (i : Fin n) : Point := vsmul s (c i)

/-- A boundary winner after a common strict contraction supplies a strict
boundary witness at the original centers. Its unscaled Voronoi cell reaches
outside the circle, so the segment from its own site crosses the circle in
the strict interior of that cell. -/
theorem contracted_subset {n : ℕ} (c : Fin n→Point) (distinct : Function.Injective c)
    (wall : ∀ i,sqNorm (c i)<1) {s : ℝ} (s0 : 0<s) (s1 : s<1) :
    unitBoundaryCells (shrink c s)⊆strictOwners c := by
  intro i hi
  obtain ⟨p,punit,cell⟩:=(Finset.mem_filter.mp hi).2
  let x:=vsmul s⁻¹ p
  have expand : vsmul s x=p:=by
    apply Prod.ext <;> dsimp [x,vsmul] <;> field_simp [s0.ne']
  have outside : 1<sqNorm x:=by
    have h:=congrArg sqNorm expand
    rw [sqNorm_scale,punit] at h
    have ss : s^2<1:=by nlinarith only [mul_pos (sub_pos.mpr s1) (by linarith only [s0] : 0<1+s)]
    by_contra! le
    nlinarith only [h,ss,mul_le_mul_of_nonneg_left le (sq_nonneg s)]
  have nearest (j : Fin n) : sqDist x (c i)≤sqDist x (c j):=by
    have h:=cell.2 j
    change sqDist p (vsmul s (c i))≤sqDist p (vsmul s (c j)) at h
    rw [←expand,sqDist_scale,sqDist_scale] at h
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos s0)).mp h
  let path (t : ℝ):=blend t x (c i)
  have cont : Continuous (fun t => sqNorm (path t)) := by
    dsimp only [path]
    fun_prop [sqNorm, blend]
  have low : sqNorm (path 0)≤1:=by simpa [path,blend] using (wall i).le
  have high : 1≤sqNorm (path 1):=by simpa [path,blend] using outside.le
  obtain ⟨t,ht,hit⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) cont.continuousOn ⟨low,high⟩
  have lt : t<1:=lt_of_le_of_ne ht.2 (by
    rintro rfl
    have eq : sqNorm x=1:=by simpa [path,blend] using hit
    exact outside.ne' eq)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,path t,hit,(unitDisk_iff _).mpr hit.le,?_⟩
  intro j ne
  have eq:=blend_distance_difference t x (c i) (c i) (c j)
  have price:=mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr (nearest j))
  have cost:=mul_pos (sub_pos.mpr lt) (sqDist_pos (distinct.ne ne.symm))
  have self : sqDist (c i) (c i)=0:=by simp [sqDist]
  rw [self] at eq
  change sqDist (blend t x (c i)) (c i)<sqDist (blend t x (c i)) (c j)
  nlinarith only [eq,price,cost]

private theorem strict_open {n : ℕ} (i : Fin n) : IsOpen {c : Fin n→Point | i∈strictOwners c} := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  change i ∈ strictOwners c at hc
  obtain ⟨p,unit,nearest⟩:=(Finset.mem_filter.mp hc).2
  have keep (j : Fin n) : ∀ᶠ d : Fin n→Point in 𝓝 c,j≠i → sqDist p (d i)<sqDist p (d j):=by
    by_cases ne : j=i
    · exact Filter.Eventually.of_forall (fun _ h=>(h ne).elim)
    · have ci : Continuous (fun d : Fin n→Point=>sqDist p (d i)):=by fun_prop [sqDist]
      have cj : Continuous (fun d : Fin n→Point=>sqDist p (d j)):=by fun_prop [sqDist]
      exact (ci.continuousAt.eventually_lt cj.continuousAt (nearest.2 j ne)).mono (fun _ h _=>h)
  filter_upwards [eventually_all.mpr keep] with d hd
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,unit,nearest.1,hd⟩

private theorem weak_closed {n : ℕ} (i : Fin n) : IsClosed {c : Fin n→Point | i∈unitBoundaryCells c} := by
  let B:Set Point:={p | sqNorm p=1}
  have compact : IsCompact B:=unit_disk_compact.of_isClosed_subset
    (isClosed_eq (by fun_prop [sqNorm]) continuous_const) (fun _ h=>(unitDisk_iff _).mpr (le_of_eq h))
  let : CompactSpace B :=isCompact_iff_compactSpace.mp compact
  let E:Set ((Fin n→Point)×B):={t | ∀ j,sqDist t.2.val (t.1 i)≤sqDist t.2.val (t.1 j)}
  have repr : E=⋂ j,{t : (Fin n→Point)×B | sqDist t.2.val (t.1 i)≤sqDist t.2.val (t.1 j)}:=by
    ext t
    simp [E]
  have closed : IsClosed E:=by
    rw [repr]
    exact isClosed_iInter (fun _=>isClosed_le (by fun_prop [sqDist]) (by fun_prop [sqDist]))
  have imageEq : Prod.fst '' E={c : Fin n→Point | i∈unitBoundaryCells c}:=by
    ext c
    change (c ∈ Prod.fst '' E) ↔ i ∈ unitBoundaryCells c
    constructor
    · rintro ⟨⟨d,p⟩,mem,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.val,p.property,(unitDisk_iff _).mpr (le_of_eq p.property),mem⟩
    · intro mem
      obtain ⟨p,unit,h⟩:=(Finset.mem_filter.mp mem).2
      exact ⟨⟨c,⟨p,unit⟩⟩,h.2,rfl⟩
  rw [←imageEq]
  exact isClosedMap_fst_of_compactSpace E closed

/-- Shrinking by any sufficiently small amount leaves an open neighborhood
where the entire list of boundary owners is exactly the strict original list. -/
theorem open_near {n : ℕ} (c : Fin n→Point) (distinct : Function.Injective c) (wall : ∀ i,sqNorm (c i)<1) :
    ∀ᶠ s : ℝ in 𝓝[<] 1,∀ᶠ d : Fin n→Point in 𝓝 (shrink c s),unitBoundaryCells d=strictOwners c := by
  have at_one : shrink c 1=c:=by funext i;apply Prod.ext <;> simp [shrink,vsmul]
  have cont : Continuous (shrink c):=by fun_prop [shrink,vsmul]
  have move : Tendsto (shrink c) (𝓝[<] 1) (𝓝 c):=by
    simpa only [at_one] using (cont.tendsto 1).mono_left nhdsWithin_le_nhds
  have keep (i : Fin n) : ∀ᶠ s : ℝ in 𝓝[<] 1,i∈strictOwners c → i∈strictOwners (shrink c s):=by
    by_cases h : i∈strictOwners c
    · exact (move.eventually ((strict_open i).mem_nhds h)).mono (fun _ mem _=>mem)
    · exact Filter.Eventually.of_forall (fun _ yes=>(h yes).elim)
  have spos : ∀ᶠ s : ℝ in 𝓝[<] 1,0<s:=(lt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_all.mpr keep,spos,self_mem_nhdsWithin] with s survive pos less
  have upper:=contracted_subset c distinct wall pos less
  have each (i : Fin n) : ∀ᶠ d : Fin n→Point in 𝓝 (shrink c s),i∈unitBoundaryCells d ↔ i∈strictOwners c:=by
    by_cases yes : i∈strictOwners c
    · filter_upwards [(strict_open i).mem_nhds (survive i yes)] with d h
      obtain ⟨p,u,near⟩:=(Finset.mem_filter.mp h).2
      have weak : VoronoiCell d i p:=⟨near.1,fun j=>by
        by_cases eq : j=i
        · rw [eq]
        · exact (near.2 j eq).le⟩
      exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,u,weak⟩) yes
    · have no : i∉unitBoundaryCells (shrink c s):=fun h=>yes (upper h)
      filter_upwards [(weak_closed i).isOpen_compl.mem_nhds no] with d h
      exact iff_of_false h yes
  filter_upwards [eventually_all.mpr each] with d h
  exact Finset.ext h

def StableOwners {n : ℕ} (c : Fin n→Point) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[<] 1,∀ᶠ d : Fin n→Point in 𝓝 (shrink c s),unitBoundaryCells d=strictOwners c

theorem minimum_opening {ρ : ℝ} (M : StrictModel ρ) :
    ∀ᶠ s : ℝ in 𝓝[<] 1,∀ᶠ d : Fin M.count→Point in 𝓝 (shrink M.minimizer s),
      unitBoundaryCells d=strictOwners M.minimizer :=
  open_near M.minimizer (private_centers_injective M.private_minimum) (fun i=>(DiskCovering.N30.Lower.Classification.LimitDiagram.minimum_wall M i).2)

end
end DiskCovering.N30.Lower.Classification.OwnerOpening
