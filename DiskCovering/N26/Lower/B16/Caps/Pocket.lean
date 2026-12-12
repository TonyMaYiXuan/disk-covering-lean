module

public import DiskCovering.N26.Lower.B16.Ring.Cuts
public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger
public import DiskCovering.Geometry.CentralPatch.ShortPocketModTwo

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
private abbrev darts (f : D.Face) := directedEdges (positiveTriangle f)
private abbrev supp (a : D.Face → ZMod 2) := Finset.univ.filter (fun f => a f≠0)

private theorem dart_in_support {a : D.Face → ZMod 2} {u v : Fin D.m}
    (h : (u,v)∈boundaryEdges (supp D a) (darts D)) :
    ∃ e : VoronoiAdjacent D.center u v, edgeCoefficient a (edgeOfAdjacent e)≠0 := by
  obtain ⟨has,back⟩ := Finset.mem_filter.mp h
  obtain ⟨f,hf,fuv⟩ := Finset.mem_biUnion.mp has
  obtain ⟨_,_,uf,vf,uv,_,_,_⟩ := directed_edge_owners D.normalizedCover f fuv
  let e : VoronoiAdjacent D.center u v := ⟨uv,f.witness,
    f.witness_mem D.normalizedCover.no_three_collinear u uf,
    f.witness_mem D.normalizedCover.no_three_collinear v vf⟩
  have inFace : touch f (edgeOfAdjacent e) := Finset.insert_subset uf (Finset.singleton_subset_iff.mpr vf)
  refine ⟨e,?_⟩
  rw [edgeCoefficient_eq_filter,Finset.sum_eq_single f]
  · exact (Finset.mem_filter.mp hf).2
  · intro g hg different
    by_contra nonzero
    have hs : g∈supp D a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero⟩
    have nodes : ({u,v}:Finset _)⊆g.val := (Finset.mem_filter.mp hg).2
    have dir := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
      (positiveTriangle_valid D.normalizedCover g) u v).mpr
      ⟨uv,by rw [positiveTriangle_vertices]; exact nodes (by simp),
          by rw [positiveTriangle_vertices]; exact nodes (by simp)⟩
    rcases dir with same|rev
    · exact different (directed_edge_unique D.normalizedCover g f _ same fuv)
    · exact back (Finset.mem_biUnion.mpr ⟨g,hs,rev⟩)
  · intro missing
    exact (missing (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inFace⟩)).elim

private theorem outer_dart {a : D.Face → ZMod 2} (k : Fin D.B)
    (one : edgeCoefficient a (edgeOfAdjacent
      ((DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent D.boundary) D.normalizedCover D.rho_half k))≠0) :
    (D.boundary.owner k,D.boundary.owner (D.boundary.next k))∈boundaryEdges (supp D a) (darts D) := by
  let b := D.boundary
  let x := b.owner k
  let y := b.owner (b.next k)
  let e := edgeOfAdjacent ((DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent b) D.normalizedCover D.rho_half k)
  obtain ⟨f,forward⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outer_edge_face b D.normalizedCover D.rho_half k
  obtain ⟨_,_,xf,yf,xy,_,_,_⟩ := directed_edge_owners D.normalizedCover f forward
  have target : Finset.univ.filter (fun g : D.Face => touch g e)={f} := by
    ext g
    constructor
    · intro hg
      have nodes : ({x,y}:Finset _)⊆g.val := (Finset.mem_filter.mp hg).2
      exact Finset.mem_singleton.mpr (DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover xy
        (b.switch_unit k) (b.switch_cells k).1 (b.switch_cells k).2 g f
        (nodes (show x∈({x,y}:Finset _) by simp))
        (nodes (show y∈({x,y}:Finset _) by simp)) xf yf)
    · intro hg
      have eq : g=f := Finset.mem_singleton.mp hg
      subst g
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_subset xf (Finset.singleton_subset_iff.mpr yf)⟩
  have fpaid : a f≠0 := by
    change edgeCoefficient a e≠0 at one
    simpa only [edgeCoefficient_eq_filter,target,Finset.sum_singleton] using one
  have full : (x,y)∈boundaryEdges (Finset.univ:Finset D.Face) (darts D) := by
    rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer b D.normalizedCover D.rho_half]
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fpaid⟩,forward⟩,?_⟩
  intro rev
  obtain ⟨g,_,mem⟩ := Finset.mem_biUnion.mp rev
  exact (Finset.mem_filter.mp full).2 (Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,mem⟩)

private theorem potential_sum (f : D.Face) (p : Fin D.m → ℝ) :
    (∑ t∈darts D f,(p t.2-p t.1))=0 := by
  let T := positiveTriangle f
  have valid := positiveTriangle_valid D.normalizedCover f
  have ab : T.a≠T.b := valid.1.1
  have bc : T.b≠T.c := valid.2.1.1
  have ca : T.c≠T.a := valid.2.2.1
  change (∑ t∈({(T.a,T.b),(T.b,T.c),(T.c,T.a)}:Finset _),(p t.2-p t.1))=0
  simp [ab,bc,ca,Ne.symm ab,Ne.symm ca]; ring

private theorem pair_cases {α : Type*} [DecidableEq α] {u v a b : α}
    (uv : u≠v) (e : ({u,v}:Finset α)={a,b}) : (u,v)=(a,b) ∨ (u,v)=(b,a) := by
  have hu : u∈({a,b}:Finset α) := e ▸ (by simp : u∈({u,v}:Finset α))
  have hv : v∈({a,b}:Finset α) := e ▸ (by simp : v∈({u,v}:Finset α))
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all

private def nxt {n : Nat} (i : Fin n) := finRotate n i

private theorem four_distinct {n : Nat} (hb : n=16) (i : Fin n) :
    i≠nxt i ∧ i≠nxt (nxt i) ∧ i≠nxt (nxt (nxt i)) ∧
    nxt i≠nxt (nxt i) ∧ nxt i≠nxt (nxt (nxt i)) ∧ nxt (nxt i)≠nxt (nxt (nxt i)) := by
  subst n
  revert i
  decide +kernel

private theorem reverse_free {u v : Fin D.m} {S : Finset D.Face} (h : (u,v)∈boundaryEdges S (darts D)) :
    (v,u)∉boundaryEdges S (darts D) :=
  fun rev => (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp rev).1

/-- The actual mod-two filling of three forward boundary edges and their long
chord has at least two faces. Its area is exactly the three outer wedges
minus the chord wedge. An exact vertex potential cancels either orientation
of the chord before applying the discrete boundary sum. -/
theorem pocket (hb : D.B=16) (i : Fin D.B)
    (adj : VoronoiAdjacent D.center (D.boundary.owner i)
      (D.boundary.owner (D.boundary.next (D.boundary.next (D.boundary.next i))))) :
    let b := D.boundary
    let p := fun j => D.center (b.owner j)
    ∃ S : Finset D.Face, 2≤S.card ∧
      (∑ f∈S,area f)=(cross (p i) (p (b.next i))+cross (p (b.next i)) (p (b.next (b.next i)))+
      cross (p (b.next (b.next i))) (p (b.next (b.next (b.next i))))-
      cross (p i) (p (b.next (b.next (b.next i)))))/2 := by
  let k := D.boundary.next
  let A := D.boundary.owner i
  let B := D.boundary.owner (k i)
  let C := D.boundary.owner (k (k i))
  let E := D.boundary.owner (k (k (k i)))
  obtain ⟨p0,p1,p2,p3,p4,p5⟩ := four_distinct hb i
  simp only [nxt,←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at p0 p1 p2 p3 p4 p5
  have ne (u v : Fin D.B) (h : u≠v) : D.boundary.owner u≠D.boundary.owner v := D.boundary.owner_injective.ne h
  have ab : A≠B := ne _ _ p0
  have ac : A≠C := ne _ _ p1
  have ae : A≠E := ne _ _ p2
  have bc : B≠C := ne _ _ p3
  have be : B≠E := ne _ _ p4
  have ce : C≠E := ne _ _ p5
  let side (j : Fin D.B) : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner (k j)) :=
    (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundary_step_adjacent D.boundary) D.normalizedCover D.rho_half j
  let q₀ := edgeOfAdjacent (side i)
  let q₁ := edgeOfAdjacent (side (k i))
  let q₂ := edgeOfAdjacent (side (k (k i)))
  let q₃ := edgeOfAdjacent adj
  let cycle := atom q₀+atom q₁+atom q₂+atom q₃
  have closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle=0 := by
    simp only [cycle,q₀,q₁,q₂,q₃,map_add]
    rw [incidence_atom (side i),incidence_atom (side (k i)),incidence_atom (side (k (k i))),incidence_atom adj]
    change (endpoint A+endpoint B)+(endpoint B+endpoint C)+(endpoint C+endpoint E)+(endpoint A+endpoint E)=0
    funext v
    simp only [Pi.add_apply,Pi.zero_apply]
    calc
      _ = (endpoint A v+endpoint A v)+(endpoint B v+endpoint B v)+
          (endpoint C v+endpoint C v)+(endpoint E v+endpoint E v) := by ring
      _ = 0 := by simp
  obtain ⟨a,fill⟩ := (existsUnique_actual_filling D.normalizedCover cycle closed).exists
  let S := supp D a
  have coeff := edgeCoefficient_of_filling a cycle fill
  have qvals : q₀.val={A,B} ∧ q₁.val={B,C} ∧ q₂.val={C,E} ∧ q₃.val={A,E} := ⟨rfl,rfl,rfl,rfl⟩
  have distinct {g k : Edge D.center} (no : g.val≠k.val) : g≠k := fun eq => no (congrArg Subtype.val eq)
  have sep : q₀≠q₁ ∧ q₀≠q₂ ∧ q₀≠q₃ ∧ q₁≠q₂ ∧ q₁≠q₃ ∧ q₂≠q₃ := by
    have one {u v w z : Fin D.m} (uv : u≠v) (hr : (u,v)≠(w,z)) (hs : (u,v)≠(z,w)) :
        ({u,v}:Finset _)≠{w,z} := fun eq => (pair_cases uv eq).elim hr hs
    refine ⟨distinct ?_,distinct ?_,distinct ?_,distinct ?_,distinct ?_,distinct ?_⟩ <;>
      simp only [qvals.1,qvals.2.1,qvals.2.2.1,qvals.2.2.2] <;>
      apply one <;> simp_all [ac.symm]
  have c₀ : edgeCoefficient a q₀≠0 := by rw [coeff]; simp [cycle,atom,sep.1,sep.2.1,sep.2.2.1]
  have c₁ : edgeCoefficient a q₁≠0 := by rw [coeff]; simp [cycle,atom,Ne.symm sep.1,sep.2.2.2.1,sep.2.2.2.2.1]
  have c₂ : edgeCoefficient a q₂≠0 := by rw [coeff]; simp [cycle,atom,Ne.symm sep.2.1,Ne.symm sep.2.2.2.1,sep.2.2.2.2.2]
  let bd := boundaryEdges S (darts D)
  have h₀ : (A,B)∈bd := outer_dart D i c₀
  have h₁ : (B,C)∈bd := outer_dart D (k i) c₁
  have h₂ : (C,E)∈bd := outer_dart D (k (k i)) c₂
  let front : Finset (Fin D.m × Fin D.m) := {(A,B),(B,C),(C,E)}
  have contained : front⊆bd :=
    Finset.insert_subset h₀ (Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂))
  let g := fun j : Fin D.m => if j=E then -cross (D.center A) (D.center E) else 0
  let w := fun t : Fin D.m × Fin D.m => cross (D.center t.1) (D.center t.2)+(g t.2-g t.1)
  have zero_off_front (t : Fin D.m × Fin D.m) (mem : t∈bd) (out : t∉front) : w t=0 := by
    obtain ⟨u,v⟩ := t
    obtain ⟨link,active⟩ := dart_in_support D mem
    let edge := edgeOfAdjacent link
    have choose : edge=q₀ ∨ edge=q₁ ∨ edge=q₂ ∨ edge=q₃ := by
      by_contra! missed
      apply active
      rw [coeff]
      simp [cycle,atom,show edgeOfAdjacent link=edge from rfl,missed]
    rcases choose with h|h|h|h
    · rcases pair_cases link.1 ((congrArg Subtype.val h).trans qvals.1) with eq|eq
      · exact False.elim (out (by rw [eq]; simp [front]))
      · exact False.elim (reverse_free D h₀ (eq ▸ mem))
    · rcases pair_cases link.1 ((congrArg Subtype.val h).trans qvals.2.1) with eq|eq
      · exact False.elim (out (by rw [eq]; simp [front]))
      · exact False.elim (reverse_free D h₁ (eq ▸ mem))
    · rcases pair_cases link.1 ((congrArg Subtype.val h).trans qvals.2.2.1) with eq|eq
      · exact False.elim (out (by rw [eq]; simp [front]))
      · exact False.elim (reverse_free D h₂ (eq ▸ mem))
    · rcases pair_cases link.1 ((congrArg Subtype.val h).trans qvals.2.2.2) with eq|eq
      · rw [eq]; simp [w,g,ae]
      · rw [eq]; simp [w,g,ae]; dsimp [cross]; ring
  have stokes := sum_faces_eq_boundary S (darts D) w
    (fun f _ h _ e x y => directed_edge_unique D.normalizedCover f h e x y)
    (by rintro ⟨u,v⟩ _; dsimp [w,cross]; ring)
  have cost (f : D.Face) : (∑ t∈darts D f,w t)=2*area f := by
    simp only [w,Finset.sum_add_distrib,potential_sum,add_zero,area]
    ring
  simp_rw [cost] at stokes
  rw [←Finset.mul_sum,←Finset.sum_subset contained (fun t ht h => zero_off_front t ht h)] at stokes
  have count : 2≤S.card := by
    obtain ⟨f,fS,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h₀).1
    obtain ⟨n,nS,hn⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h₂).1
    obtain ⟨_,_,fA,fB,_,_,_,_⟩ := directed_edge_owners D.normalizedCover f hf
    obtain ⟨_,_,nC,nE,_,_,_,_⟩ := directed_edge_owners D.normalizedCover n hn
    have different : f≠n := by
      intro eq
      subst n
      have lower : ({A,B,C,E}:Finset _)⊆f.val :=
        Finset.insert_subset fA (Finset.insert_subset fB (Finset.insert_subset nC (Finset.singleton_subset_iff.mpr nE)))
      have size := Finset.card_le_card lower
      simp [ab,ac,ae,bc,be,ce,f.card] at size
    exact Finset.one_lt_card.mpr ⟨f,fS,n,nS,different⟩
  refine ⟨S,count,?_⟩
  dsimp only
  change (∑ f∈S,area f)=(cross (D.center A) (D.center B)+cross (D.center B) (D.center C)+
      cross (D.center C) (D.center E)-cross (D.center A) (D.center E))/2
  simp [front,w,g,ab,ac,ae,bc,be,ce] at stokes
  linarith only [stokes]

end
end DiskCovering.N26.Lower.B16.Caps.Residual.B16Caps
