module

public import DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TangentPatch
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle B15.BoundaryBand
open scoped BigOperators Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def fee (i : Fin 3) (a b : Point) :=
  max 0 (-(slope i:ℝ)/4*sqDist a b-((intercept i:ℝ)-(triangleCap:ℝ))*upperRadius^2)

private abbrev edge (j : Fin A.rim.size) := (A.rim.vertex j,A.rim.vertex (finRotate _ j))
private abbrev rim := Finset.univ.image (edge A)
private abbrev patch := Geometry.CentralPatch.CentralPatchBoundary.faces d (originalBlock A.root)

private theorem no_three {a b c : Fin 28}
    (ab : (a,b)∈rim A) (bc : (b,c)∈rim A) (ca : (c,a)∈rim A) : False := by
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp ab
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp bc
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp ca
  have e₁ := A.rim.vertex.injective ((congrArg Prod.snd hu).trans (congrArg Prod.fst hv).symm)
  have e₂ := A.rim.vertex.injective ((congrArg Prod.snd hv).trans (congrArg Prod.fst hw).symm)
  have e₃ := A.rim.vertex.injective ((congrArg Prod.snd hw).trans (congrArg Prod.fst hu).symm)
  have eq : (finRotate A.rim.size)^[3] u=u := by change finRotate _ (finRotate _ (finRotate _ u))=u; rwa [e₁,e₂]
  have modulo := congrArg Fin.val eq
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val] at modulo
  have n:=A.eight
  have uL:=u.isLt
  by_cases hi : u.val+3<A.rim.size
  · rw [Nat.mod_eq_of_lt hi] at modulo; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at modulo; omega

private theorem faceFee (t : Fin 3) (hc : NormalizedCover d upperRadius) (f : VoronoiFace d) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f+(∑ e∈directedEdges (positiveTriangle f),
      if e∈rim A then fee t (d e.1) (d e.2) else 0)≤(triangleCap:ℝ)*upperRadius^2 := by
  let s:=positiveTriangle f
  let a:=s.a; let b:=s.b; let c:=s.c
  have vt := positiveTriangle_valid hc f
  have ab : (a,b)≠(b,c) := fun h => vt.1.1 (congrArg Prod.fst h)
  have ac : (a,b)≠(c,a) := fun h => vt.2.2.1 (congrArg Prod.fst h).symm
  have bc : (b,c)≠(c,a) := fun h => vt.2.1.1 (congrArg Prod.fst h)
  have mem (z : Fin 28) (hz : z∈s.vertices) := f.witness_mem hc.no_three_collinear z (by rwa [←positiveTriangle_vertices])
  have ea := mem a (by simp [a,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have eb := mem b (by simp [b,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have ec := mem c (by simp [c,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  let priced (u v : Fin 28) := -(slope t:ℝ)/4*sqDist (d u) (d v)-((intercept t:ℝ)-(triangleCap:ℝ))*upperRadius^2
  let chosen (u v : Fin 28) := (u,v)∈rim A ∧ 0<priced u v
  have inc (u v : Fin 28) : (if (u,v)∈rim A then fee t (d u) (d v) else 0) =
      (if chosen u v then priced u v else 0) := by
    change (if (u,v)∈rim A then max 0 (priced u v) else 0)=_
    by_cases h : (u,v)∈rim A
    · rw [ite_eq_left h]
      by_cases f : 0<priced u v
      · rw [ite_eq_left (show chosen u v from ⟨h, f⟩), max_eq_right f.le]
      · rw [ite_eq_right (fun hf : chosen u v => f hf.2), max_eq_left (le_of_not_gt f)]
    · rw [ite_eq_right h, ite_eq_right (fun hf : chosen u v => h hf.1)]
  let F (u v w : Fin 28) := shoelace (d u) (d v) (d w)
  have cyc (u v w : Fin 28) : F v w u=F u v w := by unfold F shoelace; ring
  have triangles (u v w : Fin 28) (hu : VoronoiCell d u f.witness) (hv : VoronoiCell d v f.witness) (hw : VoronoiCell d w f.witness) :
      F u v w+priced u v≤(triangleCap:ℝ)*upperRadius^2 ∧
      F u v w+priced u v+priced v w≤(triangleCap:ℝ)*upperRadius^2 := by
    have e := le_antisymm (hu.2 v) (hv.2 u)
    have e' := le_antisymm (hu.2 w) (hw.2 u)
    have H := one t (d u) (d v) (d w) f.witness e e' (cell_distance_le hc.covering hu)
    have J := two t (d u) (d v) (d w) f.witness e e' (cell_distance_le hc.covering hu)
    dsimp only [F,priced]; constructor <;> linarith
  have x:=triangles a b c ea eb ec
  have y:=triangles b c a eb ec ea
  have z:=triangles c a b ec ea eb
  rw [cyc a b c] at y
  rw [cyc b c a,cyc a b c] at z
  change ((∑ e∈directedEdges s,cross (d e.1) (d e.2))/2)+_≤_
  change (∑ e∈{(a,b),(b,c),(c,a)},cross (d e.1) (d e.2))/2+
    (∑ e∈{(a,b),(b,c),(c,a)},if e∈rim A then fee t (d e.1) (d e.2) else 0)≤_
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,or_self,
    not_false_eq_true,Finset.sum_singleton,inc]
  have normal := Classification.FaceBudget.face_bound hc f
  change (∑ e∈{(a,b),(b,c),(c,a)},cross (d e.1) (d e.2))≤_ at normal
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,or_self,
    not_false_eq_true,Finset.sum_singleton] at normal
  have cap : 3 * Real.sqrt 3 / 4 * upperRadius ^ 2 ≤ (triangleCap : ℝ) * upperRadius ^ 2 :=
    mul_le_mul_of_nonneg_right ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
  have normalArea : (cross (d a) (d b) + (cross (d b) (d c) + cross (d c) (d a))) / 2 ≤
      (triangleCap : ℝ) * upperRadius ^ 2 := by
    refine (div_le_div_of_nonneg_right normal (by norm_num)).trans ?_
    calc
      _ = 3 * Real.sqrt 3 / 4 * upperRadius ^ 2 := by ring
      _ ≤ _ := cap
  have all : ¬(chosen a b ∧ chosen b c ∧ chosen c a) := fun h => no_three A h.1.1 h.2.1.1 h.2.2.1
  dsimp only [F,shoelace] at x y z
  obtain ⟨xa,xb⟩:=x
  obtain ⟨ya,yb⟩:=y
  obtain ⟨za,zb⟩:=z
  by_cases h₁ : chosen a b <;> by_cases h₂ : chosen b c <;> by_cases h₃ : chosen c a <;>
    simp only [h₁,h₂,h₃,ite_true,ite_false] at * <;> first | contradiction | linarith

private theorem sum_fees (t : Fin 3) :
    (∑ f∈patch A, ∑ e∈directedEdges (positiveTriangle f),if e∈rim A then fee t (d e.1) (d e.2) else 0)=
      ∑ j,fee t (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))) := by
  let E (f : VoronoiFace d) := directedEdges (positiveTriangle f)
  let p (e : Fin 28×Fin 28) := fee t (d e.1) (d e.2)
  have swap (f : VoronoiFace d) :
      (∑ e∈E f,if e∈rim A then p e else 0)=∑ e∈rim A,if e∈E f then p e else 0 := by
    rw [←Finset.sum_filter,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_comm]
  have only (j : Fin A.rim.size) : (patch A).filter (fun f => edge A j∈E f)={A.rim.insideFace j} := by
    ext f
    constructor
    · intro h
      exact Finset.mem_singleton.mpr (directed_edge_unique A.diagram.normalized f _ _ (Finset.mem_filter.mp h).2 (A.rim.inside_edge j))
    · rintro hf
      obtain rfl:=Finset.mem_singleton.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,A.rim.inside_subset _⟩,A.rim.inside_edge j⟩
  change (∑ f∈patch A,∑ e∈E f,if e∈rim A then p e else 0)=_
  simp_rw [swap]
  rw [Finset.sum_comm,Finset.sum_image (fun i _ j _ h => A.rim.vertex.injective (congrArg Prod.fst h))]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_filter,only,Finset.sum_singleton]

theorem shell_budget_of_count (t : Fin 3) (m : Nat) (bound : 2*(originalBlock A.root).card≤m+2) (hn : NormalizedCover d upperRadius) :
    (∑ j,cross (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))/2+
      (∑ j,fee t (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))≤
        ((m:ℝ)-A.rim.size)*(triangleCap:ℝ)*upperRadius^2 := by
  let Q:=originalBlock A.root
  let F:=patch A
  let v (e : Fin 28×Fin 28) := cross (d e.1) (d e.2)
  have sum := sum_faces_eq_boundary F (fun f => directedEdges (positiveTriangle f)) v
    (fun f _ g _ e hf hg => directed_edge_unique A.diagram.normalized f g e hf hg)
    (fun e _ => by dsimp [v,cross]; ring)
  change _=∑ e∈Geometry.CentralPatch.CentralPatchBoundary.rim d Q,v e at sum
  rw [A.rim.rim_complete,Finset.sum_image (fun i _ j _ h => A.rim.vertex.injective (congrArg Prod.fst h))] at sum
  have area : (∑ f∈F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=(∑ j,cross (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))/2 := by
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.area; rw [←Finset.sum_div]; exact congrArg (·/2) sum
  have hm : F.image Subtype.val=Geometry.CentralPatch.CentralPatchEuler.faceSets d Q := by
    ext q
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨f.prop,(Finset.mem_filter.mp hf).2⟩
    · intro h
      obtain ⟨hf,hq⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨q,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,rfl⟩
  have card : F.card=(Geometry.CentralPatch.CentralPatchEuler.faceSets d Q).card := by
    rw [←hm,Finset.card_image_of_injective _ Subtype.val_injective]
  have cnt:=A.faces
  have hi : F.card+A.rim.size≤m := by dsimp [Q] at card; omega
  have hc : (F.card:ℝ)≤(m:ℝ)-(A.rim.size:ℝ) := by exact_mod_cast (show (F.card:ℤ)≤(m:ℤ)-(A.rim.size:ℤ) by omega)
  have s:=Finset.sum_le_sum (s:=F) (fun f _ => faceFee A t hn f)
  rw [Finset.sum_add_distrib,area,sum_fees,Finset.sum_const,nsmul_eq_mul] at s
  exact s.trans (by rw [mul_assoc ((m:ℝ)-(A.rim.size:ℝ))]; exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num [triangleCap]) (sq_nonneg _)))

theorem shell_budget (t : Fin 3) (h16 : C.count=16) (hn : NormalizedCover d upperRadius) :
    (∑ j,cross (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))/2+
      (∑ j,fee t (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))≤
        ((22:ℝ)-A.rim.size)*(triangleCap:ℝ)*upperRadius^2 := by
  have n:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16] at n
  have hq:=Finset.card_le_card (originalBlock_subset A.root)
  exact shell_budget_of_count A t 22 (by omega) hn

end
end DiskCovering.N28.Lower.B16.LowDegree.TangentPatch
