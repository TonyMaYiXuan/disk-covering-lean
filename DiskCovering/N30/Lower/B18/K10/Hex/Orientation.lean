module

public import DiskCovering.N30.Lower.B18.K10.Separator.Orientation
public import DiskCovering.N30.Lower.B18.K10.Pairs.Chart
public import DiskCovering.N30.Lower.B18.Caps.Quad.Ledger

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length_sq sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Separator.B18Actual.TenSeparatorSides
open scoped BigOperators

def loop {n : Nat} (q : Fin n→Site) : Finset Edge:=Finset.univ.image (fun i=>(q i,q (finRotate _ i)))
def valid (C : Finset Tile) (F : Finset Tri) :=
  decide (F.image labels=C ∧ boundaryEdges F boundary=loop shell) &&
    F.checkAll (fun t=>proper t && F.checkAll (fun u=>decide (labels t=labels u → t=u))) &&
    Separator.B18Actual.TenSeparatorOrientation.coherent F
def mesh (C : Finset Tile) :=
  let v:=Separator.B18Actual.TenSeparatorFlood.joins C
  match Separator.B18Actual.TenSeparatorFlood.neighbors v (shell 0) (shell 1) with
  | z::_=>Separator.B18Actual.TenSeparatorFlood.grow v ∅ 64 [Separator.B18Actual.TenSeparatorFlood.around (shell 0) (shell 1) z] ∅
  | []=>∅

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "v" => value M T hb
local notation "W" => originalWord M T.P T.ten T.whole
variable (hm : M.diagram.m=30) (C : Finset Tile) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "A" => faceAt M T hb hm C actual

theorem loop_sum {n : Nat} (q : Fin n→Site) (inj : Function.Injective q) (cost : Edge→ℝ) :
    (∑e∈loop q,cost e)=∑i,cost (q i,q (finRotate _ i)):=by
  rw [loop,Finset.sum_image]
  intro i _ j _ eq
  exact inj (congrArg Prod.fst eq)

theorem raw_rim :
    (∑e∈loop shell,v e)=upperRadius^2*(∑f∈layer D (Q D) 3,area f upperRadius):=by
  let U:=upperRadius
  let B:=originalBlock M.root
  let H:=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center B
  let w:=fun e:Fin M.diagram.m×Fin M.diagram.m=>Caps.Quad.B18Actual.QuadLedger.norm D e.1 e.2
  have same:H=layer D (Q D) 3:=by
    ext f
    simp only [H,DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces,B,T.whole,layer,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro sub;rw [Finset.inter_eq_left.mpr sub,f.card]
    · intro size
      apply Finset.inter_eq_left.mp
      exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card,size])
  have flow:=sum_faces_eq_boundary H (fun f=>directedEdges (positiveTriangle f)) w
    (fun f _ g _ e hf hg=>directed_edge_unique M.diagram.normalizedCover f g e hf hg)
    (fun e _=>by dsimp [w,Caps.Quad.B18Actual.QuadLedger.norm,cross];ring)
  change (∑f∈H,∑e∈directedEdges (positiveTriangle f),Caps.Quad.B18Actual.QuadLedger.norm D e.1 e.2)=
    ∑e∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim M.diagram.center B,w e at flow
  simp_rw [Caps.Quad.B18Actual.QuadLedger.face_norm D] at flow
  rw [same,T.P.rim_complete,Finset.sum_image] at flow
  swap
  · intro i _ j _ eq;exact T.P.vertex.injective (congrArg Prod.fst eq)
  rw [flow,loop_sum shell (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)),Finset.mul_sum,
    ←(finCongr T.ten.symm).sum_comp (fun j=>U^2*w (T.P.vertex j,T.P.vertex (finRotate _ j)))]
  apply Finset.sum_congr rfl
  intro i _
  have h:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.vertex_step_all M T.P T.ten 0 (Or.inl rfl) i
  simp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.vertex,zero_add] at h
  have h10:finRotate 10 i=i+1:=by fin_cases i <;> rfl
  change cross (M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten i)) (M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten (finRotate 10 i)))/2=
    upperRadius^2*Caps.Quad.B18Actual.QuadLedger.norm D (T.P.vertex (i.cast T.ten.symm)) (T.P.vertex (finRotate _ (i.cast T.ten.symm)))
  rw [h10,h]
  unfold Caps.Quad.B18Actual.QuadLedger.norm
  have up:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  field_simp [up.ne']

theorem patch (F E : Finset Tri) (ok : valid C F=true) (sub : E⊆F) :
    (∑e∈boundaryEdges E boundary,v e)=upperRadius^2*∑t∈E,area (A t) upperRadius:=by
  simp only [valid,Separator.B18Actual.TenSeparatorOrientation.coherent,Bool.and_eq_true,decide_eq_true_eq,Finset.checkAll_eq_true] at ok
  obtain ⟨⟨⟨full,bd⟩,rows⟩,uniq⟩:=ok
  have member {t:Tri} (h:t∈F):labels t∈C:=full ▸ Finset.mem_image_of_mem labels h
  have named {t:Tri} (h:t∈F):(A t).val=(labels t).image I:=
    faceAt_eq M T hb hm C actual t (Finset.mem_union_left _ (member h))
  have inj:Set.InjOn A F:=by
    intro t ht u hu eq
    apply (rows t ht).2 u hu
    apply Finset.image_injective (Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge)
    rw [←named ht,←named hu,eq]
  have raw:C.image (Finset.image I)=(layer D (Q D) 3).image Subtype.val:=by
    rw [actual,Joined.B18Actual.TenJoined.total_center M T hb hm]
  have images:F.image A=layer D (Q D) 3:=by
    apply Finset.image_injective (f:=Subtype.val) Subtype.val_injective
    rw [←raw]
    calc (F.image A).image Subtype.val
      _ = F.image (fun t => (A t).val) := Finset.image_image
      _ = F.image (fun t => (labels t).image I) := Finset.image_congr fun t ht => named ht
      _ = (F.image labels).image (Finset.image I) := by rw [Finset.image_image]; rfl
      _ = C.image (Finset.image I) := by rw [full]
  have cap (t:Tri) (ht:t∈F) : (∑e∈boundary t,v e)≤upperRadius^2*area (A t) upperRadius:=by
    have h:=face_area M T hb hm C actual t (rows t ht).1 (Finset.mem_union_left _ (member ht))
    convert h using 1
    unfold area
    have r:=Classification.OwnerAreaBudget.positive_radius D
    have u:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    field_simp [r.ne',u.ne']
  let gap:=fun t:Tri=>upperRadius^2*area (A t) upperRadius-∑e∈boundary t,v e
  have nonneg (t:Tri) (h:t∈F):0≤gap t:=sub_nonneg.mpr (cap t h)
  have flow:=sum_faces_eq_boundary F boundary v uniq (by intro e _;dsimp [value,cross];ring)
  have total:(∑t∈F,gap t)=0:=by
    simp only [gap,Finset.sum_sub_distrib,←Finset.mul_sum,flow,bd,raw_rim M T hb]
    have hsum : ∑ i ∈ F, area (A i) upperRadius = ∑ f ∈ layer D (Q D) 3, area f upperRadius := by
      rw [←images,Finset.sum_image inj]
    rw [hsum,sub_self]
  have one (t:Tri) (h:t∈E) : (∑e∈boundary t,v e)=upperRadius^2*area (A t) upperRadius:=by
    have pay:=Finset.single_le_sum nonneg (sub h)
    rw [total] at pay
    exact (sub_eq_zero.mp (le_antisymm pay (nonneg t (sub h)))).symm
  have cut:=sum_faces_eq_boundary E boundary v (fun t ht u hu e=>uniq t (sub ht) u (sub hu) e)
    (by intro e _;dsimp [value,cross];ring)
  rw [←cut,Finset.mul_sum]
  exact Finset.sum_congr rfl one

theorem hex (F E : Finset Tri) (ok : valid C F=true) (sub : E⊆F) (q : Fin 6→Site)
    (inj : Function.Injective q) (bd : boundaryEdges E boundary=loop q) :
    (∑t∈E,area (A t) upperRadius)≤(43302/100000:ℝ)*∑i,
      TwoEars.Fan.Zero.sideSq D (I (q i)) (I (q (finRotate _ i))):=by
  have pos:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rim:=patch M T hb hm C actual F E ok sub
  rw [bd,loop_sum q inj] at rim
  simp only [value,←Finset.sum_div] at rim
  let z:=fun i:Fin 6=>M.diagram.center (I (q i))
  have bound:=B17.FullStars.FullStarPolygon.polygon (2:B17.FullStars.FullStarPolygon.Key) z
  change (∑i,cross (z i) (z (finRotate _ i)))/2≤(43302/100000:ℝ)*∑i,sqDist (z i) (z (finRotate _ i)) at bound
  have side (i : Fin 6) : upperRadius^2*TwoEars.Fan.Zero.sideSq D (I (q i)) (I (q (finRotate _ i)))=
      sqDist (z i) (z (finRotate _ i)):=by
    unfold TwoEars.Fan.Zero.sideSq
    rw [div_pow]
    field_simp [pos.ne']
    rw [length_sq];dsimp [z,sqNorm,sqDist,vsub]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos pos)).mp
  rw [←rim,mul_left_comm,Finset.mul_sum];simp_rw [side]
  exact bound

end
end DiskCovering.N30.Lower.B18.K10.Hex.B18Actual.TenHexOrientation
