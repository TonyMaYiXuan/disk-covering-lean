module

public import DiskCovering.N30.Lower.Classification.B17Profile.InnerOverlap

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
open DiskCovering.Geometry.Basic (cross length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem core_iff (f : D.Face) : f∈layer D (interiorSites D.center) 3 ↔ f.val⊆interiorSites D.center := by
  simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [f.card,h]
  · intro h
    rw [Finset.inter_eq_left.mpr h,f.card]

theorem at_deep {z : Fin D.m} (hz : z∈deepSites D.center) {f : D.Face} (hf : z∈f.val) :
    f∈layer D (interiorSites D.center) 3 := by
  apply (core_iff D f).mpr
  intro a ha
  by_cases eq : z=a
  · exact eq ▸ (Finset.mem_sdiff.mp hz).1
  exact deep_neighbor_interior (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
    (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f eq hf ha)

private theorem opposite_off_rim {z : Fin D.m} (hz : z∈deepSites D.center)
    {Q : Finset (Fin D.m)} (P : Data D.center Q) (deg : (neighbors D.center z).card=6)
    (size : P.size=10) :
    ∃ a b : Neighbor D.center z,(activeLink D.center z).Adj a b ∧
      ¬((a.val,b.val)∈rim D.center Q ∨ (b.val,a.val)∈rim D.center Q) := by
  classical
  by_contra! h
  let G:=activeLink D.center z
  have zin:=mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  have sides (u : Neighbor D.center z) : ∃ v w : Neighbor D.center z,
      v≠w ∧ G.Adj u v ∧ G.Adj u w := by
    obtain ⟨v,w,ne,eq⟩:=Finset.card_eq_two.mp (activeLink_degree_two D.normalizedCover zin u)
    have vv : v∈G.neighborFinset u:=by rw [eq]; simp
    have ww : w∈G.neighborFinset u:=by rw [eq]; simp
    exact ⟨v,w,ne,(G.mem_neighborFinset u v).mp vv,(G.mem_neighborFinset u w).mp ww⟩
  let next:=finRotate P.size
  have rimside {i : Fin P.size} (u v : Neighbor D.center z) (ui : u.val=P.vertex i)
      (e : G.Adj u v) : v.val=P.vertex (next i) ∨ v.val=P.vertex (next.symm i) := by
    obtain ⟨j,⟨uj,vj⟩|⟨vj,uj⟩⟩:=(P.rim_pair_iff_cycle u.val v.val).mp (h u v e)
    · have eq:=P.vertex.injective (ui.symm.trans uj)
      exact Or.inl (eq.symm ▸ vj)
    · have eq : i=next j:=P.vertex.injective (ui.symm.trans uj)
      rw [eq]; exact Or.inr (by simpa only [Equiv.symm_apply_apply] using vj)
  have step (i : Fin P.size) (hi : P.vertex i∈neighbors D.center z) :
      P.vertex (next i)∈neighbors D.center z := by
    let u : Neighbor D.center z:=⟨_,mem_neighbors.mp hi⟩
    obtain ⟨v,w,ne,hv,hw⟩:=sides u
    rcases rimside u v rfl hv with vN|vP
    · exact vN ▸ mem_neighbors.mpr v.property
    rcases rimside u w rfl hw with wN|wP
    · exact wN ▸ mem_neighbors.mpr w.property
    · exact False.elim (ne (Subtype.ext (vP.trans wP.symm)))
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega : 0<(neighbors D.center z).card)
  let u : Neighbor D.center z:=⟨j,mem_neighbors.mp hj⟩
  obtain ⟨v,_,_,uv,_⟩:=sides u
  obtain ⟨i,hpos⟩:=(P.rim_pair_iff_cycle u.val v.val).mp (h u v uv)
  have seed : ∃ i,P.vertex i∈neighbors D.center z := by
    rcases hpos with k|k
    · exact ⟨i, by rw [←k.1]; exact hj⟩
    · exact ⟨next i, by rw [←k.2]; exact hj⟩
  obtain ⟨a,ha⟩:=seed
  let := a.neZero
  have iter (k : ℕ) : P.vertex ((next^[k]) a)∈neighbors D.center z := by
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have all (i : Fin P.size) : P.vertex i∈neighbors D.center z := by
    have eq : next^[(i-a).val] a=i := by
      change (finRotate P.size)^[(i-a).val] a=i
      rw [←finCycle_eq_finRotate_iterate]
      change a+(i-a)=i
      abel
    exact eq ▸ iter (i-a).val
  have sub : Finset.univ.image P.vertex ⊆ neighbors D.center z := by
    intro p hp; obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hp; exact all k
  have bound:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ P.vertex.injective,Finset.card_univ,Fintype.card_fin,size,deg] at bound
  omega

private theorem opposite_area {a b x y : Fin D.m} (ab : a≠b)
    (ax : a≠x) (bx : b≠x) (ay : a≠y) (by' : b≠y)
    {f g : D.Face} (ne : f≠g) (fa : a∈f.val) (fb : b∈f.val) (fx : x∈f.val)
    (ga : a∈g.val) (gb : b∈g.val) (gy : y∈g.val)
    (meet : length (vsub (D.center x) (D.center y))≤2*D.rho) :
    area f D.rho+area g D.rho≤2 := by
  let A:=D.center a; let B:=D.center b; let X:=D.center x; let Y:=D.center y
  have edge (t : D.Face) (at' : a∈t.val) (bt' : b∈t.val) :=
    (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover t) a b).mpr
      ⟨ab,positiveTriangle_vertices t ▸ at',positiveTriangle_vertices t ▸ bt'⟩
  have positive (v w z : Fin D.m) (t : D.Face) (vt : v∈t.val) (wt : w∈t.val) (zt : z∈t.val)
      (vz : v≠z) (wz : w≠z) (e : (v,w)∈directedEdges (positiveTriangle t)) :
      0<orient (D.center v) (D.center w) (D.center z) := by
    obtain ⟨c,ct,_,_,vw,wc,vc,pos⟩:=directed_edge_owners D.normalizedCover t e
    have eq:=face_vertices_of_three D.normalizedCover t vw vc wc vt wt ct
    rw [eq,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at zt
    exact ((zt.resolve_left vz.symm).resolve_left wz.symm).symm ▸ pos
  have boundCross (u v : Point) : cross u v≤length u*length v := by
    rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_le_one _) (mul_nonneg (length_nonneg u) (length_nonneg v))
  have len:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f fb) (D.witness_rods f fa)
  change length (vsub B A)≤2*D.rho at len
  have pr:=DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D
  have delta : orient A B X-orient A B Y=cross (vsub B A) (vsub X Y):=by dsimp [orient,cross,vsub]; ring
  have swapped (V : Point) : orient B A V= -orient A B V := by dsimp [orient,cross,vsub]; ring
  rw [named_area fa fb fx ab ax bx,named_area ga gb gy ab ay by',←add_div]
  apply (div_le_iff₀ (by positivity : 0<2*D.rho^2)).mpr
  change |orient A B X|+|orient A B Y|≤_
  rcases edge f fa fb with F|F <;> rcases edge g ga gb with G|G
  · exact (ne (directed_edge_unique D.normalizedCover f g _ F G)).elim
  · have p:=positive a b x f fa fb fx ax bx F
    have q:=positive b a y g gb ga gy by' ay G
    change 0<orient B A Y at q
    rw [swapped] at q
    rw [abs_of_pos p,abs_of_neg (neg_pos.mp q)]
    have bound:=mul_le_mul len meet (length_nonneg _) (by positivity)
    linarith only [delta,bound,boundCross (vsub B A) (vsub X Y)]
  · have p:=positive b a x f fb fa fx bx ax F
    have q:=positive a b y g ga gb gy ay by' G
    change 0<orient B A X at p
    rw [swapped] at p
    rw [abs_of_neg (neg_pos.mp p),abs_of_pos q]
    have h:=boundCross (vsub B A) (vsub Y X)
    have e : cross (vsub B A) (vsub Y X)= -cross (vsub B A) (vsub X Y):=by dsimp [cross,vsub]; ring
    rw [e,length_vsub_swap Y X] at h
    have bound:=mul_le_mul len meet (length_nonneg _) (by positivity)
    linarith only [delta,bound,h]
  · exact (ne (directed_edge_unique D.normalizedCover f g _ F G)).elim

variable {ρ : ℝ} (M : StrictModel ρ)

theorem original_deep_edge (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (P : Data M.diagram.center (originalBlock M.root)) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (size : P.size=10) (core : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card=12)
    (six : Outer.SeventeenProfile.Six M) {x y : Fin M.diagram.m} (xy : x≠y) (hd : deepSites M.diagram.center={x,y}) :
    VoronoiAdjacent M.diagram.center x y := by
  let D:=M.diagram
  let Q:=originalBlock M.root
  let F:=layer D (interiorSites D.center) 3
  have dx : x∈deepSites D.center:=by rw [hd]; simp
  have dy : y∈deepSites D.center:=by rw [hd]; simp
  have fc : F.card=12:=by dsimp only [F]; rw [core_card,←hall,core]
  have ix:=mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1
  have iy:=mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1
  have X:=(star_card D.normalizedCover ix).trans (six x dx)
  have Y:=(star_card D.normalizedCover iy).trans (six y dy)
  have htax:=Outer.SeventeenProfile.tax_limit M hm hb P hall (by omega) (Or.inr size)
  rw [size,ite_eq_right (by decide : (10:ℕ)≠9)] at htax
  have coreTax : Outer.SeventeenProfile.coreTax D<18/100 := by
    have pos : 0≤(Outer.SeventeenProfile.ears D:ℝ)*(51/100):=by positivity
    linarith only [htax,pos]
  by_contra nonedge
  have dis : Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y):=Finset.disjoint_left.mpr
    (fun f hx hy=>nonedge (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f xy ((mem_star _ _).mp hx) ((mem_star _ _).mp hy)))
  have fill : DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y=F:=by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf; rcases Finset.mem_union.mp hf with a|b
      · exact at_deep D dx ((mem_star _ _).mp a)
      · exact at_deep D dy ((mem_star _ _).mp b)
    · rw [Finset.card_union_of_disjoint dis,X,Y,fc]
  obtain ⟨a,b,edge,notRim⟩:=opposite_off_rim D dx P (six x dx) size
  obtain ⟨ab,f,xf,af,bf⟩:=(activeLink_adj_iff a b).mp edge
  have neq : a.val≠b.val:=fun e=>ab (Subtype.ext e)
  have ff : f.val⊆Q:=by dsimp only [Q]; rw [hall]; exact (core_iff D f).mp (at_deep D dx xf)
  let pair:=pairFaces D.center Q a.val b.val
  have tf : f∈pair:=mem_pairFaces.mpr ⟨ff,af,bf⟩
  have two : pair.card=2:=by dsimp only [pair]; rw [pair_card D.normalizedCover neq ⟨f,tf⟩,ite_eq_right notRim]
  obtain ⟨g,hg,ne⟩:=Finset.exists_mem_ne (by omega : 1<pair.card) f
  obtain ⟨inside,ag,bg⟩:=mem_pairFaces.mp hg
  have gg : g∈F:=(core_iff D g).mpr (hall ▸ inside)
  rw [←fill,Finset.mem_union] at gg
  have gx : x∉g.val:=by
    intro h
    have ef:=face_vertices_of_three D.normalizedCover f neq a.property.1.symm b.property.1.symm af bf xf
    have eg:=face_vertices_of_three D.normalizedCover g neq a.property.1.symm b.property.1.symm ag bg h
    exact ne (Subtype.ext (eg.trans ef.symm))
  have yg:=(mem_star _ _).mp (gg.resolve_left (fun h=>gx ((mem_star _ _).mp h)))
  have ay : a.val≠y:=fun e=>nonedge (e ▸ a.property)
  have byy : b.val≠y:=fun e=>nonedge (e ▸ b.property)
  have cost:=opposite_area D neq a.property.1.symm b.property.1.symm ay byy ne.symm af bf xf ag bg yg
    (two_disks_meet M hm hb hall xy hd)
  have small : ({f,g}:Finset D.Face)⊆F := Finset.insert_subset (at_deep D dx xf)
    (Finset.singleton_subset_iff.mpr (at_deep D dy yg))
  have fees:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t=>tax D.rho t) small
    (fun t _ _=>tax_nonneg D.normalizedCover (DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D) t)
  change (∑ t∈({f,g}:Finset D.Face),tax D.rho t)≤Outer.SeventeenProfile.coreTax D at fees
  rw [Finset.sum_pair ne.symm] at fees
  unfold tax at fees
  linarith only [coreTax,cost,fees,maximum_lower]

def shellTriangles {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  Finset.univ.filter fun f => f.val⊆shellSites D.center

theorem shell_faces_at {k : ℕ} (P : Data M.diagram.center (originalBlock M.root))
    (hall : originalBlock M.root=interiorSites M.diagram.center) (core : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets
      M.diagram.center (originalBlock M.root)).card=k) (six : Outer.SeventeenProfile.Six M)
    {x y : Fin M.diagram.m} (xy : x≠y) (hd : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) : (shellTriangles M.diagram).card=k-10 := by
  have _ := P; have _ := xy
  let D:=M.diagram
  let F:=layer D (interiorSites D.center) 3
  let A:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x
  let B:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y
  have dx : x∈deepSites D.center:=by rw [hd]; simp
  have dy : y∈deepSites D.center:=by rw [hd]; simp
  have ix:=mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1
  have iy:=mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1
  have ax : A.card=6:=(star_card D.normalizedCover ix).trans (six x dx)
  have byy : B.card=6:=(star_card D.normalizedCover iy).trans (six y dy)
  have fc : F.card=k:=by dsimp only [F]; rw [core_card,←hall,core]
  have meet : (A∩B).card=2:=by
    have e : A∩B=Finset.univ.filter (fun f : D.Face=>x∈f.val ∧ y∈f.val):=by ext f; simp [A,B]
    rw [e]; exact interior_pair_faces_card D.normalizedCover ix adj
  have sub : A∪B⊆F:=by
    intro f hf; rcases Finset.mem_union.mp hf with a|b
    · exact at_deep D dx ((mem_star _ _).mp a)
    · exact at_deep D dy ((mem_star _ _).mp b)
  have eq : shellTriangles D=F\(A∪B):=by
    ext f
    simp only [shellTriangles,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,
      A,B,mem_star,F,core_iff]
    constructor
    · intro h
      exact ⟨h.trans (fun t H=>(Finset.mem_filter.mp H).1),fun a=>a.elim
        (fun hx=>(Finset.mem_sdiff.mp dx).2 (h hx)) (fun hy=>(Finset.mem_sdiff.mp dy).2 (h hy))⟩
    · rintro ⟨h,avoid⟩ z hz
      by_contra hn
      have inc : z∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨h hz,hn⟩
      rw [hd,Finset.mem_insert,Finset.mem_singleton] at inc
      exact avoid (inc.elim (fun e=>Or.inl (e ▸ hz)) (fun e=>Or.inr (e ▸ hz)))
  have union:=Finset.card_union_add_card_inter A B
  rw [eq,Finset.card_sdiff_of_subset sub]
  omega

theorem two_shell_faces (P : Data M.diagram.center (originalBlock M.root))
    (hall : originalBlock M.root=interiorSites M.diagram.center) (core : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets
      M.diagram.center (originalBlock M.root)).card=12) (six : Outer.SeventeenProfile.Six M)
    {x y : Fin M.diagram.m} (xy : x≠y) (hd : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) : (shellTriangles M.diagram).card=2 := shell_faces_at M P hall core six xy hd adj

def TenShellGeometry : Prop := ∀ P : Data M.diagram.center (originalBlock M.root),P.size=10 →
  ∃ x y : Fin M.diagram.m, x≠y ∧ deepSites M.diagram.center={x,y} ∧
    VoronoiAdjacent M.diagram.center x y ∧ length (vsub (M.diagram.center x) (M.diagram.center y))≤2*M.diagram.rho ∧
    (shellTriangles M.diagram).card=2

theorem ten_shell_geometry (hm : M.diagram.m=29) (hb : M.diagram.B=17) : TenShellGeometry M := by
  intro P size
  obtain ⟨hall,_,T,_,count,_,_,_⟩:=SeventeenProfile.physical M hm hb
  have t10:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have core : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card=12:=by omega
  obtain ⟨V,h⟩:=Outer.SeventeenProfile.classified M hm hb
  have v10:=V.size_eq_shell_card.trans P.size_eq_shell_card.symm
  rcases h with nine|⟨_,two,_,six⟩
  · have s:=nine.1; omega
  · obtain ⟨x,y,xy,deep⟩:=Finset.card_eq_two.mp two
    have adj:=original_deep_edge M hm hb P hall size core six xy deep
    exact ⟨x,y,xy,deep,adj,two_disks_meet M hm hb hall xy deep,two_shell_faces M P hall core six xy deep adj⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile
