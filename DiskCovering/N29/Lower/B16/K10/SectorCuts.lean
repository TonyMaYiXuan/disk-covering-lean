module

public import DiskCovering.N29.Lower.B16.K10.SectorTopology

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (CappedMinimum DiagramLabels Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross length vsub)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
open Residual.Twelve.Receiver.BridgeLeaf
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators Classical
noncomputable section
theorem cyclic_value (p : Site13→Point) {t u : Tri13} (h : cyclic t u) : value p t=value p u := by
  rcases h with rfl|rfl|rfl <;> dsimp [value,Geometry.Rod.orient,vsub,cross] <;>ring
theorem value_abs {n m : Nat} {d : Fin n→Point} {K : DiagramLabels n} (T : Orientation K)
    (pos : ∀f,0<tripleArea d (T.val f)) (f : Fin m→Fin n) (b : Bool) (t : Triangle m)
    (hit : (nodes t).image f∈K.1) :
    |value (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b ∘ d ∘ f) t| = DiskCovering.N29.Lower.Classification.OriginalArea.raw T d ((nodes t).image f) := by
  have face : ({f t.1,f t.2.1,f t.2.2}:Finset (Fin n))∈K.1 := by simpa [nodes] using hit
  have norm:=DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos face
  simp only [nodes,Finset.image_insert,Finset.image_singleton,norm]
  cases b with
  | false=>simp [value,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Function.comp_def,abs_div]
  | true=>
    have neg : value (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient true ∘ d ∘ f) t= -(Geometry.Rod.orient (d (f t.1)) (d (f t.2.1)) (d (f t.2.2))/2) := by
      dsimp [value,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub];ring
    rw [neg,abs_neg,abs_div];norm_num

theorem remove_faces (p : Site13→Point) {full kept : List Tri13} (nodup : (full.map nodes).Nodup)
    (distinct : (kept.map nodes).Nodup) (inside : ∀t∈kept,∃u∈full,cyclic t u)
    {B : ℝ} (cap : ∀ t∈full,value p t≤B) :
    (full.map (value p)).sum-(kept.map (value p)).sum ≤ ((full.length:ℝ)-kept.length)*B ∧
    (kept.length=full.length → (full.map (value p)).sum=(kept.map (value p)).sum) := by
  let f (t : Tri13):=if h:∃u∈full,cyclic t u then Classical.choose h else t
  have each {t} (h:t∈kept) : f t∈full ∧ cyclic t (f t) := by
    simp only [f,dite_eq_left (inside t h)]
    exact Classical.choose_spec (inside t h)
  let xs:=kept.map f
  have same : xs.map nodes=kept.map nodes := by
    rw [List.map_map];exact List.map_congr_left (fun t h=>(nodes_of_cyclic (each h).2).symm)
  have «matches» : xs.map (value p)=kept.map (value p) := by
    rw [List.map_map];exact List.map_congr_left (fun t h=>(cyclic_value p (each h).2).symm)
  have src:full.Nodup:=List.Nodup.of_map _ nodup
  have chosen:xs.Nodup:=List.Nodup.of_map _ (same.symm ▸ distinct)
  have sub:xs.toFinset⊆full.toFinset := by
    intro t ht;obtain ⟨u,hu,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact List.mem_toFinset.mpr (each hu).1
  let rest:=full.toFinset \ xs.toFinset
  have size : rest.card=full.length-kept.length := by simp [rest,Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup src,List.toFinset_card_of_nodup chosen,xs]
  have max:=Finset.sum_le_sum (s:=rest) (fun t ht=>cap t (List.mem_toFinset.mp (Finset.mem_sdiff.mp ht).1))
  have sums:=Finset.sum_sdiff (f:=value p) sub
  rw [List.sum_toFinset _ chosen,List.sum_toFinset _ src,«matches»] at sums
  change (∑ t∈rest,value p t)+_= _ at sums
  have le : kept.length≤full.length := by simpa [List.toFinset_card_of_nodup src,List.toFinset_card_of_nodup chosen,xs] using Finset.card_le_card sub
  rw [Finset.sum_const,nsmul_eq_mul,size,Nat.cast_sub le] at max
  refine ⟨by linarith only [sums,max],?_⟩
  intro eq
  have empty : rest=∅ := Finset.card_eq_zero.mp (by rw [size,eq,Nat.sub_self])
  simpa [empty] using sums.symm

theorem triangles_value (z : Node→Point) (k : ℚ) (xs : List Face96) :
    eval z (trianglesForm k xs)=(k:ℝ)*(xs.map (value z)).sum := by
  have tri (t : Face96) : polygonAt z [t.1,t.2.1,t.2.2]=value z t := by
    simp [polygonAt,value,Geometry.Rod.orient,vsub,cross,List.rotateLeft];ring
  induction xs with
  | nil=>simp [trianglesForm,eval]
  | cons t xs ih=>
    simp only [trianglesForm,List.flatMap_cons,value_add,polygon_price,tri,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,mul_add]

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl} {R : SectorRoute D Q W L}
theorem cut_bounds (S : Selected R) (Z : Actual S) (M : CappedMinimum 29 n r d) {fs : List Face96}
    (inNames : ∀t∈fs,t∈S.layout.faces) (unique : ((fs.map (mapTri (vertex R.model S.layout))).map nodes).Nodup) :
    poly (Z.z∘shell)-(fs.map (value Z.z)).sum ≤
      (14-(fs.length:ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 ∧
    (fs.length=14 → poly (Z.z∘shell)=(fs.map (value Z.z)).sum) := by
  let p:=corept R
  let ys:=fs.map (mapTri (vertex R.model S.layout))
  let full:=R.model.faces
  have inModel : ∀t∈ys,∃u∈full,cyclic t u := by
    intro t h;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h;exact S.sites.2.2.2.2.1 _ (List.mem_map_of_mem (inNames _ ha))
  have top (t) (mem:t∈full) : value p t≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    have face : (nodes t).image R.relabel ∈ D.labels.1 := by
      simpa only [←Finset.map_eq_image] using R.trueFace mem
    let b := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.flip R.route R.flip
    have points : p = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b ∘ d ∘ R.relabel := by
      funext i
      change Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (R.go (gcore i))) = Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (R.relabel i))
      rw [R.go_core]
    have eq := value_abs R.orientation R.positive R.relabel b t face
    apply (le_abs_self _).trans
    rw [points,eq]
    exact DiskCovering.N29.Lower.Classification.OriginalArea.raw_cap R.orientation M.covering face
  have pay := remove_faces (full := full) (kept := ys) p
    R.valid.1.2.2.2.2.2.2 unique inModel top
  have sum : (full.map (value p)).sum=poly (Z.z∘shell) := by
    have balanceFull : balance full ((List.finRange 10).map shell13) := R.valid.1.2.2.2.2.2.1
    rw [chain_sum balanceFull,rim_value]
    apply congrArg poly;funext j
    change R.pt (gcore (shell13 j))=Z.z (shell j)
    rw [R.pt_shell,R.frame.shellAt,Z.shellAt]
  have values : ys.map (value p)=fs.map (value Z.z) := by
    rw [List.map_map];apply List.map_congr_left;intro t ht
    have live:=S.fees.2.2.2.2.2.2.1 _ (inNames _ ht)
    simp only [Function.comp_apply,mapTri,value]
    rw [Z.localSite _ (live _ (by simp [nodes])),Z.localSite _ (live _ (by simp [nodes])),Z.localSite _ (live _ (by simp [nodes]))]
  have fullLength : full.length = 14 := R.valid.1.2.2.2.1
  simpa only [sum,values,ys,List.length_map,fullLength,Nat.cast_ofNat,mul_assoc] using pay
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm unitDisk_iff)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
private theorem numbered_deep : ∀(p : Fin 6) (s : GSite), 10 ≤ s.val → s.val < 13 →
    ∃j : Fin 3,s=gcore (⟨(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.move p.val (10+j.val))%13,by omega⟩:Site13) := by decide
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl} {R : SectorRoute D Q W L}

theorem zero_deep (R : SectorRoute D Q W L) (M : CappedMinimum 29 n r d) (hn : n=29)
    (auto : Autonomous d mark r D.labels Q) (cap : r≤(Root.cap:ℝ)) :
    ∃j : Fin 3,length (corept R (R.model.deep j.val))≤r := by
  subst n
  obtain ⟨z,hz⟩:=M.covering.2 (0,0) ((unitDisk_iff _).mpr (by norm_num [sqNorm]))
  obtain ⟨u,eq⟩:=Finite.surjective_of_injective (R.injective auto) z
  have norm (x : GSite) : length (R.pt x)=length (d (R.go x)) := by simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.SectorRoute.pt,length,orient_norm]
  have small : length (R.pt u)≤r := by
    rw [norm,eq]
    have hz' : sqDist (d z) (0,0)≤r^2 := (sqDist_swap _ _).trans_le hz
    have len:=length_le_radius_of_sqDist_le M.covering.1 hz'
    simpa only [length_vsub_zero] using len
  have wall : 4*r<1 := by
    have h : 4*(Root.cap : ℝ)<1 := by norm_num [Root.cap]
    linarith only [cap,h]
  obtain ⟨out,rim⟩:=radial_lengths R.frame M.covering.1 cap
  by_cases own:13≤u.val
  · let i : Hand:=⟨u.val-13,by omega⟩
    have eq:u=gowner i := by ext;dsimp [gowner,i];omega
    rw [eq,R.pt_owner] at small
    exfalso;linarith only [out i,wall,small,M.covering.1]
  by_cases ring:u.val<10
  · let j : Shell:=⟨u.val,ring⟩
    have eq : u=gcore (shell13 j) := Fin.ext rfl
    rw [eq,R.pt_shell] at small
    exfalso;linarith only [rim j,wall,small]
  obtain ⟨j,address⟩:=numbered_deep R.model.perm u (by omega) (by omega)
  exact ⟨j,by simpa only [address,corept,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Sector.deep] using small⟩

theorem nearby (R : SectorRoute D Q W L) (M : CappedMinimum 29 n r d) (hn : n=29)
    (auto : Autonomous d mark r D.labels Q) (cap : r≤(Root.cap:ℝ)) {j : Fin 3}
    (adj : R.model.triangle ∨ j=1) :
    sqNorm (corept R (R.model.deep j.val)) ≤ (nearRate:ℝ)*(Root.cap:ℝ)^2 := by
  obtain ⟨k,origin⟩:=zero_deep R M hn auto cap
  have b:=neighbor_dist R M ((topology R).2.2 j k adj)
  have tr:=length_vsub_triangle (corept R (R.model.deep j.val)) (corept R (R.model.deep k.val)) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tr
  have ub : length (corept R (R.model.deep j.val))≤3/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ) := by
    have x : 3*(Root.cap:ℝ)≤3/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ):=by norm_num [DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q,Root.cap]
    linarith only [tr,origin,b,cap,x]
  have result:=pow_le_pow_left₀ (length_nonneg _) ub 2
  rw [length_sq] at result
  apply result.trans;norm_num [nearRate,DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q,Root.cap]

theorem pure_norms (S : Selected R) (Z : Actual S) (M : CappedMinimum 29 n r d) (hn : n=29)
    (auto : Autonomous d mark r D.labels Q) (cap : r≤(Root.cap:ℝ)) (G : Group) (i : Node) :
    (permitted S.layout S.sheet G (.floor i) → eval Z.z G.terms≤(G.cap:ℝ)*(Root.cap:ℝ)^2) ∧
    (∀ weak,permitted S.layout S.sheet G (.interior i weak) → eval Z.z G.terms≤(G.cap:ℝ)*(Root.cap:ℝ)^2) := by
  let site:=mapSite S.layout i
  have scaled (c : ℚ) (hc:c≤G.cap) : (c:ℝ)*(Root.cap:ℝ)^2≤(G.cap:ℝ)*(Root.cap:ℝ)^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  constructor
  · rintro ⟨hw,hs,price,eq⟩
    let j : Shell:=⟨site.val,hs⟩
    have v : vertex R.model S.layout i=shell13 j:=by simp [vertex,recolor,site,hs,j,shell13,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite]
    have floor:=(radial_target R.frame M.covering.1 cap cap le_rfl).2 j
    rw [eq]
    apply le_trans _ (scaled _ price)
    simp only [eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Z.localSite _ hw,v,corept,R.pt_shell]
    push_cast;linarith only [floor]
  · rintro weak ⟨hw,ds,ok,price,eq⟩
    rw [eq]
    apply le_trans _ (scaled _ price)
    have v : vertex R.model S.layout i=R.model.deep (site.val-10):=by simp [vertex,recolor,site,not_lt.mpr ds]
    simp only [eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Z.localSite _ hw,v]
    cases weak with
    | true=>
      have wall:=M.radial_wall (R.relabel (R.model.deep (site.val-10)))
      simp [weakRate,corept,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.SectorRoute.pt,R.go_core,orient_norm,Root.cap]
      linarith only [wall,sq_nonneg r]
    | false=>
      let j : Fin 3:=⟨site.val-10,by have h:=site.isLt;omega⟩
      have cond : R.model.triangle ∨ j=1 := by
        rcases ok with hf|kind|named
        · contradiction
        · exact Or.inl (S.sites.2.2.1 kind)
        · right;apply Fin.ext;dsimp [j,site];omega
      simpa only [Bool.false_eq_true,ite_false,Rat.cast_one,one_mul,add_zero] using nearby R M hn auto cap (j:=j) cond
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
