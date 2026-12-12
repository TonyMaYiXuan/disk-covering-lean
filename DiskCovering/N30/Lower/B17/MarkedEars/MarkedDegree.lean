module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree
open Rings.RingMesh Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators Fin.NatCast
variable {k : Nat} [NeZero k]

def link (fs : Cells) (i j : Fin 13) : Bool:=
  decide (i≠j ∧ ∃t∈fs,i.val∈t ∧ j.val∈t)
def localDeg (fs : Cells) (i : Fin 13) := (Finset.univ.filter (link fs i · = true)).card

def atName (fs : Cells) (s : Motion k) (w : Code k) (i : Fin 13) :=
  localDeg fs i + if h:i.val<k then widthAt w (s.rimEquiv.symm ⟨i.val,h⟩)+1 else 0

def feasible (fs : Cells) (s : Motion k) (w : Code k) : Prop:=
  (∀i,4≤atName fs s w i) ∧ (∃i,atName fs s w i≤5) ∧
    ∀i j,link fs i j=true→¬(atName fs s w i=4 ∧ atName fs s w j=4)
instance (fs : Cells) (s : Motion k) (w : Code k) : Decidable (feasible fs s w):=by unfold feasible;infer_instance

def licit (k : Nat) (fs : Cells) : Prop:=
  (∀i : Fin 13,k ≤ i.val→localDeg fs i≤8) ∧
    (Finset.univ.filter (fun i : Fin 13=>k ≤ i.val ∧ localDeg fs i=4)).card≤1
instance (fs : Cells) : Decidable (licit k fs):=by unfold licit;infer_instance

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
variable (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
local notation "D" => M.diagram
local notation "G" => M.diagram.center

include hm hb whole N in
theorem onto : Finset.univ.image inside=Q D:=by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv;obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hv;exact whole ▸ N.interior u
  · rw [Finset.card_image_of_injective _ N.distinct,Finset.card_univ,Fintype.card_fin]
    have c:=owner_partition D;change M.diagram.B+(Q D).card=M.diagram.m at c;omega

include hm hb whole N in
theorem rows (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) :
    fs.image (Finset.image (fun n : Nat=>inside (n:Fin 13)))=(DiskCovering.N30.Lower.B17.Leaf.core M).image Subtype.val:=by
  let lab (i : Nat):=inside (i:Fin 13)
  have left (t : Cell) (h:t∈fs) : (t.image lab).image (fun v=>originalTag M (inside:=inside) v)=t:=by
    rw [Finset.image_image]
    trans t.image id
    · apply Finset.image_congr;intro a ha
      have small:=N.bounds t h a ha
      have recover:=Unmarked.ZeroTaxPhysical.tagged M P hk p N a
      simpa only [lab,Function.comp_apply,id_eq,originalName,ite_eq_left small,Unmarked.ZeroTaxAtlas.tag,min_eq_left small.le] using recover
    · simp
  have inj : Set.InjOn (Finset.image lab) (fs:Set Cell):=by
    intro t ht u hu eq
    rw [←left t ht,←left u hu,eq]
  apply Finset.eq_of_subset_of_card_le
  · rintro x hx
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨f,m,labels⟩:=N.original t ht
    exact Finset.mem_image.mpr ⟨f,m,labels⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injOn inj,size,
      (Unmarked.ZeroAreas.sizes M P hm hb whole S).1,hk]

include hm hb whole N in
theorem sides (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) (i j : Fin 13) :
    link fs i j=true ↔ VoronoiAdjacent G (inside i) (inside j):=by
  have stored:=rows M P hk hm hb whole p N S size
  rw [link,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,t,mem,a,b⟩
    obtain ⟨f,_,labels⟩:=N.original t mem
    apply Classification.ShortCaps.original_pair D (f:=f) (N.distinct.ne ne)
    · rw [labels];exact Finset.mem_image.mpr ⟨_,a,by simp⟩
    · rw [labels];exact Finset.mem_image.mpr ⟨_,b,by simp⟩
  · intro edge
    obtain ⟨f,fi,fj,sub⟩:=Classification.TwoFanSatellite.original_edge_has_face_via_filling M.diagram.normalizedCover M.root M.deep
      (Classification.TwoFanSatellite.fills M) (by have h:=M.block_size;omega) (N.interior i) (N.interior j) edge
    have fm:f∈DiskCovering.N30.Lower.B17.Leaf.core M:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub⟩
    obtain ⟨t,tm,eq⟩:=Finset.mem_image.mp (stored.symm ▸ Finset.mem_image_of_mem Subtype.val fm)
    have get (v : Fin 13) (fv:inside v∈f.val):v.val∈t:=by
      obtain ⟨u,um,e⟩:=Finset.mem_image.mp (eq.symm ▸ fv)
      have uv:=congrArg Fin.val (N.distinct e)
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (N.bounds t tm u um)] at uv
      exact uv ▸ um
    exact ⟨fun a=>edge.1 (congrArg inside a),t,tm,get i fi,get j fj⟩

include hm hb whole N in
theorem inner (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) (i : Fin 13) :
    localDeg fs i=((neighbors G (inside i)).filter (·∈Q D)).card:=by
  let A:=Finset.univ.filter fun j=>link fs i j=true
  have im:A.image inside=(neighbors G (inside i)).filter (·∈Q D):=by
    ext v
    constructor
    · intro h
      obtain ⟨x,mem,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨mem_neighbors.mpr ((sides M P hk hm hb whole p N S size i x).mp (Finset.mem_filter.mp mem).2),
        whole ▸ N.interior x⟩
    · intro h
      obtain ⟨adj,iv⟩:=Finset.mem_filter.mp h
      obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ((onto M P hk hm hb whole p N).symm ▸ iv)
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sides M P hk hm hb whole p N S size i u).mpr (mem_neighbors.mp adj)⟩,rfl⟩
  rw [←im,Finset.card_image_of_injective _ N.distinct];rfl

include hm hb whole N in
theorem actual (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) (lim:k≤13)
    (q s : Motion k) (sites : ∀j,q.site j=p.site (s.site j)) (w : Code k)
    (sync : Synchronized M P hk q whole w) (i : Fin 13) :
    atName fs s w i=(neighbors G (inside i)).card:=by
  have pair:=Finset.card_filter_add_card_filter_not (s:=neighbors G (inside i)) (·∈Q D)
  rw [atName,inner M P hk hm hb whole p N S size]
  split
  next sh=>
    let a : Fin k:=⟨i.val,sh⟩
    let j:=s.rimEquiv.symm a
    have sj:s.site j=a:=by rw [←site_equiv];exact s.rimEquiv.apply_symm_apply _
    have orig:inside i=P.vertex (receiver hk q j):=by
      have is:(a.val:Fin 13)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [←is,N.shallow]
      change _=P.vertex ((q.site j).cast hk.symm)
      rw [sites,sj];rfl
    rw [sync.widths,←Whole.Eleven.ElevenCatalog.outer_count M P whole,←orig]
    exact pair
  next off=>
    have deep:inside i∈deepSites G:=by
      refine Finset.mem_sdiff.mpr ⟨show inside i∈Q D from whole ▸ N.interior i,?_⟩
      simpa using Unmarked.ZeroTaxPhysical.deep M P hk p N (Nat.le_of_not_lt off) i.isLt lim
    have all:(neighbors G (inside i)).filter (·∈Q D)=neighbors G (inside i):=by
      ext z
      simp only [Finset.mem_filter,and_iff_left_iff_imp]
      intro hz
      exact deep_neighbor_interior (Finset.mem_sdiff.mp deep).1 (Finset.mem_sdiff.mp deep).2 (mem_neighbors.mp hz)
    rw [all,Nat.add_zero]

include hm hb whole N in
theorem rules (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) (lim:k≤13)
    (q s : Motion k) (sites : ∀j,q.site j=p.site (s.site j)) (w : Code k)
    (sync : Synchronized M P hk q whole w) (low : ∃v∈Q D,(neighbors G v).card≤5) : feasible fs s w:=by
  have eq:=actual M P hk hm hb whole p N S size lim q s sites w sync
  have interior (v : Fin 13):inside v∈Q D:=whole ▸ N.interior v
  refine ⟨fun i=>(eq i).symm ▸ interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
    (mem_interiorSites.mp (interior i)),?_,?_⟩
  · obtain ⟨v,h,lo⟩:=low
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ((onto M P hk hm hb whole p N).symm ▸ h)
    exact ⟨u,(eq u).symm ▸ lo⟩
  · intro i j e h
    exact Classification.Quadrilateral.no_adjacent_four M (interior i) (interior j) ((eq i).symm.trans h.1) ((eq j).symm.trans h.2)
      ((sides M P hk hm hb whole p N S size i j).mp e)

include hm hb whole N in
theorem deep_rules (S : Classification.OriginalShape.Shape M P) (size : fs.card=24-k) (sz:k=10 ∨ k=11)
    (ear : ears D=1) (q s : Motion k) (sites : ∀j,q.site j=p.site (s.site j)) (w : Code k)
    (sync : Synchronized M P hk q whole w) : licit k fs:=by
  have lim:k≤13:=by omega
  have full:P.size=10 ∨ P.size=11:=hk.symm ▸ sz
  have deep (i : Fin 13) (h:k ≤ i.val) : inside i∈deepSites G:=by
    refine Finset.mem_sdiff.mpr ⟨show inside i∈Q D from whole ▸ N.interior i,?_⟩
    simpa using Unmarked.ZeroTaxPhysical.deep M P hk p N h i.isLt lim
  have deg (i : Fin 13) (h:k ≤ i.val) : localDeg fs i=(neighbors G (inside i)).card:=by
    simpa only [atName,dite_eq_right (Nat.not_lt.mpr h),Nat.add_zero] using
      actual M P hk hm hb whole p N S size lim q s sites w sync i
  refine ⟨fun i h=>(deg i h).symm ▸ DeepGeometry.DeepEarCeiling.eight M P hm hb whole S full ear (deep i h),?_⟩
  let A:=Finset.univ.filter fun i : Fin 13=>k ≤ i.val ∧ localDeg fs i=4
  have sub:A.image inside⊆(deepSites G).filter (fun z=>(neighbors G z).card=4):=by
    intro z hz
    obtain ⟨i,mem,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨di,di4⟩:=(Finset.mem_filter.mp mem).2
    exact Finset.mem_filter.mpr ⟨deep i di,(deg i di).symm.trans di4⟩
  change A.card≤1
  rw [←Finset.card_image_of_injective _ N.distinct]
  exact (Finset.card_le_card sub).trans ((DeepGeometry.DeepLimits.physical M P hm hb whole S full).one_four ear)

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree
