module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore
public import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Marks
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Dominant.Triangle.Marks
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.Rim
open Classification.EighteenFan Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem third (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    ∃ z∈deepSites M.diagram.center,(P.insideFace i).val={P.vertex i,P.vertex (finRotate P.size i),z} := by
  let D:=M.diagram
  let f:=P.insideFace i
  obtain ⟨z,zf,af,bf,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (P.inside_edge i)
  have labels:=face_vertices_of_three D.normalizedCover f ab az bz af bf zf
  refine ⟨z,Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root (P.inside_subset i zf),?_⟩,labels⟩
  intro hs
  have incl : f.val⊆shellSites D.center:=by
    rw [labels]
    exact Finset.insert_subset (Finset.mem_inter.mp (P.vertex_mem i)).2 (Finset.insert_subset
      (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2 (Finset.singleton_subset_iff.mpr hs))
  exact Finset.notMem_empty f (free ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl⟩ : f∈shellTriangles D))

theorem no_tips (free : shellTriangles M.diagram=∅) : Classification.B16Profile.SixteenProfile.Shell.tips M P=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  let k:=(finRotate P.size).symm i
  have rot : finRotate P.size k=i:=(finRotate P.size).apply_symm_apply i
  have mem:= (Classification.B16Profile.SixteenProfile.Shell.rim_inside M P k).2
  rw [rot] at mem
  have e:=Classification.B16Profile.SixteenProfile.Shell.unique_inside M P hi ((P.inside_subset k).trans (originalBlock_subset M.root)) ((P.inside_subset i).trans (originalBlock_subset M.root))
    mem (Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i).1
  have same:=Classification.B17Profile.Path.SeventeenProfile.inside_injective_of_thirds M P (third M P free) e
  exact P.consecutive_ne M.diagram.normalizedCover k (congrArg P.vertex (same.trans rot.symm))

theorem rim (hk : P.size=9) (free : shellTriangles M.diagram=∅) : Nonempty (OriginalRim M P hk) := by
  have empty:=no_tips M P free
  choose d dep faces using third M P free
  let W : Word M P:=⟨fun i=>P.insideFace i.val,fun i=>d i.val,fun i=>dep i.val,
    fun i=>by simpa [finish,empty] using faces i.val,fun _ _=>rfl⟩
  have next {n : ℕ} (h : n=9) (i : Fin 9) : finRotate n (i.cast h.symm)=(finRotate 9 i).cast h.symm:=by subst n;rfl
  let T : Tour (Classification.B16Profile.SixteenProfile.Shell.tips M P) 9:=⟨fun i=>i.cast hk.symm,fun _ _ e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val e),
    fun i=>⟨fun _=>⟨i.cast hk,Fin.ext rfl⟩,fun _=>by rw [empty];simp⟩,
    fun i=>by simpa [advance,empty] using next hk i⟩
  exact ⟨⟨W,T,fun _=>rfl,fun _=>rfl,empty⟩⟩

theorem deep_in_rim (free : shellTriangles M.diagram=∅)
    (i : Fin P.size) : ∃ d,(P.insideFace i).val∩deepSites M.diagram.center={d} := by
  obtain ⟨d,hd,labels⟩:=third M P free i
  have sh (j : Fin P.size) : P.vertex j∉deepSites M.diagram.center:=
    fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem j)).2
  refine ⟨d,?_⟩; rw [labels]
  ext p
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,m⟩; exact (h.resolve_left (fun e=>sh _ (e ▸ m))).resolve_left (fun e=>sh _ (e ▸ m))
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl),hd⟩

theorem outside_rim {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) (K : Classification.B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z)
    (free : shellTriangles M.diagram=∅)
    (core : (layer M.diagram (interiorSites M.diagram.center) 3).card=13) (size : P.size=9) :
    let F:=layer M.diagram (interiorSites M.diagram.center) 3
    let I:=Finset.univ.image P.insideFace
    F\I={K.t,K.l,K.m,K.r} ∧ K.t≠K.l ∧ K.t≠K.m ∧ K.t≠K.r ∧ K.l≠K.m ∧ K.l≠K.r ∧ K.m≠K.r := by
  let D:=M.diagram
  let F:=layer D (interiorSites D.center) 3
  let I:=Finset.univ.image P.insideFace
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have tx : x∈K.t.val:=by rw [K.central]; simp
  have ty : y∈K.t.val:=by rw [K.central]; simp
  have tz : z∈K.t.val:=by rw [K.central]; simp
  have tl : K.t≠K.l:=fun e=>K.left.2.2 (e ▸ tz)
  have tm : K.t≠K.m:=fun e=>K.middle.2.2 (e ▸ ty)
  have tr : K.t≠K.r:=fun e=>K.right.2.2 (e ▸ tx)
  have lm : K.l≠K.m:=fun e=>K.middle.2.2 (e ▸ K.left.2.1)
  have lr : K.l≠K.r:=fun e=>K.right.2.2 (e ▸ K.left.1)
  have mr : K.m≠K.r:=fun e=>K.right.2.2 (e ▸ K.middle.1)
  have outside {a b : Fin D.m} (ab : a≠b) (da : a∈deepSites D.center) (db : b∈deepSites D.center)
      {f : D.Face} (af : a∈f.val) (bf : b∈f.val) : f∈F\I:=by
    refine Finset.mem_sdiff.mpr ⟨at_deep D da af,?_⟩
    intro hf
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨u,hu⟩:=deep_in_rim M P free i
    have a' : a∈({u}:Finset _):=hu ▸ Finset.mem_inter.mpr ⟨af,da⟩
    have b' : b∈({u}:Finset _):=hu ▸ Finset.mem_inter.mpr ⟨bf,db⟩
    exact ab ((Finset.mem_singleton.mp a').trans (Finset.mem_singleton.mp b').symm)
  have cover : ({K.t,K.l,K.m,K.r}:Finset D.Face)⊆F\I:=Finset.insert_subset (outside xy dx dy tx ty)
    (Finset.insert_subset (outside xy dx dy K.left.1 K.left.2.1) (Finset.insert_subset (outside xz dx dz K.middle.1 K.middle.2.1)
    (Finset.singleton_subset_iff.mpr (outside yz dy dz K.right.1 K.right.2.1))))
  have sub : I⊆F:=by
    intro f hf; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr ((P.inside_subset i).trans (originalBlock_subset M.root))
  have ic : I.card=9:=by dsimp only [I]; rw [Finset.card_image_of_injective _ (Classification.B17Profile.Path.SeventeenProfile.inside_injective_of_thirds M P (third M P free))]; simpa using size
  have rest : (F\I).card=4:=by rw [Finset.card_sdiff_of_subset sub,ic,core]
  refine ⟨(Finset.eq_of_subset_of_card_le cover ?_).symm,tl,tm,tr,lm,lr,mr⟩
  rw [rest]
  simp [tl,tm,tr,lm,lr,mr]

theorem charge (hk : P.size=9) (free : shellTriangles M.diagram=∅)
    (core : (layer M.diagram M.diagram.interiorSites 3).card=13)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    (x : Fin M.diagram.m) (hx : x∈t.val) (R : OriginalRim M P hk) :
    (fiber M P R.W x).card+3=(neighbors M.diagram.center x).card := by
  let D:=M.diagram
  have dx : x∈deepSites D.center:=fd ▸ hx
  have inj : Function.Injective R.W.inner := by
    intro i j eq
    rw [R.inner,R.inner] at eq
    exact Subtype.ext (Classification.B17Profile.Path.SeventeenProfile.inside_injective_of_thirds M P (third M P free) eq)
  have inc:=incidence_of_injective M P R.W inj dx
  rw [residue_eq R free] at inc
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp (show (t.val.erase x).card=2 by rw [Finset.card_erase_of_mem hx,t.card])
  have yy : y∈t.val.erase x:=by rw [others];simp
  have zz : z∈t.val.erase x:=by rw [others];simp
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp yy
  obtain ⟨zx,hz⟩:=Finset.mem_erase.mp zz
  have labels:=face_vertices_of_three D.normalizedCover t yx.symm zx.symm yz hx hy hz
  obtain ⟨K⟩:=Classification.B17Profile.Marked.SeventeenProfile.patch D yx.symm zx.symm yz (fd.symm.trans labels) t labels
  obtain ⟨outside,tl,tm,_,lm,_,_⟩:=outside_rim M P yx.symm zx.symm yz
    (fd.symm.trans labels) K free core hk
  have rest : Classification.EighteenEar.residual M P={K.t,K.l,K.m,K.r}:=outside
  have tx : x∈K.t.val:=by rw [K.central];simp
  have bill : ((Classification.EighteenEar.residual M P).filter (fun f=>x∈f.val)).card=3:=by
    rw [rest,Finset.filter_insert,ite_eq_left tx,Finset.filter_insert,ite_eq_left K.left.1,
      Finset.filter_insert,ite_eq_left K.middle.1,Finset.filter_singleton,ite_eq_right K.right.2.2,
      Finset.card_insert_of_notMem (by simp [tl,tm]),Finset.card_insert_of_notMem (by simp [lm]),
      show (insert K.m (∅ : Finset _)).card=1 from by simp]
  omega

theorem with_actual_word (hk : P.size=9) (free : shellTriangles M.diagram=∅)
    (core : (layer M.diagram M.diagram.interiorSites 3).card=13)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center)
    {x : Fin M.diagram.m} (hx : x∈t.val) :
    ∃w : I→Fin 3,Classification.EighteenFan.Bands.freq w 0+3=(neighbors M.diagram.center x).card ∧
      (∀j,∃v∈t.val,Classification.EighteenFan.Bands.freq w j+3=(neighbors M.diagram.center v).card) ∧ (∀j,Classification.EighteenFan.Bands.cuts w j≤2) ∧
      ∀a b : ℕ,Seams a b → (∃ k : I,(∀i,w (k+i)=paint a b i) ∨ (∀i,w (k+i)=swap (paint a b i))) →
        Nonempty (Marking M P hk a b):=by
  let D:=M.diagram
  obtain ⟨R⟩:=rim M P hk free
  obtain ⟨y,z,yz,others⟩:=Finset.card_eq_two.mp (show (t.val.erase x).card=2 by rw [Finset.card_erase_of_mem hx,t.card])
  have yy : y∈t.val.erase x:=by rw [others];simp
  have zz : z∈t.val.erase x:=by rw [others];simp
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp yy
  obtain ⟨zx,hz⟩:=Finset.mem_erase.mp zz
  have labels:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover t yx.symm zx.symm yz hx hy hz
  let site : Fin 3→Fin D.m:=![x,y,z]
  have inj : Function.Injective site:=by intro i j;fin_cases i <;> fin_cases j <;> simp [site,yx,yx.symm,zx,zx.symm,yz,yz.symm]
  have hits (j : Fin 3) : site j∈t.val:=by fin_cases j <;> simp [site,labels]
  let coord:=fun i=>R.W.apex (index R.T i)
  let w:=fun i : I=>if coord i=x then (0:Fin 3) else if coord i=y then 1 else 2
  have readWord (i : I) : site (w i)=coord i:=by
    have atD:=R.W.depth (index R.T i)
    rw [←fd,labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at atD
    change coord i=x ∨ coord i=y ∨ coord i=z at atD
    rcases atD with h|h|h <;> simp [site,w,h,yx,zx,yz.symm]
  have eq (i : I) (j : Fin 3) : w i=j ↔ coord i=site j:=⟨fun h=>(readWord i).symm.trans (congrArg site h),
    fun h=>inj ((readWord i).trans h)⟩
  have freq (j : Fin 3) : Classification.EighteenFan.Bands.freq w j+3=(neighbors D.center (site j)).card:=by
    have tally : Classification.EighteenFan.Bands.freq w j=(fiber M P R.W (site j)).card:=by simp only [Classification.EighteenFan.Bands.freq,eq];exact tour_frequency M P R.W R.T _
    rw [tally];exact charge M P hk free core t fd (site j) (hits j) R
  have two (j : Fin 3) : Classification.EighteenFan.Bands.cuts w j≤2:=by
    have same : Classification.EighteenFan.Bands.cuts w j=(border R.W R.T (site j)).card:=by simp only [Classification.EighteenFan.Bands.cuts,ne_eq,eq,border,coord]
    rw [same];exact triangle_borders R.W R.T t fd (site j) (fd ▸ hits j)
  refine ⟨w,freq 0,fun j=>⟨site j,hits j,freq j⟩,two,?_⟩
  intro a b' seams choice
  obtain ⟨k,choice⟩:=choice
  have stamp (v : Fin 3→Fin D.m) (unique : Function.Injective v) (mem : ∀j,v j∈t.val)
      (word : ∀i,coord (k+i)=v (paint a b' i)) : Nonempty (Marking M P hk a b'):=by
    let b:=R.T.site k
    have moved (i : I) : Classification.TwoFanTours.index hk b i=R.T.site (k+i):=by simp [Classification.TwoFanTours.index,b,R.site]
    refine ⟨⟨b,v,?_,?_,⟨t,?_⟩,unique,fun j => fd ▸ mem j⟩⟩
    · intro i
      have f:=consecutive R.W R.T (k+i)
      rw [R.inner] at f
      change (P.insideFace (R.T.site (k+i))).val={_,_,coord (k+i)} at f
      simpa only [Classification.TwoFanTours.vertex,moved,Classification.EighteenFan.Bands.rotate,word] using f
    · intro j
      let v1:=port a b' j;let v0:=(finRotate 9).symm v1
      have ends : paint a b' v0=j ∧ paint a b' v1=finRotate 3 j:=
        seams j
      have rot : finRotate 9 (k+v0)=k+v1:=by rw [Classification.EighteenFan.Bands.rotate];simp [v0]
      have last:= (Classification.B16Profile.SixteenProfile.Rim.direction R.W R.T (k+v0)).2
      have first:= (Classification.B16Profile.SixteenProfile.Rim.direction R.W R.T (k+v1)).1
      change VoronoiAdjacent D.center (coord (k+v0)) (P.vertex (R.T.site (finRotate 9 (k+v0)))) at last
      change VoronoiAdjacent D.center (coord (k+v1)) (P.vertex (R.T.site (k+v1))) at first
      rw [word,ends.1,rot] at last
      rw [word,ends.2] at first
      have edge:=Classification.NineShellEars.face_adjacent D t (unique.ne ((show ∀u : Fin 3,u≠finRotate 3 u by decide) j)) (mem j) (mem _)
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points edge
        (by simpa only [Classification.TwoFanTours.vertex,moved,v1] using first) (by simpa only [Classification.TwoFanTours.vertex,moved,v1] using last.symm)
    · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover t (unique.ne (by decide : (0:Fin 3)≠1))
        (unique.ne (by decide : (0:Fin 3)≠2)) (unique.ne (by decide : (1:Fin 3)≠2)) (mem 0) (mem 1) (mem 2)
  rcases choice with direct|flip
  · exact stamp site inj hits (fun i=>(readWord _).symm.trans (congrArg site (direct i)))
  · have perm : Function.Injective swap:=by decide +kernel
    exact stamp (site ∘ swap) (inj.comp perm) (fun j=>hits _) (fun i=>(readWord _).symm.trans (congrArg site (flip i)))

private theorem equal_pattern : ∀ w : I→Fin 3,
    (∀j,Classification.EighteenFan.Bands.freq w j=3) → (∀j,Classification.EighteenFan.Bands.cuts w j≤2) →
    ∃k : I,(∀i,w (k+i)=paint 3 3 i) ∨ (∀i,w (k+i)=swap (paint 3 3 i)) := by native_decide

/-- All thirteen labelled faces of the three-three-three core remain actual at a root with a leaf. -/
theorem marking (hk : P.size=9) (core : (layer M.diagram M.diagram.interiorSites 3).card=13)
    (t : M.diagram.Face) (fd : t.val=deepSites M.diagram.center) (free : shellTriangles M.diagram=∅)
    (six : ∀v∈t.val,(neighbors M.diagram.center v).card=6) : Nonempty (Marking M P hk 3 3) := by
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<t.val.card by rw [t.card];decide)
  obtain ⟨w,_,freq,cuts,install⟩:=with_actual_word M P hk free core t fd hx
  have counts (j : Fin 3) : Classification.EighteenFan.Bands.freq w j=3 := by
    obtain ⟨v,hv,f⟩:=freq j
    have eq:=six v hv
    omega
  exact install 3 3 (by unfold Seams;decide +kernel) (equal_pattern w counts cuts)

/-- A real nine-shell single-leaf disk either pays at least a fifth of a face in its
own core, or supplies an original labelling of the thirteen triangles of the equal fan. -/
theorem fromModel (hm : M.diagram.m≤30) (hb : M.diagram.B=17) (S : Classification.OriginalShape.Shape M P)
    (hk : P.size=9) (three : (deepSites M.diagram.center).card=3) {p x : Fin M.diagram.m}
    (one : Classification.ShortCaps.annex M={x}) (L : Classification.ShortCaps.PhysicalLeaf M.diagram p x) :
    (∃v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≠6 ∧
      (1/5:ℝ)≤∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,B16.TwoFiveStars.tax M.diagram.rho f) ∨
      Nonempty (Marking M P hk 3 3) := by
  rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore.physical M P hm hb S hk three one L with ⟨v,d,n,tax⟩|⟨t,fd,free,six⟩
  · exact Or.inl ⟨v,d,n,le_trans (by norm_num) tax⟩
  · apply Or.inr
    refine marking M P hk ?_ t fd free six
    rw [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCore.core_eq M one L]
    change (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root)).card=13
    rw [B16.Individual.RimFlux.count_eq]
    have a:=S.faces
    have b:=S.partition
    omega

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineChart
