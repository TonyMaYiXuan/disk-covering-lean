module

public import DiskCovering.N30.Lower.B16.K10.BareData
meta import DiskCovering.N30.Lower.B16.K10.BareData
public import DiskCovering.N30.Lower.B16.K12.BareData
meta import DiskCovering.N30.Lower.B16.K12.BareData
public import DiskCovering.N30.Lower.B17.Base16.Geometry000
meta import DiskCovering.N30.Lower.B17.Base16.Geometry000
public import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry027
public import DiskCovering.N30.Lower.B17.Base16.Geometry037
meta import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry177
meta import DiskCovering.N30.Lower.B17.Base16.Geometry177
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry230
meta import DiskCovering.N30.Lower.B17.Base16.Geometry230
public import DiskCovering.N30.Lower.B17.Base16.Geometry245
meta import DiskCovering.N30.Lower.B17.Base16.Geometry245
public import DiskCovering.N30.Lower.B17.Base16.Geometry246
meta import DiskCovering.N30.Lower.B17.Base16.Geometry246
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.LimitDiagram Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z deep)
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open scoped BigOperators Topology
noncomputable section

variable {n:ℕ} {ρ:ℝ} (G E:Diagram n ρ) (eq:shape E=shape G)

def site (z:Fin G.val.m):Fin E.val.m:=Fin.cast E.property.symm (Fin.cast G.property z)

include eq in
theorem copy (f:G.val.Face):∃g:E.val.Face,labels E g=labels G f:=by
  have mem:labels G f∈(shape G).1:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [←eq] at mem
  obtain ⟨g,_,yes⟩:=Finset.mem_image.mp mem
  exact ⟨g,yes⟩

def face (f:G.val.Face):E.val.Face:=Classical.choose (copy G E eq f)

theorem synced (f:G.val.Face):labels E (face G E eq f)=labels G f:=Classical.choose_spec (copy G E eq f)

theorem hit (f:G.val.Face) (z:Fin G.val.m):site G E z∈(face G E eq f).val ↔ z∈f.val:=by
  rw [←B15.PositiveCells.StarSamples.at_vertex E,←B15.PositiveCells.StarSamples.at_vertex G,synced]
  simp only [site,Fin.cast_cast]

include eq in
theorem freeze (k:K) (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill.Frame G.val k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill.Frame E.val k,
    ∀i:Face,labels E (A.F i)=labels G (H.F i):=by
  let w:=fun z:Z=>site G E (H.v z)
  let f:=fun i:Face=>face G E eq (H.F i)
  have inject:Function.Injective f:=by
    intro i j same
    have e:=congrArg (labels E) same
    simp only [f,synced] at e
    exact H.F.injective (B15.PositiveCells.StarSamples.injective G e)
  have onto:Function.Surjective (site G E):=by
    intro x;exact ⟨site E G x,Fin.ext rfl⟩
  have tags (i:Face):(f i).val=(tri k i).image w:=by
    ext x
    obtain ⟨z,rfl⟩:=onto x
    rw [show site G E z∈(f i).val ↔ z∈(H.F i).val from hit G E eq _ _,H.tags]
    simp only [Finset.mem_image]
    exact ⟨fun ⟨u,iu,e⟩=>⟨u,iu,congrArg (site G E) e⟩,fun ⟨u,iu,e⟩=>⟨u,iu,Fin.ext (by simpa only [w,site,Fin.val_cast] using congrArg Fin.val e)⟩⟩
  have free (j:Fin 3):w (deep j)∉unitBoundaryCells E.val.center:=by
    let x:=Fin.cast G.property (H.v (deep j))
    intro member
    have e:Fin.cast E.property.symm x∈unitBoundaryCells E.val.center:=member
    obtain ⟨i,b,own⟩:=(B15.PositiveCells.StarSamples.owner_code E x).mpr e
    rw [eq] at own
    exact H.interior j (by simpa [x] using (B15.PositiveCells.StarSamples.owner_code G x).mp ⟨i,b,own⟩)
  have stars (j:Fin 3):(inc k j).image f=DiskCovering.N30.Lower.B16.StarFaceGeometry.star E.val.center (w (deep j)):=by
    ext v
    obtain ⟨g,tagsG⟩:=copy E G eq.symm v
    have rebind:face G E eq g=v:=B15.PositiveCells.StarSamples.injective E ((synced G E eq g).trans tagsG)
    rw [←rebind,DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    change _ ↔ site G E (H.v (deep j))∈(face G E eq g).val
    rw [hit,←DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star,←H.links]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,e⟩
      have v':=congrArg (labels E) e
      simp only [f,synced] at v'
      exact ⟨a,ha,B15.PositiveCells.StarSamples.injective G v'⟩
    · rintro ⟨a,ha,e⟩
      exact ⟨a,ha,congrArg (face G E eq) e⟩
  exact ⟨⟨w,⟨f,inject⟩,tags,free,stars⟩,fun i=>synced G E eq (H.F i)⟩

variable {α:ℝ} (M:StrictModel α)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable (k:K) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k))

include T S in
theorem physical (live:0<debit k):∃A:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill.Frame D k,
    Finset.univ.image A.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
  have report:=verified k live
  have ids:(Finset.univ.image (tri k)).image (Finset.image S.point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by rw [report.1];exact S.originalFaces
  have present (i:Face):(tri k i).image S.point∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=
    ids ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let F:=fun i:Face=>(⟨(tri k i).image S.point,(Finset.mem_filter.mp (present i)).1⟩:M.diagram.Face)
  have all:Finset.univ.image F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
    ext g
    rw [←T.full]
    have on : g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root) ↔ g.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root):=by
      simp [DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,g.prop]
    rw [on,←ids,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨i,e⟩=>⟨i,congrArg Subtype.val e⟩,fun ⟨i,e⟩=>⟨i,Subtype.ext e⟩⟩
  have count:(Finset.univ.image F).card=(Finset.univ:Finset Face).card:=by
    have sz:=T.marked.shape.faces
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
    rw [all,←T.full]
    have cnt:=T.marked.shape.partition
    have cut:=T.partition
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  have fi:Function.Injective F:=fun i j h=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) h
  have stars (j:Fin 3):(inc k j).image F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (S.point (deep j)):=by
    ext g
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    have h (i:Face):S.point (deep j)∈(F i).val ↔ deep j∈tri k i:=by
      change S.point (deep j)∈(tri k i).image S.point ↔ _
      rw [Finset.mem_image]
      exact ⟨fun ⟨u,hu,e⟩=>S.point.injective e ▸ hu,fun h=>⟨_,h,rfl⟩⟩
    constructor
    · intro member
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp member
      exact (h i).mpr (Finset.mem_filter.mp hi).2
    · intro member
      have inner:=at_deep D (S.inside j) member
      have belongs:g∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (interiorSites M.diagram.center):=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(core_iff D g).mp inner⟩
      obtain ⟨i,_,e⟩:=Finset.mem_image.mp (all.symm ▸ belongs)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i).mp (e.symm ▸ member)⟩,e⟩
  exact ⟨⟨S.point,⟨F,fi⟩,fun _=>rfl,fun j=>mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside j)).1,stars⟩,all⟩

include T S in
/-- The full normalized area estimate holds on every diagram of the same
frozen trace, so its currency is the squared minimum radius in the limit. -/
theorem credit : PhysicalCredit M (debit k) := by
  by_cases live:0<debit k
  · obtain ⟨G,all⟩:=physical M P T hk k S live
    have seed:∃H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill.Frame (original M).val k,Finset.univ.image H.F=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces (original M).val.center (interiorSites (original M).val.center):=by
      rw [M.trace_initial];exact ⟨G,all⟩
    obtain ⟨H,core⟩:=seed
    let tag:=fun i:Face=>labels (original M) (H.F i)
    have sample (t:ℕ):(∑i:Face,B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i))≤
        (15*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(M.trace t).val.rho^2:=by
      obtain ⟨B,bind⟩:=freeze (original M) (M.trace t) (M.frozen t) k H
      have atFace (i:Face):B15.PositiveCells.StarSamples.value (points (M.trace t)) (tag i)=
          DiskCovering.N30.Lower.B16.StarFaceGeometry.area (B.F i) (M.trace t).val.rho*(M.trace t).val.rho^2:=by
        rw [show tag i=labels (M.trace t) (B.F i) from (bind i).symm]
        exact B15.PositiveCells.StarSamples.sample_value _ _
      simp_rw [atFace];rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareBill.budget _ k B live) (sq_nonneg _)
    have cont:Continuous (fun p:Slot M.count→Point=>∑i:Face,B15.PositiveCells.StarSamples.value p (tag i)):=by
      fun_prop [B15.PositiveCells.StarSamples.value,sites,orient,cross,vsub]
    have cap:=le_of_tendsto_of_tendsto' ((cont.tendsto _).comp M.trace_points)
      (tendsto_const_nhds.mul (M.trace_minimum.pow 2)) sample
    have same (i:Face):B15.PositiveCells.StarSamples.value M.positions (tag i)=B15.PositiveCells.OriginalRows.originalArea M (H.F i):=by
      simp only [tag,B15.PositiveCells.StarSamples.value,labels,B15.PositiveCells.OriginalRows.originalArea,originalCenter,←M.trace_sites]
    change (∑i:Face,B15.PositiveCells.StarSamples.value M.positions (tag i))≤
      (15*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)-(debit k:ℝ)/1000)*(optimalRadius M.count)^2 at cap
    simp_rw [same] at cap
    apply Exists.intro _;apply Exists.intro (debit k)
    refine ⟨Payment.central _ ?_,le_rfl⟩
    rw [coreDeficit,←core,Finset.sum_image H.F.injective.injOn,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [cap]
  · have zero:debit k=0:=by omega
    rw [zero];exact credit_zero M

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell decode)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit (ordered read reflection)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers (shellMove)
open DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles LongCells.Double.Source
open scoped Fin.NatCast
noncomputable section

def Prepared (k : Fin 2297) (p : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price) (g : I) (b : Bool) : Prop :=
  (p.faces.map (fun f=>f.sites (name g b (fun _=>11)))).Nodup ∧
    ∀f∈p.faces,f.sites (name g b (fun _=>11))∈decode k ∧
      ((f.a:I)+1=f.b ∨ (f.b:I)+1=f.c ∨ (f.c:I)+1=f.a)

def Clear (k : Fin 2297) (w : I→ℕ) : Prop :=
  ∀ (p : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Price),p∈DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.rows → p.ring.k=11 → DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.permitted k p.ring.debit →
    ∀ (g : I) (b : Bool),digits 11 p.ring.code=ordered w g b → ¬Prepared k p g b

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=11)

private theorem direction (f : M.diagram.Face) (central : f.val⊆Q) (i : Fin P.size)
    (a : P.vertex i∈f.val) (b : P.vertex (finRotate P.size i)∈f.val) :
    (P.vertex i,P.vertex (finRotate P.size i))∈directedEdges (positiveTriangle f) := by
  have fits:=directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph M.diagram.center) (positiveTriangle f) (positiveTriangle_valid M.diagram.normalizedCover f)
    (P.vertex i) (P.vertex (finRotate P.size i))
  rw [positiveTriangle_vertices] at fits
  rcases fits.mpr ⟨P.consecutive_ne M.diagram.normalizedCover i,a,b⟩ with yes|opposite
  · exact yes
  · have eq:=directed_edge_unique M.diagram.normalizedCover f (P.outsideFace i) _ opposite (P.outside_edge i)
    exact (P.outside_not_subset (originalBlock_subset M.root) i (eq ▸ central)).elim

private theorem next (j:I) : finRotate P.size (j.cast hk.symm)=(j+1).cast hk.symm := by
  apply Fin.ext
  simp only [finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]

private theorem marks (back : Bool) (f : M.diagram.Face) (central : f.val⊆Q) (a b c:I)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (adjacent : a+1=b ∨ b+1=c ∨ c+1=a)
    (points : I→Fin M.diagram.m) (ids : ∀j,points j=P.vertex ((reflection back j).cast hk.symm))
    (A : points a∈f.val) (B : points b∈f.val) (C : points c∈f.val) :
    Mark D back f (points a) (points b) (points c) := by
  have ri : Function.Injective (reflection back):=by cases back <;> first | exact Function.injective_id | exact Fin.rev_injective
  have inj : Function.Injective points:=by
    intro i j eq
    rw [ids,ids] at eq
    exact ri (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq)))
  have side {u v:I} (uv : u+1=v) (fu : points u∈f.val) (fv : points v∈f.val) :
      (if back then (points v,points u) else (points u,points v))∈directedEdges (positiveTriangle f) := by
    subst v
    cases back
    · have endId : finRotate P.size (u.cast hk.symm)=(u+1).cast hk.symm:=next M P hk u
      rw [ids] at fu fv
      simpa only [ids,reflection,Bool.false_eq_true,↓reduceIte,endId] using direction M P f central (u.cast hk.symm) fu (endId.symm ▸ fv)
    · have reverse : (u+1).rev+1=u.rev := (by decide : ∀j:I,(j+1).rev+1=j.rev) u
      have endId : finRotate P.size ((u+1).rev.cast hk.symm)=u.rev.cast hk.symm := (next M P hk _).trans (congrArg (Fin.cast hk.symm) reverse)
      rw [ids] at fu fv
      simpa only [ids,reflection,↓reduceIte,endId] using direction M P f central ((u+1).rev.cast hk.symm) fv (endId.symm ▸ fu)
  have rotate : ∀(rev:Bool)(t:M.diagram.Face)(x y z:Fin M.diagram.m),Mark D rev t x y z → Mark D rev t y z x := by
    rw [←M.trace_initial]
    exact fun _ _ _ _ _ m=>LongCells.SixPlain.Strips.Windows.rotate_mark M m
  rcases adjacent with first|second|third
  · exact ⟨side first A B,C,inj.ne ac.symm,inj.ne bc.symm⟩
  · exact rotate _ _ _ _ _ (rotate _ _ _ _ _ ⟨side second B C,A,inj.ne ab,inj.ne ac⟩)
  · exact rotate _ _ _ _ _ ⟨side third C A,B,inj.ne bc,inj.ne ab.symm⟩

variable (k:Fin 2297) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k))

include T in
theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (restriction:DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.PaidRestrictions M P T.full) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) := by
  intro p member size free g b word screened
  let v:=S.point
  let s:=S.start
  let n:=S.action
  have actual:(decode k).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=S.originalFaces
  have inj:Function.Injective v:=S.point.injective
  obtain ⟨a,back,sync⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.align s g n b
  let start:=a.cast hk.symm
  let R:=Individual.CyclicPlacement.patch P start
  have spoken:=word.trans (read M P T hk hm hb s g a n b back sync)
  obtain ⟨F₀,t₀,paid,enough,support⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.deep_credit M P T hk k S p.ring.debit free
  have no:=restriction start back p member (size.trans hk.symm) ⟨F₀,t₀,paid,enough,support⟩ (by simpa only [size] using spoken)
  let tags:=fun f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle=>f.sites (name g b (fun _=>11))
  have real (f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle) (h:f∈p.faces) :
      (tags f).image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ ((screened.2 f h).1)
  classical
  let F:=fun f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle=>if h:f∈p.faces then (⟨(tags f).image v,(Finset.mem_filter.mp (real f h)).1⟩:M.diagram.Face) else P.outsideFace (a.cast hk.symm)
  have face (f:DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Triangle) (hf:f∈p.faces) : (F f).val=(tags f).image v := by simp [F,hf]
  have named (j:ℕ) (h:j<11) :
      DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.vertex D R p.ring.k back j=v (name g b (fun _=>11) j) := by
    rw [size,name,dite_eq_left h]
    exact shell_position M P hk S g a b back sync j h
  let points:=fun j:I=>R.vertex ((reflection back j).cast hk.symm)
  have shellEq (j:ℕ) (h:j<11) : DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.vertex D R p.ring.k back j=points (j:I) := by
    rw [size]
    apply congrArg R.vertex
    apply Fin.ext
    change (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot 11 back j)%P.size=(reflection back (j:I)).val
    rw [hk]
    cases back
    · simp [reflection,DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.slot,Nat.mod_eq_of_lt h]
    · change (11-1-j)%11=11-((j%11)+1)
      omega
  apply no.false
  refine ⟨F,?_,?_⟩
  · intro f hf
    obtain ⟨ab,bc,lim⟩:=of_decide_eq_true (List.all_eq_true.mp (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.verified (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.accepted member)).2.2.2.1 f hf)
    rw [size] at lim
    have aL:=ab.trans (bc.trans lim);have bL:=bc.trans lim
    have distinct {x y:ℕ} (xy:x<y) (ylo:y<11) : (x:I)≠(y:I) := by
      intro eq
      have e:=congrArg Fin.val eq
      change x%11=y%11 at e
      rw [Nat.mod_eq_of_lt (xy.trans ylo),Nat.mod_eq_of_lt ylo] at e
      omega
    have all (j:ℕ) (small:j<11) (m:j=f.a ∨ j=f.b ∨ j=f.c) : points (j:I)∈(F f).val := by
      rw [←shellEq _ small,named _ small,face f hf]
      apply Finset.mem_image_of_mem
      rcases m with rfl|rfl|rfl <;> simp [tags,DeepPatch.Triangle.sites]
    rw [shellEq _ aL,shellEq _ bL,shellEq _ lim]
    apply marks M R hk back (F f) (by rw [face f hf];exact (Finset.mem_filter.mp (real f hf)).2)
      _ _ _ (distinct ab bL) (distinct (ab.trans bc) lim) (distinct bc lim) (screened.2 f hf).2 points (fun _=>rfl)
    · exact all _ aL (Or.inl rfl)
    · exact all _ bL (Or.inr (Or.inl rfl))
    · exact all _ lim (Or.inr (Or.inr rfl))
  · apply List.Nodup.of_map Subtype.val
    have eq : (p.faces.map F).map Subtype.val=(p.faces.map tags).map (Finset.image v) := by
      simp only [List.map_map]
      exact List.map_congr_left face
    rw [eq]
    exact List.Nodup.map (Finset.image_injective inj) screened.1

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (core embed)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger (J Form area angle rod)
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open scoped BigOperators

abbrev K:=Fin 3205
abbrev Face:=Fin 16
def data:=DiskCovering.N30.Lower.B16.K10.TenBareData.entries.decode.getD #[]
def degData:=DiskCovering.N30.Lower.B16.K10.TenBareData.degrees.decode.getD #[]
def angData:=DiskCovering.N30.Lower.B16.K10.TenBareData.angles.decode.getD #[]
def polyData:=DiskCovering.N30.Lower.B16.K10.TenBareData.polygons.decode.getD #[]
def debitData:=DiskCovering.N30.Lower.B16.K10.TenBareData.debits.decode.getD #[]
def raw (k:K) (i:Face):=(data[16*k.val+i.val]?.getD 0).toNat
def pt (k:K) (i:Face) (j:Fin 3):Z:=⟨(raw k i/14^j.val)%14,Nat.mod_lt _ (by decide)⟩
def tri (k:K) (i:Face):Finset Z:={pt k i 0,pt k i 1,pt k i 2}
def inc (k:K) (j:J):=Finset.univ.filter fun i:Face=>deep j∈tri k i
def deg (k:K) (j:J):ElevenLow.ThreeStep.FullPolygon.Key:=⟨((degData[4*k.val+j.val]?.getD 0).toNat-4)%10,Nat.mod_lt _ (by decide)⟩
def a (k:K) (j:J):ℚ:=(angData[4*k.val+j.val]?.getD 0:ℤ)
def p (k:K) (j:J):ℚ:=(polyData[4*k.val+j.val]?.getD 0:ℤ)
def coeff (k:K) (j:J):ℚ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℚ)/100000
def scale (k:K) (i:Face):ℚ:=max 1 (100000-∑j:J,if deep j∈tri k i then p k j else 0)
def priceData:=DiskCovering.N30.Lower.B16.K10.TenBareData.prices.decode.getD #[]
def price (n:ℕ):DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row:=
  let v:=fun i:ℕ=>priceData[8*n+i]?.getD 0
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
def ref (k:K) (i:Face):=raw k i/2744
def r (k:K) (i:Face):=price (ref k i)
def debit (k:K):=(debitData[k.val]?.getD 0).toNat

def opposite (k:K) (i:Face) (v:Z):Form:=
  let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
  if v=x then rod (embed y) (embed z) else if v=y then rod (embed x) (embed z) else rod (embed x) (embed y)

def quote (k:K) (i:Face):Form:=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  area (core i)+((f.wx:ℚ)/10000) • angle (core i) x+((f.wy:ℚ)/10000) • angle (core i) y+
    ((f.wz:ℚ)/10000) • angle (core i) z+((f.kx:ℚ)/40000) • rod z y+
    ((f.ky:ℚ)/40000) • rod x z+((f.kz:ℚ)/40000) • rod y x

def turn (k:K) (j:J):Form:=∑i∈inc k j,angle (core i) (embed (deep j))
def polygon (k:K) (j:J):Form:=(∑i∈inc k j,area (core i))-coeff k j • ∑i∈inc k j,opposite k i (deep j)
def target : Form:=∑i:Face,area (core i)
def residue (k:K):Form:=(∑i:Face,scale k i • quote k i)+(∑j:J,p k j • polygon k j)-
    (∑j:J,a k j • turn k j)-(100000:ℚ) • target
def fare (k:K):ℚ:=∑i:Face,scale k i*((r k i).fare:ℚ)/1000000
def turns (k:K):ℚ:=∑j:J,a k j
def Report (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k) ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  (∀u:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A,0≤residue k u) ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k)≤100000*(16*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (Report k):=by unfold Report;infer_instance

def scaleInt (k:K) (i:Face):ℤ:=max 1 (100000-∑j:J,if deep j∈tri k i then polyData[4*k.val+j.val]?.getD 0 else 0)

private theorem scaleInt_cast (k:K) (i:Face) : (scaleInt k i:ℚ)=scale k i := by
  simp only [scaleInt,scale,p,Int.cast_max,Int.cast_one,Int.cast_sub,Int.cast_ofNat,Int.cast_sum]
  congr 2
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

def quoteTerms (k:K) (i:Face):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  let s:=scaleInt k i
  [(.inl (core i),200000*s),
   (.inr (.inl (core i,x)),20*s*f.wx),
   (.inr (.inl (core i,y)),20*s*f.wy),
   (.inr (.inl (core i,z)),20*s*f.wz),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge z y)),5*s*f.kx),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge x z)),5*s*f.ky),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge y x)),5*s*f.kz)]

def polyTurnTerms (k:K) (j:J):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  let pj:=polyData[4*k.val+j.val]?.getD 0
  let aj:=angData[4*k.val+j.val]?.getD 0
  let cj:ℤ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ)
  (List.finRange 16).flatMap fun i=>
    if deep j∈tri k i then
      let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
      let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed y) (embed z)
        else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed z)
        else DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed y)
      [(.inl (core i),200000*pj),(.inr (.inr opp),-(2*pj*cj)),(.inr (.inl (core i,embed (deep j))),-(200000*aj))]
    else []

def targetTerms : List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  (List.finRange 16).map fun i=>(.inl (core i),-20000000000)

def residueTerms (k:K):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  ((List.finRange 16).flatMap (quoteTerms k))++
  ((List.finRange 4).flatMap (polyTurnTerms k))++
  targetTerms

private theorem evalTerms_residue (k:K) (u:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A) :
    LedgerFast.evalTerms (residueTerms k) u = 200000 * residue k u := by
  have hb (a:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A) :
      DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.basis a u = LedgerFast.ind u a := rfl
  have hq (i:Face) : LedgerFast.evalTerms (quoteTerms k i) u = 200000 * (scale k i • quote k i) u := by
    simp only [quoteTerms,LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
      quote,area,angle,rod,hb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←scaleInt_cast]
    push_cast; ring
  have hpt (j:J) : LedgerFast.evalTerms (polyTurnTerms k j) u =
      200000 * ((p k j • polygon k j) u - (a k j • turn k j) u) := by
    unfold polyTurnTerms
    rw [LedgerFast.evalTerms_finRange]
    have hstep (i:Face) : LedgerFast.evalTerms
        (if deep j∈tri k i then
          let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
          let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed y) (embed z)
            else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed z)
            else DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed y)
          [(.inl (core i),200000*(polyData[4*k.val+j.val]?.getD 0)),
           (.inr (.inr opp),-(2*(polyData[4*k.val+j.val]?.getD 0)*(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ))),
           (.inr (.inl (core i,embed (deep j))),-(200000*(angData[4*k.val+j.val]?.getD 0)))]
        else []) u =
        if deep j∈tri k i then
          200000 * (p k j * (area (core i) u - coeff k j * opposite k i (deep j) u) - a k j * angle (core i) (embed (deep j)) u)
        else 0 := by
      split_ifs with hmem
      · simp only [LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
          area,angle,opposite,rod,hb,p,a,coeff]
        by_cases h1 : deep j = pt k i 0
        · simp only [ite_eq_left h1,hb]; push_cast; ring
        · by_cases h2 : deep j = pt k i 1
          · simp only [ite_eq_right h1,ite_eq_left h2,hb]; push_cast; ring
          · simp only [ite_eq_right h1,ite_eq_right h2,hb]; push_cast; ring
      · rfl
    simp_rw [hstep]
    rw [←Finset.sum_filter]
    simp only [polygon,turn,inc,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
  have ht : LedgerFast.evalTerms targetTerms u = -(200000 * ((100000:ℚ) • target) u) := by
    simp only [targetTerms,LedgerFast.evalTerms_map_finRange_ind,
      target,area,hb,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rw [←Finset.mul_sum]
    push_cast; ring
  simp only [residueTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_finRange,hq,hpt,ht,
    residue,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring

def ReportFast (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k) ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  LedgerFast.accumNonneg (LedgerFast.slotSize 26 24) LedgerFast.encA (residueTerms k)=true ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k)≤100000*(16*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (ReportFast k):=by unfold ReportFast;infer_instance

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀k:K,0<debit k → ReportFast k := by native_decide

theorem verified : ∀k:K,0<debit k → Report k := fun k hk => by
  obtain ⟨h1,h2,h3,h4,h5⟩:=verifiedFast k hk
  refine ⟨h1,h2,h3,fun u=>?_,h5⟩
  have hge := LedgerFast.evalTerms_nonneg_of_accum (LedgerFast.slotSize 26 24) LedgerFast.encA LedgerFast.encA_injective (residueTerms k) h4 u
  rw [evalTerms_residue] at hge
  linarith

set_option maxRecDepth 100000 in
theorem scalar : ∀n:Fin (priceData.size/8),DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (price n.val)=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Z shell deep slot)
open DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers (shellMove decode)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

def ordered (w : I→ℕ) (g : I) (b : Bool) := List.ofFn (fun j:I=>w (shellMove g b j))
def reflection (b:Bool) (i:I) := if b then i.rev else i
theorem align : ∀ (g₀ g:I) (b₀ b:Bool),∃ (a : I) (back : Bool),∀ j:I,
    shellMove g₀ b₀ (shellMove g b j)=a+reflection back j := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=10)

theorem original_digits :
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full=
      List.ofFn (fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)) := by
  apply List.ext_getElem (by simp [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk])
  intro j left _
  have small : j<10:=by simpa [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk] using left
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
  exact Fin.ext (Nat.mod_eq_of_lt (hk.symm ▸ small))

def FanAdmitted (w:I→ℕ) : Prop :=
  ∃(g:I)(b:Bool)(pin:Fin 16),DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.consistent (k:=10) pin (ordered w g b)=true

theorem fan (hm:M.diagram.m=30) (hb:M.diagram.B=16) (s:I) (n:ℕ) :
    FanAdmitted (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n) := by
  let : NeZero P.size:=⟨by omega⟩
  have inv : ∃(g:I)(b:Bool),∀j:I,slot s n (shellMove g b j)=j := by
    by_cases h:n%2=1
    · exact ⟨s,true,fun j=>by simp [TenBinding.slot,shellMove,h]⟩
    · exact ⟨-s,false,fun j=>by simp [TenBinding.slot,shellMove,h]⟩
  obtain ⟨g,b,inv⟩:=inv
  refine ⟨g,b,(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb,?_⟩
  have eq : ordered (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n) g b=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full := by
    rw [original_digits M P T hk]
    apply congrArg List.ofFn
    exact funext (fun i=>congrArg (fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)) (inv i))
  rw [eq]
  have all:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.consistent_source M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
  simpa only [hk] using all

theorem read (hm : M.diagram.m=30) (hb : M.diagram.B=16) (s g a : I) (n : ℕ) (b back : Bool)
    (sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j) :
    ordered (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n) g b=
      (let xs:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full
       if back then xs.reverse else xs) := by
  let f:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  have rotated : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full=
      List.ofFn (fun j:I=>f (a+j)) := by
    rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb),original_digits M P T hk]
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn,List.length_ofFn,Fin.val_cast]
    apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
    apply Fin.ext
    simp [Fin.val_add,Nat.add_comm]
  change _=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full).reverse else
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full)
  rw [rotated]
  have eq : ordered (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk s n) g b=List.ofFn (fun j:I=>f (a+reflection back j)) := by
    unfold ordered DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word
    apply congrArg List.ofFn
    exact funext (fun j=>congrArg f (sync j))
  rw [eq]
  cases back
  · rfl
  · apply List.ext_getElem (by simp)
    intro j left _
    simp only [↓reduceIte,List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (fun i:I=>f (a+i))
    apply Fin.ext
    simp only [reflection,↓reduceIte,Fin.val_rev]
    omega

def degree (k:Fin 3205) (i:Fin 4):=(DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.star k (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i)).card

def permitted (k:Fin 3205) (d:ℕ) : Prop :=
  (∃i:Fin 4,d≤siteCredit (degree k i)) ∨
  ∃i j:Fin 4,i≠j ∧
    ((degree k i=5 ∧ degree k j=5 ∧ d≤540) ∨
      ((∀f∈DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode k,DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i∈f → DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep j∉f) ∧ d≤siteCredit (degree k i)+siteCredit (degree k j)))

def Clear (k:Fin 3205) (w:I→ℕ) : Prop :=
  ∀(s:I)(b:Bool)(d:ℕ),permitted k d → (10,Nat.ofDigits 4 (ordered w s b).reverse,d)∉originalHeaders

variable (k:Fin 3205) (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift k))

include T S in
theorem deep_credit (d:ℕ) (enough:permitted k d) : DeepCredit M d := by
  let v:=fun j=>S.point (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep j)
  have deg (i:Fin 4) : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)=degree k i:=
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode k) S.originalFaces (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i) (S.inside i)).symm
  rcases enough with ⟨i,hi⟩|⟨i,j,ne,e⟩
  · let E:=fun G:RadialStrictVoronoiCover M.count radius=>
      ∃z∈deepSites G.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G z=degree k i
    have h:E D:=⟨v i,S.inside i,deg i⟩
    have o:E (original M).val:=M.trace_initial.symm ▸ h
    obtain ⟨z,inside,eq⟩:=o
    exact ⟨_,_,Payment.one z inside,eq.symm ▸ hi,fun f hf=>⟨z,inside,(mem_star f z).mp hf⟩⟩
  · have di:Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep:=by decide
    have distinct:v i≠v j:=S.point.injective.ne (di.ne ne)
    let E:=fun G:RadialStrictVoronoiCover M.count radius=>
      ∃x∈deepSites G.center,∃y∈deepSites G.center,x≠y ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G x=degree k i ∧
        DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G y=degree k j ∧
        ((∀f∈DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode k,DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep i∈f → DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.deep j∉f) → Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center x) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center y))
    have h:E D:=by
      refine ⟨v i,S.inside i,v j,S.inside j,distinct,deg i,deg j,?_⟩
      intro separate
      apply Finset.disjoint_left.mpr
      intro f a b
      have x:=(mem_star f _).mp a
      have y:=(mem_star f _).mp b
      have internal:=T.full.symm ▸ (core_iff D f).mp (at_deep D (S.inside i) x)
      have canon:f.val∈(DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.decode k).image (Finset.image S.point):=S.originalFaces.symm ▸ Finset.mem_filter.mpr ⟨f.property,internal⟩
      obtain ⟨g,ig,eq⟩:=Finset.mem_image.mp canon
      rw [←eq] at x y
      obtain ⟨u,gu,ux⟩:=Finset.mem_image.mp x
      obtain ⟨t,gt,ty⟩:=Finset.mem_image.mp y
      exact separate g ig (S.point.injective ux ▸ gu) (S.point.injective ty ▸ gt)
    have o:E (original M).val:=M.trace_initial.symm ▸ h
    obtain ⟨x,ix,y,iy,xy,hx,hy,dis⟩:=o
    have marks : ∀f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star (original M).val.center x∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star (original M).val.center y,
        ∃z∈deepSites (original M).val.center,z∈f.val := by
      intro f hf
      rcases Finset.mem_union.mp hf with a|b
      · exact ⟨x,ix,(mem_star f x).mp a⟩
      · exact ⟨y,iy,(mem_star f y).mp b⟩
    rcases e with ⟨x5,y5,rate⟩|⟨apart,rate⟩
    · exact ⟨_,_,Payment.pair x y ix iy xy (hx.trans x5) (hy.trans y5),rate,marks⟩
    · exact ⟨_,_,Payment.add (Payment.one x ix) (Payment.one y iy) (dis apart),(by rw [hx,hy];exact rate),marks⟩

include T S in
theorem credit (d:ℕ) (enough:permitted k d) : PhysicalCredit M d := by
  obtain ⟨F,r,paid,le,_⟩:=deep_credit M P T hk k S d enough
  exact ⟨F,r,paid,le⟩

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16)
    (physical:∀(a:Fin P.size)(b:Bool)(d:ℕ),PhysicalCredit M d →
      let w:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
      (P.size,Nat.ofDigits 4 (if b then w else w.reverse),d)∉originalHeaders) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk S.start S.action) := by
  intro g b d input
  let n:=S.action
  let s:=S.start
  obtain ⟨a,back,h⟩:=align (s) g (decide ((n)%2=1)) b
  have sync (j:I) : slot s n (shellMove g b j)=a+reflection back j := by
    have value:=h j
    by_cases rev:(n)%2=1
    · simpa only [TenBinding.slot,shellMove,ite_eq_left rev,decide_eq_true rev,↓reduceIte] using value
    · simpa only [TenBinding.slot,shellMove,ite_eq_right rev,decide_eq_false rev,Bool.false_eq_true,↓reduceIte] using value
  have talk:=read M P T hk hm hb s g a n b back sync
  rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)] at talk
  have clear:=physical (a.cast hk.symm) back d (credit M P T hk k S d input)
  rw [talk]
  cases back <;> simpa [hk] using clear

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R Edge edge core rim embed owner)
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=10) (c:C)
variable (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift (src c)))
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.Reading M P hk S (tri c))

def meter : A→ℝ:=Sum.elim (fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) upperRadius)
  (Sum.elim (fun e:R×V=>DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v e.2) (H.F e.1)) (fun e:Edge=>DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v e.1) (H.v e.2)))
local notation "s" => meter M P hk c S H
local notation "Ev" => val s

theorem nonneg (k:A):0≤s k:=by
  rcases k with i|(⟨i,q⟩|⟨u,v⟩)
  · exact div_nonneg (abs_nonneg _) (by positivity)
  · change 0≤DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt _ _
    by_cases h:H.v q∈(H.F i).val
    · exact (DiskCovering.N30.Lower.B16.StarFaceGeometry.angle_domain h).1
    · simp [DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt,h]
  · exact sq_nonneg _

theorem measuredRod (x y:V) : Ev (rod x y)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v x) (H.v y) := by
  rw [rod,unit]
  by_cases l:x≤y
  · simp [meter,edge,min_eq_left l,max_eq_right l]
  · have l':y≤x:=le_of_not_ge l
    simp [meter,edge,min_eq_right l',max_eq_left l',DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (H.v y) (H.v x)]

theorem names (i:R) : (H.F i).val={H.v (pt c i 0),H.v (pt c i 1),H.v (pt c i 2)}:=by
  simp only [H.tags,tri,Finset.image_insert,Finset.image_singleton]

theorem scalar (i:R) : Ev (quote c i)≤((r c i).fare:ℝ)/1000000 := by
  have eq:=names M P hk c S H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (eq ▸ (H.F i).card)
  have chk:=DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.scalar ⟨ref c i,(verified c).2.2.2.1 i⟩
  let f:=r c i
  have price:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) f chk (H.F i)
    (x:=H.v (pt c i 0)) (y:=H.v (pt c i 1)) (z:=H.v (pt c i 2))
    (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) xy xz yz
  simp only [quote,plus,times,area,angle,unit,measuredRod]
  change _≤(f.fare:ℝ)/1000000
  dsimp only [meter,Sum.elim_inl,Sum.elim_inr,rate] at price ⊢
  push_cast
  linarith only [price]

theorem star_image (j:J) : (inc c j).image H.F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (H.v (dd j)) := by
  have here (i:R) : H.v (dd j)∈(H.F i).val ↔ dd j∈tri c i:=by
    rw [H.tags,Finset.mem_image,dd]
    exact ⟨fun ⟨v,mem,e⟩=>(H.coreUnique (deep j) v).mp e ▸ mem,fun h=>⟨_,h,rfl⟩⟩
  ext f
  rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact (here i).mpr (Finset.mem_filter.mp hi).2
  · intro hit
    have deepmem:H.v (dd j)∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center:=by rw [dd,H.coreNames];exact S.inside j
    have inside:=at_deep D deepmem hit
    rw [←H.central] at inside
    obtain ⟨i,_,e⟩:=Finset.mem_image.mp inside
    subst f
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(here _).mp hit⟩,rfl⟩

theorem along (j:J) (g:M.diagram.Face→ℝ) : (∑i∈inc c j,g (H.F i))=∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (H.v (dd j)),g f := by
  rw [←star_image M P hk c S H j,Finset.sum_image (fun _ _ _ _ e=>H.injective e)]

theorem interior (j:J) : H.v (dd j)∉unitBoundaryCells M.diagram.center:=by
  rw [dd,H.coreNames]
  exact mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside j)).1

theorem turnPaid (j:J) : Ev (turn c j)=2*Real.pi := by
  simp only [turn,group,angle,unit]
  change (∑i∈inc c j,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (dd j)) (H.F i))=_
  rw [along]
  exact DiskCovering.N30.Lower.B16.StarFaceGeometry.all_angles M.diagram.normalizedCover (interior M P hk c S H j) (Finset.Subset.refl _)

theorem opposite (j:J) (i:R) (inside:i∈inc c j) :
    Ev (side c i (dd j))=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D (H.v (dd j)) (H.F i) := by
  let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  have tag:(H.F i).val={H.v x,H.v y,H.v z}:=names M P hk c S H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.neq (tag ▸ (H.F i).card)
  have h : dd j=x ∨ dd j=y ∨ dd j=z:=by
    simpa only [tri,Finset.mem_insert,Finset.mem_singleton,x,y,z] using (Finset.mem_filter.mp inside).2
  by_cases X:dd j=x
  · rw [side,ite_eq_left X,measuredRod,X];exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D tag xy xz yz).symm
  by_cases Y:dd j=y
  · rw [side,ite_eq_right X,ite_eq_left Y,measuredRod,Y]
    have et:(H.F i).val={H.v y,H.v x,H.v z}:=by rw [tag,Finset.insert_comm]
    exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D et xy.symm yz xz).symm
  · have Z:=((h.resolve_left X).resolve_left Y)
    rw [side,ite_eq_right X,ite_eq_right Y,measuredRod,Z]
    have et:(H.F i).val={H.v z,H.v x,H.v y}:=by rw [tag];ext q;simp [or_comm,or_assoc]
    exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D et xz.symm yz.symm xy).symm

theorem polyPaid (j:J) : Ev (polygon c j)≤0 := by
  let z:=H.v (dd j)
  have deepmem:=interior M P hk c S H j
  have count : (neighbors M.diagram.center z).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j):=by
    rw [←DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover deepmem,←star_image M P hk c S H j,
      Finset.card_image_of_injective _ H.injective]
    exact ((verified c).2.2.1 j).2
  have geom:=ElevenLow.ThreeStep.FullPolygon.physical M.diagram.normalizedCover deepmem (deg c j) count upperRadius (by norm_num [upperRadius,upperRadiusQ])
  have labelled (f:IncidentFace M.diagram.center z) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z f.val=oppositeLength f^2/upperRadius^2:=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D (face_eq f) (other_ne f 0).symm (other_ne f 1).symm (other_distinct f)]
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,div_pow];rfl
  have central : (∑i∈inc c j,Ev (area i))=∑f:IncidentFace M.diagram.center z,DiskCovering.N30.Lower.B16.StarFaceGeometry.area f.val upperRadius := by
    simp only [area,unit]
    change (∑i∈inc c j,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) upperRadius)=_
    rw [along M P hk c S H j (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius)]
    exact Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) _
  have across : (∑i∈inc c j,Ev (side c i (dd j)))=(∑f:IncidentFace M.diagram.center z,oppositeLength f^2)/upperRadius^2 := by
    rw [Finset.sum_congr rfl (fun i hi=>opposite M P hk c S H j i hi),along,
      Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z),Finset.sum_div]
    exact Finset.sum_congr rfl (fun f _=>labelled f)
  simp only [polygon,minus,times,group,central,across,coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [mul_div_assoc']
  linarith only [geom]

theorem targetPaid (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hm:M.diagram.m=30) (hb:M.diagram.B=16):24.827<Ev target:=by
  let one:=fun f:M.diagram.Face=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius
  let ow:=fun f:M.diagram.Face=>sector D (Finset.univ\Q D) f
  have full:Finset.univ.image H.F=layer D (Q D) 3∪layer D (Q D) 2:=by
    rw [←H.central,←H.collar,show (Finset.univ:Finset R)=Finset.univ.image core∪Finset.univ.image rim by decide,
      Finset.image_union,Finset.image_image,Finset.image_image];rfl
  have dis:Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
    apply Finset.disjoint_left.mpr
    intro f x y
    have u:=(Finset.mem_filter.mp x).2;have v:=(Finset.mem_filter.mp y).2;omega
  have total : (∑i:R,one (H.F i))=(∑f∈layer D (Q D) 3,one f)+∑f∈layer D (Q D) 2,one f:=by
    rw [←Finset.sum_image H.injective.injOn,full,Finset.sum_union dis]
  have ri:Function.Injective (fun j:I=>H.F (rim j)):=H.injective.comp (by decide : Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.rim)
  have own:(∑j:I,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (owner j)) (H.F (rim j)))=∑f∈layer D (Q D) 2,ow f:=by
    simp_rw [←H.owner];rw [←H.collar,Finset.sum_image ri.injOn]
  have paid:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.sector_floor M P T hm hb
  simp only [target,minus,times,group,area,angle,unit]
  change 24.827<(∑i:R,one (H.F i))-(0.6:ℚ)*∑j:I,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (owner j)) (H.F (rim j))
  rw [total,own]
  dsimp only [one,ow]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at paid
  norm_num at paid ⊢
  linarith only [paid]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenSectorMount
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue (Z)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (embed)
open DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger (Form area angle rod)
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open scoped BigOperators

abbrev K:=Fin 814
abbrev Face:=Fin 14
abbrev J:=Fin 2
def core (i:Face):DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.R:=Fin.castAdd 12 i
def deep (i:J):Z:=Fin.natAdd 12 i
def data:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.entries.decode.getD #[]
def degData:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.degrees.decode.getD #[]
def angData:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.angles.decode.getD #[]
def polyData:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.polygons.decode.getD #[]
def debitData:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.debits.decode.getD #[]
def raw (k:K) (i:Face):=(data[14*k.val+i.val]?.getD 0).toNat
def pt (k:K) (i:Face) (j:Fin 3):Z:=⟨(raw k i/14^j.val)%14,Nat.mod_lt _ (by decide)⟩
def tri (k:K) (i:Face):Finset Z:={pt k i 0,pt k i 1,pt k i 2}
def inc (k:K) (j:J):=Finset.univ.filter fun i:Face=>deep j∈tri k i
def deg (k:K) (j:J):ElevenLow.ThreeStep.FullPolygon.Key:=⟨((degData[2*k.val+j.val]?.getD 0).toNat-4)%10,Nat.mod_lt _ (by decide)⟩
def a (k:K) (j:J):ℚ:=(angData[2*k.val+j.val]?.getD 0:ℤ)
def p (k:K) (j:J):ℚ:=(polyData[2*k.val+j.val]?.getD 0:ℤ)
def coeff (k:K) (j:J):ℚ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℚ)/100000
def scale (k:K) (i:Face):ℚ:=max 1 (100000-∑j:J,if deep j∈tri k i then p k j else 0)
def priceData:=DiskCovering.N30.Lower.B16.K12.TwelveBareData.prices.decode.getD #[]
def price (n:ℕ):DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row:=
  let v:=fun i:ℕ=>priceData[8*n+i]?.getD 0
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
def ref (k:K) (i:Face):=raw k i/2744
def r (k:K) (i:Face):=price (ref k i)
def debit (k:K):=(debitData[k.val]?.getD 0).toNat

def opposite (k:K) (i:Face) (v:Z):Form:=
  let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
  if v=x then rod (embed y) (embed z) else if v=y then rod (embed x) (embed z) else rod (embed x) (embed y)

def quote (k:K) (i:Face):Form:=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  area (core i)+((f.wx:ℚ)/10000) • angle (core i) x+((f.wy:ℚ)/10000) • angle (core i) y+
    ((f.wz:ℚ)/10000) • angle (core i) z+((f.kx:ℚ)/40000) • rod z y+
    ((f.ky:ℚ)/40000) • rod x z+((f.kz:ℚ)/40000) • rod y x

def turn (k:K) (j:J):Form:=∑i∈inc k j,angle (core i) (embed (deep j))
def polygon (k:K) (j:J):Form:=(∑i∈inc k j,area (core i))-coeff k j • ∑i∈inc k j,opposite k i (deep j)
def target : Form:=∑i:Face,area (core i)
def residue (k:K):Form:=(∑i:Face,scale k i • quote k i)+(∑j:J,p k j • polygon k j)-
    (∑j:J,a k j • turn k j)-(100000:ℚ) • target
def fare (k:K):ℚ:=∑i:Face,scale k i*((r k i).fare:ℚ)/1000000
def turns (k:K):ℚ:=∑j:J,a k j
def Report (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  (∀u:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A,0≤residue k u) ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k)≤100000*(14*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (Report k):=by unfold Report;infer_instance

def scaleInt (k:K) (i:Face):ℤ:=max 1 (100000-∑j:J,if deep j∈tri k i then polyData[2*k.val+j.val]?.getD 0 else 0)

private theorem scaleInt_cast (k:K) (i:Face) : (scaleInt k i:ℚ)=scale k i := by
  simp only [scaleInt,scale,p,Int.cast_max,Int.cast_one,Int.cast_sub,Int.cast_ofNat,Int.cast_sum]
  congr 2
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

def quoteTerms (k:K) (i:Face):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  let s:=scaleInt k i
  [(.inl (core i),200000*s),
   (.inr (.inl (core i,x)),20*s*f.wx),
   (.inr (.inl (core i,y)),20*s*f.wy),
   (.inr (.inl (core i,z)),20*s*f.wz),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge z y)),5*s*f.kx),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge x z)),5*s*f.ky),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge y x)),5*s*f.kz)]

def polyTurnTerms (k:K) (j:J):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  let pj:=polyData[2*k.val+j.val]?.getD 0
  let aj:=angData[2*k.val+j.val]?.getD 0
  let cj:ℤ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ)
  (List.finRange 14).flatMap fun i=>
    if deep j∈tri k i then
      let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
      let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed y) (embed z)
        else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed z)
        else DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed y)
      [(.inl (core i),200000*pj),(.inr (.inr opp),-(2*pj*cj)),(.inr (.inl (core i,embed (deep j))),-(200000*aj))]
    else []

def targetTerms : List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  (List.finRange 14).map fun i=>(.inl (core i),-20000000000)

def residueTerms (k:K):List (DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A×ℤ):=
  ((List.finRange 14).flatMap (quoteTerms k))++
  ((List.finRange 2).flatMap (polyTurnTerms k))++
  targetTerms

private theorem evalTerms_residue (k:K) (u:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A) :
    LedgerFast.evalTerms (residueTerms k) u = 200000 * residue k u := by
  have hb (a:DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.A) :
      DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.basis a u = LedgerFast.ind u a := rfl
  have hq (i:Face) : LedgerFast.evalTerms (quoteTerms k i) u = 200000 * (scale k i • quote k i) u := by
    simp only [quoteTerms,LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
      quote,area,angle,rod,hb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←scaleInt_cast]
    push_cast; ring
  have hpt (j:J) : LedgerFast.evalTerms (polyTurnTerms k j) u =
      200000 * ((p k j • polygon k j) u - (a k j • turn k j) u) := by
    unfold polyTurnTerms
    rw [LedgerFast.evalTerms_finRange]
    have hstep (i:Face) : LedgerFast.evalTerms
        (if deep j∈tri k i then
          let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
          let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed y) (embed z)
            else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed z)
            else DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.edge (embed x) (embed y)
          [(.inl (core i),200000*(polyData[2*k.val+j.val]?.getD 0)),
           (.inr (.inr opp),-(2*(polyData[2*k.val+j.val]?.getD 0)*(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ))),
           (.inr (.inl (core i,embed (deep j))),-(200000*(angData[2*k.val+j.val]?.getD 0)))]
        else []) u =
        if deep j∈tri k i then
          200000 * (p k j * (area (core i) u - coeff k j * opposite k i (deep j) u) - a k j * angle (core i) (embed (deep j)) u)
        else 0 := by
      split_ifs with hmem
      · simp only [LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
          area,angle,opposite,rod,hb,p,a,coeff]
        by_cases h1 : deep j = pt k i 0
        · simp only [ite_eq_left h1,hb]; push_cast; ring
        · by_cases h2 : deep j = pt k i 1
          · simp only [ite_eq_right h1,ite_eq_left h2,hb]; push_cast; ring
          · simp only [ite_eq_right h1,ite_eq_right h2,hb]; push_cast; ring
      · rfl
    simp_rw [hstep]
    rw [←Finset.sum_filter]
    simp only [polygon,turn,inc,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
  have ht : LedgerFast.evalTerms targetTerms u = -(200000 * ((100000:ℚ) • target) u) := by
    simp only [targetTerms,LedgerFast.evalTerms_map_finRange_ind,
      target,area,hb,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rw [←Finset.mul_sum]
    push_cast; ring
  simp only [residueTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_finRange,hq,hpt,ht,
    residue,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring

def ReportFast (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original k ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  LedgerFast.accumNonneg (LedgerFast.slotSize 26 24) LedgerFast.encA (residueTerms k)=true ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.piFloor (turns k)≤100000*(14*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (ReportFast k):=by unfold ReportFast;infer_instance

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀k:K,0<debit k → ReportFast k := by native_decide

theorem verified : ∀k:K,0<debit k → Report k := fun k hk => by
  obtain ⟨h1,h2,h3,h4,h5⟩:=verifiedFast k hk
  refine ⟨h1,h2,h3,fun u=>?_,h5⟩
  have hge := LedgerFast.evalTerms_nonneg_of_accum (LedgerFast.slotSize 26 24) LedgerFast.encA LedgerFast.encA_injective (residueTerms k) h4 u
  rw [evalTerms_residue] at hge
  linarith

set_option maxRecDepth 100000 in
theorem scalar : ∀n:Fin (priceData.size/8),DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (price n.val)=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger
end
