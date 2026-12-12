module

public import DiskCovering.N30.Lower.B18.K10.Bare.Frames
meta import DiskCovering.N30.Lower.B18.K10.Bare.Frames

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoined
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators Fin.NatCast

def deep (b : Bool) : Site := .inr (.inr b)
def left (s : Fin 10) (i : Nat) := shell (s+(i:Fin 10))
def corners (p : Nat) (s : Fin 10) (r : Fin 12) : Fin 3 → Site :=
  if r.val<10 then ![deep (decide (p≤r.val)),left s r.val,left s (r.val+1)]
  else ![deep false,deep true,left s (if r.val=10 then 0 else p)]
def core (p : Nat) (s : Fin 10) (i : Fin 12) := Finset.univ.image (corners p s i)
def shape (p : Nat) (s : Fin 10) :=
  Function.Injective (core p s) ∧ (∀i,Function.Injective (corners p s i)) ∧
  Finset.univ.image (core p s)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (Bare.B18Actual.TenBare.bare s p)
private theorem low (s : Fin 10) : shape 3 s:=by unfold shape;revert s; native_decide
private theorem mid (s : Fin 10) : shape 4 s:=by unfold shape;revert s; native_decide
private theorem high (s : Fin 10) : shape 5 s:=by unfold shape;revert s; native_decide
theorem shaped (p : Nat) (valid : p=3 ∨ p=4 ∨ p=5) (s : Fin 10) : shape p s:=by
  rcases valid with rfl|rfl|rfl;exact low s;exact mid s;exact high s

private theorem three : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 6).checkAll (fun c=>decide (c=Bare.B18Actual.TenBare.bare c.left 3))=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem bare26 (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (hb : M.diagram.B=18) (a : T.a=2) (b : T.b=6) :
    ∃s : Fin 10,Finset.univ.image (core 3 s)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
  obtain ⟨c,live,e⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  rw [a,b] at live
  have bare:=of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp three c live)
  exact ⟨c.left,(low c.left).2.2.trans ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans e)⟩

variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y

theorem total_center (hm : M.diagram.m=30) : (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y).image
    (Finset.image I)=(layer D (Q D) 3).image Subtype.val:=by
  let span:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  have total : (layer D (Q D) 3).card=10+2:=DiskCovering.N30.Lower.B18.TwoEars.ten_faces M T.P hm hb T.whole T.ten
  have inner:=Bare.B18Actual.BareGrammar.complete M T.P T.ten (Or.inl rfl) hm (Or.inr hb) span T.whole T.pair T.edge total
  unfold Caps.B18Actual.CapBalanced.originalCenter
  rw [Finset.image_image]
  convert inner using 2
  funext f
  dsimp only [Function.comp_def]
  rw [Finset.image_image]
  rfl

theorem transport {ι β γ : Type*} [Fintype ι] [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (f : ι→γ) (g : β→γ) (hf : Function.Injective f) (hg : Function.Injective g)
    (hit : Finset.univ.image f=S.image g) :
    ∃e : ι≃↥S,∀i,g (e i).val=f i:=by
  have land (i : ι) : ∃v : ↥S,g v.val=f i:=by
    have h:=Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [hit] at h
    obtain ⟨v,sv,vf⟩:=Finset.mem_image.mp h
    exact ⟨⟨v,sv⟩,vf⟩
  choose h agree using land
  refine ⟨Equiv.ofBijective h ⟨?_,?_⟩,agree⟩
  · intro i j eq;exact hf ((agree i).symm.trans ((congrArg (fun u : ↥S=>g u.val) eq).trans (agree j)))
  · intro v
    have used:=Finset.mem_image_of_mem g v.property
    rw [←hit] at used
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp used
    exact ⟨i,Subtype.ext (hg ((agree i).trans eq))⟩

theorem inside (hm : M.diagram.m=30) (p : Nat) (valid : p=3 ∨ p=4 ∨ p=5) (s : Fin 10)
    (source : Finset.univ.image (core p s)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    ∃e : Fin 12≃↥(layer D (Q D) 3),∀i,(e i).val.val=Finset.univ.image (I ∘ corners p s i):=by
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  let f:=fun i=>(core p s i).image I
  have eq : Finset.univ.image f=(layer D (Q D) 3).image Subtype.val:=by
    rw [←total_center M T hb hm,←source,Finset.image_image];rfl
  obtain ⟨e,matchRow⟩:=transport _ f Subtype.val ((Finset.image_injective inj).comp (shaped p valid s).1)
      Subtype.val_injective eq
  refine ⟨e,fun i=>?_⟩
  simpa only [f,core,Finset.image_image,Function.comp_def] using matchRow i

def edgeIndex (s : Fin 10) (i : Fin 10) := s+i
def edgeOwner (s : Fin 10) (i : Fin 10) := own («prefix» (originalWord M T.P T.ten T.whole) ((edgeIndex s i).val+1))
theorem outside (hm : M.diagram.m=30) (s : Fin 10) :
    ∃e : Fin 10≃↥(layer D (Q D) 2),∀i,(e i).val.val={I (edgeOwner M T s i),I (left s i.val),I (left s (i.val+1))}:=by
  let e:=((Equiv.addLeft s).trans (finCongr T.ten.symm)).trans (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.rimEquiv M T.P T.whole)
  refine ⟨e,fun i=>?_⟩
  have h:=rim_face M T.P T.ten T.whole (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1 hb T.x T.y (s+i)
  have a : left s i.val=shell (s+i):=by simp [left]
  have b : left s (i.val+1)=shell ((s+i)+1):=by simp [left,Nat.cast_add,Nat.cast_one,add_assoc]
  rw [a,b]
  change (T.P.outsideFace (shellIdx M T.P T.ten (s+i))).val=_
  rw [←h]
  simp only [rimRow,edgeOwner,edgeIndex,Finset.image_insert,Finset.image_singleton]
  ext z
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto
end
end DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoined
