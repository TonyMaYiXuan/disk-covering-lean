module

public import DiskCovering.N30.Lower.B18.K10.Ears.Paths
public import DiskCovering.N30.Lower.B18.K10.Ears.CenterGate

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B17.Mothers.OneEar B15.PositiveCells.ShellFan
open K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators Classical

abbrev Index (W : Word) := Fin 10 × ((e : Fin 10) × Fin (W.width e)) × Fin 14
def eligible (W : Word) (v : Index W) : Bool:=
  let s:=v.1
  let e:=v.2.1.1
  let k:=v.2.1.2
  let n:=v.2.2.val
  W.skip e k && decide (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W s=3) && !(Finset.univ.checkAny (fun j=>W.skip s j)) &&
    decide ((«prefix» W e.val+offset W e k.val+2+n)%18=(«prefix» W s.val)%18)
def offer (W : Word) (v : Index W) :=
  if eligible W v then Stars.B18Actual.TenStarZero.floor 830000+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.due v.2.2.val (13-v.2.2.val)
  else DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate.plainBase
abbrev Source (W : Word) := (e : Fin 10) × Fin (W.width e)
def doubled (W : Word) := Finset.univ.filter (fun p : Source W=>W.skip p.1 p.2)
def stepCount (W : Word) (s : Fin 10) (p : Source W) :=
  («prefix» W s.val+18-(«prefix» W p.1.val+offset W p.1 p.2.val+2)%18)%18
def selected (W : Word) (p : Source W) (s : Fin 10) :=
  if h : stepCount W s p<14 then offer W (s,p,⟨_,h⟩) else DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate.plainBase
def prices (W : Word) := insert DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate.plainBase
  ((doubled W).biUnion (fun p=>Finset.univ.image (selected W p)))
def lower (W : Word) := (prices W).max' (Finset.insert_nonempty _ _)

noncomputable section
/-- The real doubled entry determines both the handoff recipient and the beginning
of the two-edge cut on the original, positively oriented owner boundary. -/
theorem named_face {n : Nat} (E : RadialStrictVoronoiCover n radius) (hb : E.B=18)
    (span : MixedSpan E) (one : ears E=1) (f : Subscribers E) (i : Fin E.B) (ear : Ear E f.val i) :
    ∃A : Cut E span,A.i=i ∧ A.x=f:=by
  obtain ⟨e,h⟩:=Finset.card_eq_one.mp one
  have mem:=(Classification.B17Profile.Outer.SeventeenProfile.pure_iff E _).mp ear.pure
  have original : layer E (Q E) 0={face E i}:=by
    rw [h,Finset.mem_singleton] at mem
    rw [h,mem]
  rcases (lists E span f).shape with ⟨j,single,_,_⟩|⟨j,other,edges,_⟩
  · exact (single_no_ear E f.property single ear.pure ear.linked).elim
  · have eq:=double_ear_unique E f.property other ear.pure ear.linked
    have val:=congrArg Subtype.val eq
    rw [triple E ear.same.symm,triple E other.same.symm] at val
    let L:=fun k : Fin E.B=>({k,N E k,N E (N E k)} : Finset (Fin E.B))
    have lift:(L i).image (O E)=(L j).image (O E):=by simpa [L] using val
    have same:=Finset.image_injective E.boundary.owner_injective lift
    have unique (b : Nat) (size:b=18) : Function.Injective
        (fun u : Fin b=>({u,finRotate b u,finRotate b (finRotate b u)}:Finset (Fin b))):=by
      subst b;decide +kernel
    have ij:i=j:=unique _ hb (by simpa only [L,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate E.boundary] using same)
    subst j
    exact ⟨⟨f,i,ear,original,edges⟩,rfl,rfl⟩

theorem named {n : Nat} (E : RadialStrictVoronoiCover n radius) (hb : E.B=18)
    (span : MixedSpan E) (one : ears E=1) (f : Subscribers E) (i : Fin E.B) (ear : Ear E f.val i) :
    ∃A : Cut E span,A.i=i:=by
  obtain ⟨A,ix,_⟩:=named_face E hb span one f i ear
  exact ⟨A,ix⟩

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "W" => originalWord M P hk whole

theorem first_at (span : MixedSpan D) (i : Fin 10) :
    Planar.B18Actual.RunGeometry.first M P (shellIdx M P hk i)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P («prefix» W i.val):=by
  have index:shellAt M P i.val=shellIdx M P hk i:=by simpa using (shell_at M P hk i.val).symm
  rw [←index,true_prefix M P hk whole span]
  exact Planar.B18Actual.RunGeometry.base_at_of_span M P whole span i.val

theorem placement (hb : M.diagram.B=18) (one : ears D=1) (v : Index W) (ok : eligible W v=true) :
    let a:=shellIdx M P hk v.1
    let b:=shellIdx M P hk v.2.1.1
    let k:=v.2.1.2
    Planar.B18Actual.RunGeometry.steps M P whole a=3 ∧ (∀j,jump M P whole a j=1) ∧ jump M P whole b k=2 ∧
      Planar.B18Actual.RunGeometry.first M P a=path D (left M P whole b k) (2+v.2.2.val):=by
  let s:=v.1
  let e:=v.2.1.1
  let k:=v.2.1.2
  let n:=v.2.2.val
  let span:=mixed_span M P whole (by omega : ears D≤1)
  let a:=shellIdx M P hk s
  let b:=shellIdx M P hk e
  let i:=left M P whole b k
  have few : ears D≤1:=by omega
  unfold eligible at ok
  obtain ⟨before,modEq⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨head,no⟩:=Bool.and_eq_true_iff.mp before
  obtain ⟨skip,ct⟩:=Bool.and_eq_true_iff.mp head
  have cnt : Planar.B18Actual.RunGeometry.steps M P whole a=3:=(true_offset M P hk whole span s _).symm.trans (of_decide_eq_true ct)
  have ordinary (j : Fin (width M P whole a)) : jump M P whole a j=1:=by
    rcases jump_shape M P whole few a j with ⟨one,_,_⟩|⟨two,_,_⟩
    · exact one
    · have used : ((originalWord M P hk whole).skip) s j=true:=decide_eq_true two
      have any : Finset.univ.checkAny (fun k=>((originalWord M P hk whole).skip) s k)=true:=(Finset.checkAny_eq_true _ _).mpr ⟨j,Finset.mem_univ _,used⟩
      change (!Finset.univ.checkAny (fun k=>((originalWord M P hk whole).skip) s k))=true at no
      simp [any] at no
  have doubled:jump M P whole b k=2:=of_decide_eq_true skip
  have idx : i=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M P («prefix» W e.val+offset W e k.val):=by
    have ser:=Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span b k.val k.isLt.le
    change i=path D (Planar.B18Actual.RunGeometry.first M P b) (Planar.B18Actual.RunGeometry.offset M P whole b k.val) at ser
    rw [first_at M P hk whole span e,←true_offset M P hk whole span e k.val] at ser
    exact ser.trans (B15.PositiveCells.ShellFan.path_add M _ _ _)
  have pos : Planar.B18Actual.RunGeometry.first M P a=path D i (2+n):=by
    rw [first_at M P hk whole span s,idx]
    change path D _ («prefix» W s.val)=path D (path D _ _) (2+n)
    rw [B15.PositiveCells.ShellFan.path_add]
    apply Fin.ext
    simp only [Classification.ShortSeparator.path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb]
    have hit : («prefix» W e.val+offset W e k.val+2+n)%18=(«prefix» W s.val)%18:=of_decide_eq_true modEq
    omega
  exact ⟨cnt,ordinary,doubled,pos⟩

theorem accepted (hb : M.diagram.B=18) (one : ears D=1) (plain : Book false) (marked : Book true)
    (v : Index W) (ok : eligible W v=true) :
    ((Stars.B18Actual.TenStarZero.floor 830000+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.due v.2.2.val (13-v.2.2.val):ℚ):ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  let s:=v.1
  let e:=v.2.1.1
  let k:=v.2.1.2
  let n:=v.2.2.val
  let span:=mixed_span M P whole (by omega : ears D≤1)
  let a:=shellIdx M P hk s
  let b:=shellIdx M P hk e
  let i:=left M P whole b k
  have few : ears D≤1:=by omega
  obtain ⟨cnt,ordinary,doubled,atCut⟩:=placement M P hk whole hb one v ok
  obtain ⟨A,which⟩ : ∃A : Cut D span,A.i=i:=by
    rcases jump_shape M P whole few b k with ⟨single,_,_⟩|⟨_,_,ear⟩
    · dsimp only [b, k] at single
      exact False.elim (by exact (Nat.one_ne_zero (by have := single.symm.trans doubled; omega)))
    · exact named D hb span one (entry M P whole ⟨b,k⟩) i ear
  have pos : Planar.B18Actual.RunGeometry.first M P a=path D A.i (2+n):=by rw [which];exact atCut
  have limit : n<14:=v.2.2.isLt
  have pay:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.physical M P whole hb plain marked A a few cnt ordinary n (13-n) (by omega) pos
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  unfold DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside
  push_cast
  norm_num at turn
  linarith only [pay,turn]

theorem physical (hb : M.diagram.B=18) (one : ears D=1) (plain : Book false) (marked : Book true) :
    (lower W:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
  have member : lower W∈prices W:=Finset.max'_mem _ _
  have baseline : (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate.plainBase:ℝ)≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20):=by
    have h:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter.physical_of_books M P whole hb one plain marked
    have t:=Stars.B18Actual.TenStarZero.lower_price 830000
    unfold DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate.plainBase DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside
    push_cast
    norm_num at t
    linarith only [h,t]
  rcases Finset.mem_insert.mp member with base|row
  · rwa [base]
  · obtain ⟨p,_,member⟩:=Finset.mem_biUnion.mp row
    obtain ⟨s,_,eq⟩:=Finset.mem_image.mp member
    rw [←eq,selected]
    split
    next small=>
      rw [offer]
      split
      next ok=>exact accepted M P hk whole hb one plain marked (s,p,⟨_,small⟩) ok
      next _=>exact baseline
    next _=>exact baseline

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarWordGain
