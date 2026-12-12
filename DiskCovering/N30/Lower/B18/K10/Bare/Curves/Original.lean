module

public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Disk
meta import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Disk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveOriginal
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveData DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveDisk DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B17.Whole.Nine.NineAnnulus.Prices

private theorem book : rows.all accepted=true:=by
  set_option maxRecDepth 150000 in
  native_decide

def matched (src : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) (k : Row) :=
  Ports.B18Actual.TenBarePorts.digits r v==k.word && DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.mounted src (faces k.word) r.steps v

def detects (s : Fin 10) (r : Fans.B18Actual.FanChart.Ring) :=
  let src:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s 5))
  r.ear.isNone && (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.views 5 s).any (fun v=>rows.any (matched src r v))

private theorem deep_numbers (v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View) (w : List Nat) (src dst : List (List Nat)) :
    ((DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image src dst w v 46=46 ∧ DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image src dst w v 47=47) ∨
     (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image src dst w v 46=47 ∧ DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image src dst w v 47=46)):=by
  cases h:v.swap <;> simp [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.vertex,h]

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {src : List (List Nat)} {hb : V.B=18}

private theorem equalDistance (b : Bool) (p q : Point) :
    length (vsub (Planar.B18Actual.OriginalAngle.mirror b p) (Planar.B18Actual.OriginalAngle.mirror b q))=length (vsub p q):=by
  unfold length
  congr 1
  cases b
  · rfl
  · dsimp [Planar.B18Actual.OriginalAngle.mirror,sqNorm,vsub]; ring

private theorem equalLength (b : Bool) (p : Point) : length (Planar.B18Actual.OriginalAngle.mirror b p)=length p:=by
  unfold length
  congr 1
  cases b
  · rfl
  · dsimp [Planar.B18Actual.OriginalAngle.mirror,sqNorm]; ring

theorem excludes (A : K9.Shell.B18Actual.NineSource.Table V hb src) {r : Fans.B18Actual.FanChart.Ring} {v : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.View} {k : Row}
    (source : k∈rows) (ok : matched src r v k=true)
    (deep : ∀j∈deepSites V.center,V.center j=A.point 46 ∨ V.center j=A.point 47) : False:=by
  obtain ⟨_,attached⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨F,names⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.named_frame A attached
  let name:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.image src (faces k.word) r.steps v
  have paid:=List.all_eq_true.mp book k source
  obtain ⟨front,_⟩:=Bool.and_eq_true_iff.mp paid
  obtain ⟨ports,_⟩:=Bool.and_eq_true_iff.mp front
  obtain ⟨p0,p5⟩:=Bool.and_eq_true_iff.mp ports
  have cap (i : Nat) (legal : original k.word i=true) : length (F.measure.point (rim i))≤7*upperRadius-1:=by
    have checks:=of_decide_eq_true legal
    let s:=A.point (name (rim i))
    have pair (j : Nat) (near : j∈K8.B18Actual.EightPath.reaches (faces k.word) (rim i) 2) :
        length (vsub (A.point (name j)) s)≤2*upperRadius:=by
      have d:=K8.B18Actual.EightPath.distance F.measure V.radius_nonneg (rim i) 2 j near
      rw [names,names,equalDistance,length_vsub_swap] at d
      norm_num at d
      linarith only [d,V.rho_lt.trans radius_lt_upperRadius]
    have x:=pair 46 checks.2.2.2.1
    have y:=pair 47 checks.2.2.2.2
    have labels:=deep_numbers v r.steps src (faces k.word)
    change (name 46=46 ∧ name 47=47) ∨ (name 46=47 ∧ name 47=46) at labels
    have truePort:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareProtected.port_radius V (V.rho_lt.trans radius_lt_upperRadius) s (by
      intro j dj
      rcases deep j dj with e|e <;> rw [e] <;> rcases labels with ⟨l,h⟩|⟨l,h⟩ <;> simp only [l,h] at x y <;> assumption)
    rw [names,equalLength]
    exact truePort
  exact DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveDisk.excludes k F paid (cap 0 p0) (cap 5 p5)

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem physical (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hm : M.diagram.m=30) (bnd : M.diagram.B=18)
    (a : T.a=4) (b : T.b=4) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (center : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    detects c.left (Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag)=false:=by
  let W:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
  let r:=Planar.B18Actual.MeasuredRing.measured W T.tag
  have bare:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b (Or.inr ⟨a,b⟩) c on
  rw [a] at bare
  have subst:DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5)=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=
    (congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center bare).symm.trans center
  let source:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y
  let src:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows (Fans.B18Actual.FanChart.word r) (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare c.left 5))
  have eq:Planar.Mesh.B18Actual.RawMesh.rows source=src:=by
    change DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows W (Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)=_
    dsimp [src];rw [subst]
    exact congrArg (fun u => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.completeRows u _) T.read
  have fit:=Planar.Mesh.B18Actual.RawMesh.fits source (Planar.Mesh.B18Actual.RawMesh.count M T.P T.ten T.whole bnd T.x T.y hm T.pair T.edge)
  rw [eq] at fit
  obtain ⟨A,naming⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical_mapped M T.P T.ten T.whole bnd T.x T.y hm T.pair T.edge Planar.Mesh.B18Actual.RawMesh.zero src fit
  have x:A.point 46=M.diagram.center T.x:=by change M.diagram.center (A.site 46)=_;rw [naming];rfl
  have y:A.point 47=M.diagram.center T.y:=by change M.diagram.center (A.site 47)=_;rw [naming];rfl
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨_,frames⟩:=Bool.and_eq_true_iff.mp paid
  obtain ⟨v,_,someRow⟩:=List.any_eq_true.mp frames
  obtain ⟨k,member,matchedRow⟩:=List.any_eq_true.mp someRow
  exact excludes A member matchedRow (by
    intro j dj
    obtain lj|rj : j=T.x ∨ j=T.y:=by simpa [T.pair] using dj
    · exact Or.inl (lj ▸ x.symm)
    · exact Or.inr (rj ▸ y.symm))
end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveOriginal
