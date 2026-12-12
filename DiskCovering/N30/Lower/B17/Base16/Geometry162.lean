module

public import DiskCovering.N30.Lower.B17.Base16.Geometry161
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ} {C : MinimumCell M w}
variable {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) (((Classification.MinimumStress.original M).val).boundary.next C.first) P.middle) (K : SixPacket M F false rev)

structure RootLinks : Prop where
  leftFace : K.left.face=tipFace R (if rev then R.mark else previous R R.mark)
  rightFace : K.right.face=tipFace R (if rev then previous R R.mark else R.mark)
  leftSite : K.left.extra=R.shell (if rev then following R R.mark else previous R R.mark)
  rightSite : K.right.extra=R.shell (if rev then previous R R.mark else following R R.mark)

theorem link_roots : RootLinks M R K:=by
  let origin₀ := ((Classification.MinimumStress.original M).val).boundary.next C.first
  have base : R.base (following R R.mark)=path ((Classification.MinimumStress.original M).val) origin₀ 3:=by rw [following,R.next,R.origin,R.center]
  have orig : following R (previous R R.mark)=R.mark:=(finRotate R.K).apply_symm_apply R.mark
  have before:=(flank R (previous R R.mark)).2.side
  have after:=(flank R R.mark).1.side
  have beforeNames:=tip_tags R (previous R R.mark)
  have afterNames:=tip_tags R R.mark
  simp only [orig,R.at_mark,R.origin] at before beforeNames
  simp only [R.at_mark,base] at after afterNames
  have xEdge:=K.left.mark.side
  have yEdge:=K.right.mark.side
  have xm:=K.left.mark.third
  have ym:=K.right.mark.third
  have xl:=K.left.mark.ca
  have xr:=K.left.mark.cb
  have yl:=K.right.mark.ca
  have yr:=K.right.mark.cb
  cases rev
  · change ((((Classification.MinimumStress.original M).val).boundary.owner) origin₀,P.middle)∈_ at xEdge
    change (P.middle,(((Classification.MinimumStress.original M).val).boundary.owner) (path ((Classification.MinimumStress.original M).val) origin₀ 3))∈_ at yEdge
    have ex:=directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) _ _ _ xEdge before
    have ey:=directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) _ _ _ yEdge after
    rw [ex,beforeNames] at xm
    rw [ey,afterNames] at ym
    simp only [Finset.mem_insert,Finset.mem_singleton] at xm ym
    exact ⟨ex,ey,xm.resolve_right (fun h=>h.elim xr xl),(ym.resolve_left yl).resolve_right yr⟩
  · change (P.middle,(((Classification.MinimumStress.original M).val).boundary.owner) (path ((Classification.MinimumStress.original M).val) origin₀ 3))∈_ at xEdge
    change ((((Classification.MinimumStress.original M).val).boundary.owner) origin₀,P.middle)∈_ at yEdge
    have ex:=directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) _ _ _ xEdge after
    have ey:=directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) _ _ _ yEdge before
    rw [ex,afterNames] at xm
    rw [ey,beforeNames] at ym
    simp only [Finset.mem_insert,Finset.mem_singleton] at xm ym
    exact ⟨ex,ey,(xm.resolve_left xr).resolve_right xl,ym.resolve_right (fun h=>h.elim yl yr)⟩

def loadedPort (u : RunPort R) : Prop:=
  let i:=ownerPort R u
  let p:=originalPin M i
  let l:=originalCenter M ((((Classification.MinimumStress.original M).val).boundary.owner) i)
  let b:=originalCenter M ((((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) i))
  sqDist p l=(optimalRadius M.count)^2 ∧ sqDist p b=(optimalRadius M.count)^2 ∧
    sqDist (originalCenter M (R.shell u.1)) (SixRing.Bank.other l b p)≤(optimalRadius M.count)^2

theorem paid_port (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (u : RunPort R) (outside : u.1≠R.mark) : loadedPort M R u:=by
  let origin₀ := ((Classification.MinimumStress.original M).val).boundary.next C.first
  let i:=ownerPort R u
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  obtain ⟨j,hit⟩:=(rotateAt_bijective origin₀).surjective i
  change path ((Classification.MinimumStress.original M).val) origin₀ j.val=i at hit
  have upper : j.val<16:=hb ▸ j.isLt
  have lower : 3≤j.val:=by
    by_contra! small
    let first : RunPort R:=⟨R.mark,⟨j.val,R.center.symm ▸ small⟩⟩
    have same : ownerPort R first=i:=by simpa [ownerPort,first,R.origin] using hit
    have eq:=congrArg Sigma.fst ((port_bijection R hb).injective (show ownerPort R first=ownerPort R u from same))
    exact outside eq.symm
  obtain ⟨zu,zv,_⟩:=end_sides_of_unique M S.pins.balanced i (SixRing.Bank.positive_at M C hB hn S A two j.val lower upper hit.symm)
    (by omega : 2≤(((Classification.MinimumStress.original M).val).B)) (fun _ h=>A.injective h)
  have squared (b : Bool) : sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=(optimalRadius M.count)^2:=by
    rw [←world_pin,←world_site,show ∀p q : Point,sqDist (world M p) (world M q)=(optimalRadius M.count)^2*sqDist p q
      from fun p q=>sqDist_scale _ _ _]
    cases b
    · rw [zu,mul_one]
    · rw [zv,mul_one]
  let t:=fanFace R u.1 u.2
  have H:=fan_oriented R u.1 u.2
  have ub : ownAt ((Classification.MinimumStress.original M).val) origin₀ j.val=(((Classification.MinimumStress.original M).val).boundary.owner) i:=congrArg (((Classification.MinimumStress.original M).val).boundary.owner) hit
  have vb : ownAt ((Classification.MinimumStress.original M).val) origin₀ (j.val+1)=(((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) i):=by rw [ownAt,Classification.ShortCaps.path_step,hit]
  have rear : ownAt ((Classification.MinimumStress.original M).val) (R.base u.1) (u.2.val+1)=(((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) i):=by rw [ownAt,Classification.ShortCaps.path_step];rfl
  have pay:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.affine M C hB hn S A two j.val lower upper t (R.shell u.1)
    (by rw [ub];change ownAt ((Classification.MinimumStress.original M).val) (R.base u.1) u.2.val∈(fanFace R u.1 u.2).val;rw [fan_tags];simp)
    (by rw [vb,←rear];change ownAt ((Classification.MinimumStress.original M).val) (R.base u.1) (u.2.val+1)∈(fanFace R u.1 u.2).val;rw [fan_tags];simp)
    H.third (ub.symm ▸ off_owner R u.1 i) (vb.symm ▸ off_owner R u.1 ((((Classification.MinimumStress.original M).val).boundary.next) i))
  refine ⟨squared false,squared true,?_⟩
  dsimp only [origin₀,i] at ub vb hit
  simpa only [point,knot,ub,vb,hit] using pay

structure FullReadings (C : MinimumCell M w) (h : C.band=.six) where
  bridge : Bridge ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) (path ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) 3)
  first : (((Classification.MinimumStress.original M).val).Face)
  second : (((Classification.MinimumStress.original M).val).Face)
  packet : Double.PairedTen.Six M C h bridge first second
  rim : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) bridge.middle
  filling : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling ((Classification.MinimumStress.original M).val) bridge 0
  starts : Far.atEnds rim
  arms : Far.zeroArms rim
  faces : Function.Injective (sourceFace rim)
  ports : Function.Bijective (ownerPort rim)
  exactFaces : (collarSet rim).card=16+rim.K ∧ (Finset.univ\collarSet rim).card=26-rim.K
  inner : (∑s,shellCross M rim s)/2=(∑ f∈Finset.univ\collarSet rim,B15.PositiveCells.OriginalRows.originalArea M f) ∧
      (∑s,shellCross M rim s)/2≤(26-(rim.K:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2
  legs : ∀u : RunPort rim,u.1≠rim.mark → loadedPort M rim u
  roots : ∀dir : Bool,∃K : SixPacket M packet false dir,RootLinks M rim K

def ChargedRings (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    Nonempty (FullReadings M C h)

theorem charged_rings (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    ChargedRings M w:=by
  intro C h two
  obtain ⟨B,f,g,F,R,fill,endpoints,arms,faces,ports,card,rest,paid⟩:=original_area M hn hB S A C h two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  refine ⟨⟨B,f,g,F,R,fill,endpoints,arms,faces,ports,⟨card,rest⟩,paid,paid_port M R hB hn S A two,?_⟩⟩
  intro dir
  obtain ⟨K⟩:=six_packet M hb F two false dir fill
  exact ⟨K,link_roots M R K⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price LongCells.Double LongCells.Double.Source
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

def axis (hb : M.diagram.B=16) (rev : Bool) (t : Fin M.diagram.B) : Fin 16 :=
  if rev then 2+((DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z).cast) hb-t.cast hb else t.cast hb-((DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z).cast) hb

private theorem copy {n : ℕ} {A B : RadialStrictVoronoiCover n radius} (eq : A=B)
    (a : A.B=16) (b : B.B=16) (u : Fin A.B) :
    Fin.cast b (eq ▸ u)=Fin.cast a u := by subst B;rfl

private theorem center (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) :
    ((DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z).cast) hb=(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.firstAnchor M P T.full Z).cast hg+1 := by
  let a:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.firstAnchor M P T.full Z
  let s:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z
  have prev : (((original M).val).boundary.next) a=switch M s := by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (((original M).val).boundary)];exact Equiv.apply_symm_apply _ _
  have phase:=LongCells.SixRing.Bank.owner_phase hg a 1
  have step : path ((original M).val) a 1=(((original M).val).boundary.next) a:=path_step ((original M).val) a 0
  rw [step,prev,show Fin.cast hg (switch M s)=((DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z).cast) hb from copy M.trace_initial.symm hb hg s,Nat.cast_one] at phase
  exact phase

private theorem labels (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (rev : Bool) (t : Fin M.diagram.B) (q : Fin 16)
    (addr : q=(if rev then axis M P T Z hb rev t else axis M P T Z hb rev t+1)) :
    idx M hg (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin M P T.full Z hg rev) rev q=switch M t := by
  apply (finCongr hg).injective
  change order _ rev q=(switch M t).cast hg
  rw [show (switch M t).cast hg=t.cast hb from copy M.trace_initial.symm hb hg t,addr]
  cases rev <;> simp only [axis,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin,Bool.false_eq_true,ite_true,ite_false,
    order,Equiv.coe_fn_mk,center M P T Z hb hg] <;> ring

theorem ownerNamed (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (rev : Bool) (t : Fin M.diagram.B) (j : ℕ)
    (addr : (j:Fin 16)=axis M P T Z hb rev t) :
    originalChart M P T Z hg rev (own j)=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M rev t := by
  let q : Fin 16:=(j:Fin 16)
  have hq : q.val = j % 16 := Fin.val_natCast j 16
  have tag : own j=own q.val := by change node (16+j%16)=node (16+q.val%16);rw [hq,Nat.mod_mod]
  have lab : originalSite M (M.diagram.boundary.owner t)=(((original M).val).boundary.owner) (switch M t) := (address M.trace_initial.symm t 0).1
  have loc:=labels M P T Z hb hg rev t (if rev then q else q+1)
    (by rw [show q=axis M P T Z hb rev t from addr])
  rw [originalChart,tag,owner_at,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint,lab]
  cases rev
  · change reflect false (B15.PositiveCells.originalCenter M ((((original M).val).boundary.owner) (idx M hg _ false (q+1))))=_
    rw [show idx M hg _ false (q+1)=switch M t from loc];rfl
  · change reflect true (B15.PositiveCells.originalCenter M ((((original M).val).boundary.owner) (idx M hg _ true q)))=_
    rw [show idx M hg _ true q=switch M t from loc];rfl

theorem pinNamed (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (rev : Bool) (t : Fin M.diagram.B) (j : ℕ)
    (addr : (j:Fin 16)=(if rev then axis M P T Z hb rev t else axis M P T Z hb rev t+1)) :
    originalChart M P T Z hg rev (pin j)=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.pinPoint M rev t := by
  let q : Fin 16:=(j:Fin 16)
  have hq : q.val = j % 16 := Fin.val_natCast j 16
  have tag : pin j=pin q.val := by change node (j%16)=node (q.val%16);rw [hq,Nat.mod_mod]
  rw [originalChart,tag,on_pin,physicalPin,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.pinPoint,labels M P T Z hb hg rev t q addr]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
