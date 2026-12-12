module

public import DiskCovering.N30.Lower.B17.Base16.Geometry259Imports
public import DiskCovering.N30.Lower.B17.Base16.Geometry233
public import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.Geometry235
public import DiskCovering.N30.Lower.B17.Base16.Geometry236
public import DiskCovering.N30.Lower.B17.Base16.Geometry240
public import DiskCovering.N30.Lower.B17.Base16.Geometry244
public import DiskCovering.N30.Lower.B17.Base16.Geometry245
public import DiskCovering.N30.Lower.B17.Base16.Geometry246
public import DiskCovering.N30.Lower.B17.Base16.Geometry247
public import DiskCovering.N30.Lower.B17.Base16.Geometry248
public import DiskCovering.N30.Lower.B17.Base16.Geometry249
public import DiskCovering.N30.Lower.B17.Base16.Geometry250
public import DiskCovering.N30.Lower.B17.Base16.Geometry252
public import DiskCovering.N30.Lower.B17.Base16.Geometry253
public import DiskCovering.N30.Lower.B17.Base16.Geometry254
public import DiskCovering.N30.Lower.B17.Base16.Geometry255
public import DiskCovering.N30.Lower.B17.Base16.Geometry256
public import DiskCovering.N30.Lower.B17.Base16.Geometry257
public import DiskCovering.N30.Lower.B17.Base16.Geometry258
public import DiskCovering.N30.Lower.B17.Base16.Geometry259
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.MotherReduction
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.OwnerWindows
open Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Candidate Candidate.Angles Candidate.Angles.DataShards Candidate.Bernstein
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

/-- No unloaded long run remains after imposing the original six-rod fan
and its exact area prices. All sixteen switches carry their own weights. -/
theorem no_long_run (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) : originalRuns M w=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hit
  have len := (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.run_shape M hm hb S A hit).1
  obtain ⟨run,_,hitTwo⟩ := (Finset.mem_filter.mp hit).2
  obtain ⟨C,_,cell⟩ := extract_cell M hb S run
  have two : C.inside=2 := (cell.trans hitTwo).trans len
  rcases minimum_price M hb S C with ⟨_,width,_⟩ | ⟨_,width,_⟩ | ⟨six,_,_⟩ | ⟨_,width,_⟩ | ⟨_,width,_⟩
  · omega
  · omega
  · exact DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan.no_six M hm hb S A C six two
  · omega
  · omega

def Branch (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (w : Leg (original M).val→ℝ) : Prop :=
  originalRuns M w=∅ ∧ (loadedPins M w).card=16 ∧ tightPins M=Finset.univ ∧
    ∀ (a : Fin P.size) (mirrored : Bool) (d : ℕ),
      let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
      (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∈originalHeaders →
        coreDeficit M<(optimalRadius M.count)^2*((d:ℝ)/1000)

theorem branch (hm : M.diagram.m=30) (hb : M.diagram.B=16) (P : Data M.diagram.center (originalBlock M.root))
    (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    Branch M P T w := by
  have empty := no_long_run M hm hb S A
  have tally := positive_count M hb S A
  rw [empty,Finset.sum_empty,add_zero] at tally
  refine ⟨empty,tally,A.short_only empty,?_⟩
  intro a mirrored d _ present
  apply lt_of_not_ge
  intro enough
  have paid : PhysicalCredit M d:=⟨_,d,Payment.central d enough,le_rfl⟩
  exact Individual.ReflectedPlacement.physical_dihedral M hm.le hb P T.full
    (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) a mirrored S A empty paid present

/-- All data in this reduction are extracted simultaneously from the competing
model, including the true core faces in each candidate chart. -/
structure Measured (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (w : Leg (original M).val→ℝ) : Prop where
  stress : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w
  anchors : Anchors M w
  noLeaf : annex M=∅
  noEar : Classification.B17Profile.Outer.SeventeenProfile.ears D=0
  tenCore : P.size=10 → ∃(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(v:Fin 4 ↪ Fin M.diagram.m),DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M t v
  tenCatalogue : ∀hk:P.size=10,∃(m:Fin 3205)(V:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift m)),
    let w:=DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk V.start V.action
    DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.Admitted m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.FanAdmitted w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.Clear m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.Clear m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.Caps m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate.Clear m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenSectorLedger.loc m=0 ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.Clear m w ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatches.Clear m w
  tenTwoFours : ∀(hk:P.size=10)(k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl),DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk k → (DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card≤1 ∧ k.val<3205
  tenProfile : ∀hk:P.size=10,∃(F:DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Form)(v:Fin 4 ↪ Fin M.diagram.m),DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.Profile F ∧
    F.active=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M F.kind v ∧ (DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F).image
      (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.point M P hk v))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ∧
      ∀j,DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.degree F j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j)
  tenForm : ∀hk:P.size=10,∃(F:DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Form)(v:Fin 4 ↪ Fin M.diagram.m)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk),
    F.active=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M F.kind v ∧
    (∑i:Fin 10,(F.hops i).val)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind ∧ (∀i∉F.active,F.hops i=0) ∧
    (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots F.kind,(DiskCovering.N30.Lower.B17.Base16.B16.TenForm.ends F e).card=2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared F.kind e.1 e.2).card) ∧
    (∀i,DiskCovering.N30.Lower.B17.Base16.B16.TenForm.around F i=DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.sites M P hk v i) ∧
    (∀u∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands F.active,v (DiskCovering.N30.Lower.B17.Base16.B16.TenForm.colorAt F u.1 (F.hops u.1))=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.color M P hk C u) ∧
    (faces M.diagram.center (originalBlock M.root)).image Subtype.val=(DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F).image (Finset.image (Sum.elim (Separator.SmallSide.site M P hk) v))
  tenTable : ∀hk:P.size=10,∃(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(v:Fin 4 ↪ Fin M.diagram.m)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10→Bool),DiskCovering.N30.Lower.B17.Base16.B16.TenTable.Table M P hk t v C flip ∧
    (∃W:DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.Reading M P hk t v,W.color=DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.hue M P hk C v ∧
      ∃(base:Fin 6)(rev:Bool)(rename:Fin 4→Fin 4),base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧ Function.Bijective rename ∧
        (∀i j,B15.PositiveCells.FourCensus.graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) (rename i) (rename j)=B15.PositiveCells.FourCensus.graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) i j) ∧
        ∀(s:Fin 10)(j:Fin 4),j≤W.hops s → W.vertex s j=rename (DiskCovering.N30.Lower.B17.Base16.B16.TenTape.atModel t rev base.val ((DiskCovering.N30.Lower.B17.Base16.B16.TenTape.prefix W.hops s.val+j.val)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t))) ∧
    (∑s:Fin 10,(DiskCovering.N30.Lower.B17.Base16.B16.TenContour.steps M P hk t v s).card)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧
    (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,(DiskCovering.N30.Lower.B17.Base16.B16.TenContour.stations M P hk v e).card=2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card) ∧ ∀i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk,
    ∃(l r:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10)(a b k:Fin 4)(p:Fin 4→Fin 4),l∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) ∧
      r∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) ∧ l.1+l.2=i ∧ r.1=i ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.color M P hk C l=v a ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.color M P hk C r=v b ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.Path t (DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.sites M P hk v i) a b k p
  fanWindows : ∀ [NeZero P.size] (hb:M.diagram.B=16),DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.consistent (k:=P.size) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true
  extraFanWindows : ∀ [NeZero P.size] (hb:M.diagram.B=16),DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.consistent (k:=P.size) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true
  windowGraph : ∀ hb:M.diagram.B=16,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allows P.size (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin M P hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true
  windows : ∀ (hb:M.diagram.B=16) (i:Fin P.size),DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.Bounds M P T hb i
  faces : Finset.univ.image (Classification.OriginalMarks.mark M P T.marked.shape)=
    (DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central M P T∪Finset.univ.image (DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.outer M P T))∪Finset.univ.image (DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.border M P T)
  centralFans : ∀ i : Fin P.size,(DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T i).length-1+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i+2=
    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex i)).card
  chords : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P
  chordReceivers : ∀ {m : ℕ} [NeZero m] (hk : P.size=m) (i k : Fin m),k.val=2 ∨ k.val=3 →
    VoronoiAdjacent M.diagram.center (Separator.SmallSide.vertex M P hk i 0) (Separator.SmallSide.vertex M P hk i k) →
    DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk i (k.val+1)≤5
  maximalQuad : ∀{n:ℕ}[NeZero n](hk:P.size=n)(i:Fin n),DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk i →
    ∃C:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk i,2≤C.k ∧
      (∀z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4 → C.k=4) ∧
      ∃j:Fin 4,C.k=(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).span ∧
      ((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).floor:ℝ)≤DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.cost D C.C (DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t
  elevenOriginal : ∀hk:P.size=11,
    ((deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)).card≤1 ∧
    ∃(j:Fin 2297)(S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original j)),(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.fourSites (.original j)).card≤1 ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.Admitted j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.Clear j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.Clear j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.Caps j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.Clear j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.loc j=0 ∧ PhysicalCredit M (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger.debit j) ∧ DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.Clear j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.Clear j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.Split j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.Joint j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.Split j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      (∃u:DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.U,DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action=DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.live u) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode j) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.valence j (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action)) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.Rule (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode j) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.Viable (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode j) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) ∧
      ∀h:M.diagram.B=16,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.Eleven M P T h hk j S.start S.action
  elevenPathModels : ∀(hk:P.size=11)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(hm:M.diagram.m=30)(hb:M.diagram.B=16)
    (x y z:Fin M.diagram.m),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z → Classification.B17Profile.SeventeenProfile.edgeCount D x y z=2 →
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement.Obstruction M P hk ∨ DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement.Mounted M P T hk C hm hb
  elevenPathFans : ∀(hk:P.size=11)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(hm:M.diagram.m=30)(hb:M.diagram.B=16)
    (x y z:Fin M.diagram.m),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z → Classification.B17Profile.SeventeenProfile.edgeCount D x y z=2 →
    ∃a b c,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.Shape M a b c ∧
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.arc (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.run M P T hk C hm hb a) ∧
       (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.boundary (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.run M P T hk C hm hb a)).image (Separator.SmallSide.site M P hk)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b) ∧
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.arc (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.run M P T hk C hm hb c) ∧
       (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.boundary (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.run M P T hk C hm hb c)).image (Separator.SmallSide.site M P hk)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M c b)
  elevenTriangleModels : ∀(hk:P.size=11)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(hm:M.diagram.m=30)(hb:M.diagram.B=16)
    (x y z:Fin M.diagram.m),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z → Classification.B17Profile.SeventeenProfile.edgeCount D x y z=3 →
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.obstruction M P hk ∨ DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.Mounted M P T hk C hm hb
  elevenSpokes : ∀(hk:P.size=11)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(i:Fin 11)(d:Fin M.diagram.m),d∈deepSites M.diagram.center →
    VoronoiAdjacent M.diagram.center (Separator.SmallSide.site M P hk i) d →
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident M P hk C i d).card+(DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.other M (Separator.SmallSide.site M P hk i) d).card=2
  elevenTable : ∀hk:P.size=11,∃x y z,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z ∧ ∃C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk,
    ∃flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.Band→Bool,(DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root)).image Subtype.val=
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.shapeSet M P hk flip∪(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.marked M P hk C))∪
        (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val
  elevenFaces : ∀hk:P.size=11,∃x y z,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).card=4 ∧
    DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center (originalBlock M.root)=(shellTriangles D∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk).card+(shellTriangles D).card=11
  elevenBands : ∀hk:P.size=11,Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)
  elevenCore : P.size=11 → ∃x y z,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z
  deepFours : ((deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)).card≤2
  centralCount : (DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central M P T).card+P.size=26
  price : Branch M P T w
  sixFans : ∀ (C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
    ∃ H : LongCells.SixPlain.Strips.FullReadings M C h,H.rim.K=11 ∧ ∃ rev : Bool,
      LongCells.SixPlain.Strips.Whole.digits H.rim rev∈LongCells.SixPlain.Strips.Inside.finalWords ∧ LongCells.SixPlain.Strips.Eleven.atDegree H.rim 4 = ∅ ∧
      ∃ (s : Fin H.rim.K) (f : DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan.Fan H.rim s),s≠H.rim.mark ∧ 3≤f.length ∧ f.length≤4 ∧
        f.length-1+H.rim.count s+2=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (((original M).val).center) (H.rim.shell s)).card ∧
        (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors (((original M).val).center) (H.rim.shell s)).card=5
  cutPatches : DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.Restrictions M P T.full
  deepPatches : DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.Restrictions M P T.full
  capPrices : DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.Restrictions M P T.full
  starPrices : ∀ (a : Fin P.size) (mirrored : Bool) (d : ℕ),d≤DiskCovering.N30.Lower.B17.Base16.B16.DeepPrices.credit D →
    let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    let q:Header:=(P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)
    q∈originalHeaders → q∈DiskCovering.N30.Lower.B17.Base16.B16.SixSignature.exceptionRows ∧ (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow D → q∈DiskCovering.N30.Lower.B17.Base16.B16.SixSignature.exceptionRows.take 2)
  twelve : P.size=12 → ∀ (a : Fin P.size) (mirrored : Bool) (d : ℕ),
    d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.rate (shellTriangles D).card →
    let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∉originalHeaders
  twelveCore : P.size=12 → ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S
  capBound : ∀ {m : ℕ} [NeZero m] (size : P.size=m),
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P size).card≤1 ∧ 2*(shellTriangles D).card≤m+1
  uniqueQuad : ∀ {m : ℕ} [NeZero m] (size : P.size=m) (i j : Fin m),
    DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P size i → DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P size j → i=j
  twelveAtMostSix : P.size=12 → (shellTriangles D).card≤6
  twelveCapBudget : ∀ hk : P.size=12, 2*(shellTriangles D).card≤12+(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P hk).card
  twelveSevenPair : ∀ hk : P.size=12, (shellTriangles D).card=7 →
    ∃ i : Fin 12, ∀ t : Fin 12, DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk t ↔ t=i ∨ t=i+3
  twelveDistinctQuads : ∀ hk : P.size=12, (shellTriangles D).card=7 →
    ∃ i j : Fin 12,i≠j ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3 ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk j 3
  twelveQuads : ∀ hk : P.size=12, (shellTriangles D).card=7 → 2≤(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P hk).card ∧
    ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P hk, ∃ i b,DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.footprint M P hk f=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.bent i b ∧ DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Faces M P hk i 3
  nonouterArea : 25.62 < (∑f∈layer D (Classification.B17Profile.Outer.SeventeenProfile.Q D) 3,DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius) +
    ∑f∈layer D (Classification.B17Profile.Outer.SeventeenProfile.Q D) 2,(DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius-sector D (Finset.univ\Classification.B17Profile.Outer.SeventeenProfile.Q D) f/2)
  deepDegreeBound : ∀ z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤9
  twelveDegrees : P.size=12 → ∀ z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤8
  twelveCatalogue : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧
    (∃ (id : Fin 814),id∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows ∧ ∃ (start : Fin 12) (placement : ℕ),
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move start placement j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.Admitted id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveCapPrices.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧ PhysicalCredit M (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareLedger.debit id) ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Clear id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.Split id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.Joint id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.Split id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      (∃u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U,DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.fullValence id (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement)) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.Rule (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.Rule (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.Viable (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement) ∧
      (∀h:M.diagram.B=16,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.Twelve M P T h hk id start placement) ∧
      ∀j:Fin 9,id=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveTerminal.record j).model →
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk start placement≠(DiskCovering.N30.Lower.B17.Base16.B16.TwelveTerminal.record j).word)
  twelveModelPlacement : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.Profile M S → ∃ (id : Fin 814) (start : Fin 12) (placement : ℕ),
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original id).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move start placement j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root))
  twelveTable : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧ ∃ C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S,
    ∃ flip : DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.Band→Bool,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)=
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.table M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C) flip ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C) ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C)).image (Separator.SmallSide.site M P hk)={S.z,S.w} ∧
    (let B:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S);let X:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C
     DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(B.filter (fun b=>b.1∈X)).card+2 ∧
     DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=(B.filter (fun b=>b.1∉X)).card+2)
  twelveOriginalCaps : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧ ∃ flip : DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.Band→Bool,
    (shellTriangles D).image Subtype.val=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.shapeSet M P hk S flip
  twelveFans : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧ ∃ C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S,
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C) ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.red M P hk S C)).image (Separator.SmallSide.site M P hk)⊆{S.z,S.w}
  twelveIntervalChart : ∀ hk : P.size=12, ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧ Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)
  twelveIntervals : ∀ hk : P.size=12, ∀ S : Classification.TwoFanJunctions.Spine D (originalBlock M.root),
    ∀ f∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S,Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Reading M P hk S f)
  twelveBare : ∀ hk : P.size=12, (shellTriangles D).card=0 →
    ∃ S, DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧ Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.Chart M P hk S)
  twelvePair : P.size=12 → ∀ (a : Fin P.size) (mirrored : Bool) (d : ℕ),
    d≤DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.connectedRate (shellTriangles D).card →
    let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∉originalHeaders
  twelveDeepDegrees : P.size=12 → ∀ (a : Fin P.size) (mirrored : Bool) (d : ℕ),
    (let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
     (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∈originalHeaders) →
    ∀ z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤8
  candidates : ∀ hk : P.size=10,DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.AllReadings M P T.full hk
  outsideGraph : ∀ (hb : M.diagram.B=16) (E : Fin 30≃Fin M.diagram.m) (t : Fin 16) (b : Bool),
    (∀ j : Fin 16,E (boundarySite j)=M.diagram.boundary.owner ((PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm t b j).cast hb.symm)) →
    ∃ x y : Fin 30,x≠y ∧ {E x,E y}∈voronoiEdges M.diagram.center ∧ allowed x.val y.val=false

theorem measured (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∃ (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (w : Leg (original M).val→ℝ),Measured M P T w := by
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  obtain ⟨w,S,A⟩:=minimum_anchors M hb (by rw [←M.same_count,hm])
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  exact ⟨P,T,w,S,A,DiskCovering.N30.Lower.B17.Base16.B16.Leaf.no_annex M hb hm.le,zero,(fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.TenCore.physical M P T hm hb hk),(fun hk=>by
    obtain ⟨m,⟨V⟩⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.physical M P T hk hm hb
    exact ⟨m,V,DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.physical M P T hk hm hb m V,DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.fan M P T hk hm hb V.start V.action,
      DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.clear M P T hk m V hm hb (fun a b d paid=>Individual.ReflectedPlacement.physical_dihedral M hm.le hb P T.full zero a b S A (no_long_run M hm hb S A) paid),
      DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.clear M P T hk V hm hb (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A)),
      DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.caps M P T hk V hm hb (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A)),DiskCovering.N30.Lower.B17.Base16.B16.TenCandidate.clear M P T hk m V hm hb,DiskCovering.N30.Lower.B17.Base16.B16.TenSectorExit.survives M P T hk hm hb m V,DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement.clear M P T hk hm hb m V S A (no_long_run M hm hb S A),DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatches.clear M P T hk m V hm hb S A (no_long_run M hm hb S A)⟩),(fun hk _ V=>⟨DiskCovering.N30.Lower.B17.Base16.B16.TenFourExit.at_most_one M P T hk V hm hb,DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.original M P T hk V hm hb⟩),(fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.physical M P T hk hm hb),(fun hk=>by
    obtain ⟨F,v,C,active,_,G,n,cold,es,ports,colors,faces⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenForm.physical M P T hk hm hb
    exact ⟨F,v,C,active,G,n,active.symm ▸ cold,es,ports,active.symm ▸ colors,faces⟩),(fun hk=>by
    obtain ⟨t,v,C,flip,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenTable.physical M P T hk hm hb
    obtain ⟨W,colors⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.physical M P T hk H hm hb
    exact ⟨t,v,C,flip,H,⟨W,colors,DiskCovering.N30.Lower.B17.Base16.B16.TenTape.physical M P T hk H W⟩,DiskCovering.N30.Lower.B17.Base16.B16.TenContour.budget M P T hk H,DiskCovering.N30.Lower.B17.Base16.B16.TenContour.edge_count M P T hk H,DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.route M P hk H⟩),(fun h=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan.consistent_source M P T h hm.le zero),(fun h=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverExtraFans.consistent_source M P T h hm.le zero),(fun h=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.physical M P T h hm.le),(fun h i=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M P T h hm.le i),DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.complete M P T hb hm.le zero,
    DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb zero,DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb,
    (fun {m} [NeZero m] hk=>DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.inclusive M P T hk hm hb),(fun {n} [NeZero n] hk i ad=>by
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.physical M P T hk hm hb i ad
      have low:=DiskCovering.N30.Lower.B17.Base16.B16.QuadTwoReceivers.two M P T hk i C hm hb
      have high:=C.widths.2
      let j:Fin 4:=⟨C.k-2,by omega⟩
      have width:C.k=(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).span:=by rw [(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.params j).1];dsimp only [j];omega
      exact ⟨C,low,(fun _ dz d=>DiskCovering.N30.Lower.B17.Base16.B16.QuadFourExit.width M P T hk i C hm hb dz d),j,width,DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.lower D (M.diagram.rho_lt.trans radius_lt_upperRadius) hb j C.C width
        (Classification.ThreeEdge.no_ears_injective D zero)⟩),(fun hk=>by
      obtain ⟨j,⟨m⟩⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenReduced.physical M P T hk hm hb
      refine ⟨DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourMount.physical_count M P T hk m hm hb,j,m,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourMount.at_most_one M P T hk m hm hb,DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.physical M P T hk hm hb j m,?_,
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.clear M P T hk m hm hb (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A)),
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenPatches.caps M P T hk m hm hb (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A)),
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenOrientedCaps.clear M P T hk j m hm hb (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.paid_restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A)),DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorExit.survives M P T hk hm hb j m,DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareTransfer.credit M P T hk j m,DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.clear M P T hk hm hb j m S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.clear M P T hk hm hb j m S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenTruePatches.split M P T hk hm hb j m S A (no_long_run M hm hb S A) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.physical_owners M P T hk hm hb j m).2,
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.joint M P T hk hm hb j m S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.split M P T hk hm hb j m S A (no_long_run M hm hb S A) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.physical_owners M P T hk hm hb j m).2,
        DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.positive (DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingPlacement.joint M P T hk hm hb j m S A (no_long_run M hm hb S A))
          (DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.physical M P T hk hm hb m.start m.action),
        (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.physical_owners M P T hk hm hb j m).2,
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.eleven M P T hb hm hk j m,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.eleven M P T hb hk j m.start m.action (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.eleven M P T hm hb hk j m),fun h=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.eleven M P T hm h hk j m⟩
      exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.clear M P T hk j m hm hb (fun a b d paid=>
        Individual.ReflectedPlacement.physical_dihedral M hm.le hb P T.full zero a b S A (no_long_run M hm hb S A) paid)),
    (fun hk C m b _ _ _ H e=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement.physical M P T hk C m b H e),
    (fun hk C m n _ _ _ H e=>by
      obtain ⟨a,b,c,S⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.shape M H e
      exact ⟨a,b,c,S,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.leaf M P T hk C m n H S e,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.leaf M P T hk C m n H (ElevenPath.Shape.flip M S) e⟩),
    (fun hk C m b _ _ _ H e=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.physical M P T hk C m b H e),(fun hk C i _ dd edge=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.role M P T hk C i dd edge),(fun hk=>by
      obtain ⟨x,y,z,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.chart M P T hk hm hb
      exact ⟨x,y,z,H,C,DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.table M P T hk C hm hb H⟩),(fun hk=>by
      obtain ⟨x,y,z,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.chart M P T hk hm hb
      exact ⟨x,y,z,H,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.four M H,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.partition M P T H,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.count M P T hk x y z H C⟩),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.chart M P T hk hm hb),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.physical M P T hm hb,DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.deep_fours M P T hm hb,DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central_size M P T,branch M hm hb P T S A,
    DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan.low_profile M hm hb S A,
    DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A),
    DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A),
    DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A),
    (fun a b _ enough=>DiskCovering.N30.Lower.B17.Base16.B16.DeepPrices.words M hm hb P T a b enough),
    (fun hk a b _ cost=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.words M hm hb P T hk a b cost),
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb,
    (by intro m inst size;exact DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.cap_bound M P T size hm hb),
    (by intro m inst size i j a b;exact DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.unique M P T size hm hb a b),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.at_most_six M P T hk hm hb),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.cap_budget M P T hk hm hb),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.seven_pair M P T hk hm hb),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.two_quads M P T hk hm hb),
    (fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.seven M P T hk hm hb),
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.physical M P T hm hb,
    (fun _ dz=>DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) dz),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H
      exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.degrees_eight M P T hk S C hm hb H),
    (fun hk=>by
      obtain ⟨spine,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk spine hm hb H
      obtain ⟨k,small,a,u,disk,word,owners⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.physical_owners M P T hk spine C hm hb H
      have clear:=DiskCovering.N30.Lower.B17.Base16.B16.TwelvePatches.clear M P T hk hm hb spine k a u disk
        (DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A))
      have single:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCapPrices.clear M P T hk hm hb spine k a u disk
        (DiskCovering.N30.Lower.B17.Base16.B16.SingleCap.restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A))
      have cuts:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOrientedCaps.clear M P T hk hm hb spine k a u disk
        (DiskCovering.N30.Lower.B17.Base16.B16.CutPatch.paid_restrictions M hm.le hb P T.full zero S A (no_long_run M hm hb S A))
      obtain ⟨mount⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.place M P hk spine k a u disk
      refine ⟨spine,H,k,small,a,u,disk,word,clear,DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingCredit.clear M P T hk spine k a u disk hm hb,single,cuts,DiskCovering.N30.Lower.B17.Base16.B16.TwelveBareTransfer.credit M P T k mount,DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.clear M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.clear M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveTruePatches.split M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A) owners,
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.joint M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A),
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.split M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A) owners,
        DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.positive (DiskCovering.N30.Lower.B17.Base16.B16.TwelveRingPlacement.joint M P T hk hm hb spine k a u disk S A (no_long_run M hm hb S A))
          (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.physical M P T hk hm hb a u),owners,
        DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordPair.twelve M P T hb hm hk spine k a u disk,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.twelve M P T hb hm hk spine k a u disk,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordLanguage.twelve M P T hb hk k a u (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.twelve M P T hm hb hk spine k a u disk),(fun h=>DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas.twelve M P T hm h hk spine k a u disk),?_⟩
      rintro j row eq
      exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveTerminal.excludes j (row ▸ eq ▸ clear)),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H
      exact ⟨S,H,DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.physical M P T hk S C hm hb⟩),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H
      obtain ⟨f,full,arc⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.physical_table M P T hk S C hm hb
      exact ⟨S,H,C,f,full,arc,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.ports M P T hk S C hm hb,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts.degrees M P T hk S C hm hb⟩),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H
      exact ⟨S,H,DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.all_ears M P T hk S C hm hb⟩),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H
      exact ⟨S,H,C,DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.two_fans M P T hk S C hm hb⟩),
    (fun hk=>by
      obtain ⟨S,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      exact ⟨S,H,DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.chart M P T hk S hm hb H⟩),
    (fun hk S=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.reading M P T hk S hm hb),
    (fun hk bare=>by
      obtain ⟨S,H⟩ := DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
      exact ⟨S,H,DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.chart M P T hk hm hb S H bare⟩),
    (fun hk a b _ cost => DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.pair_words M hm hb P T hk a b
      (by rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.rate_eq M P T hm hb hk]; exact cost)),
    (fun hk a b _ matchRow=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit.degree_eight M hm hb P T hk a b matchRow),
    fun hk=>DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.all_readings M P T.full hm hb hk zero,
    fun bound E t b h=>DiskCovering.N30.Lower.B17.Base16.B16.CandidateRows.forbidden_edge D bound E t b h⟩

/-- The original two-collar surface cannot have ten shell sites and four deep sites. -/
theorem Measured.ten_excluded {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hm:M.diagram.m=30) (hb:M.diagram.B=16) (hk:P.size=10) : False := by
  obtain ⟨m,V,ad,_,_,patches,caps,candidate,sector,roles,extra⟩:=A.tenCatalogue hk
  obtain ⟨u,align⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage.positive roles (DiskCovering.N30.Lower.B17.Base16.B16.TenAngularLanguage.physical M P T hk hm hb V.start V.action)
  rw [align] at ad patches caps candidate roles extra
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenDispatch.excluded m u (DiskCovering.N30.Lower.B17.Base16.B16.TenDispatch.remaining m u ad sector roles caps patches candidate extra)

/-- The mounted three-deep disk and its actual word survive every subscribed original face test. -/
theorem Measured.eleven_dispatch {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=11) :
    ∃(m:Fin 2297)(V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m))(u:DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.U),
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action=DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.live u ∧
      ¬DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Closed u ∧ (∀q:DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Q,u=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Open m q) := by
  obtain ⟨_,m,V,_,ad,_,ear,caps,cuts,sector,_,_,extra,extraJoint,joint,_,⟨u,align⟩,_,cofaces,_,_⟩:=A.elevenOriginal hk
  have physical : ∀q:DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Q,u=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Open m q := by
    rintro q rfl
    rw [align] at ad ear caps cuts extra extraJoint joint cofaces
    exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.remaining m q ad sector joint caps ear cuts extra extraJoint
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.clear m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.target q) cofaces)
  exact ⟨m,V,u,align,DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.unclosed m u physical,physical⟩

/-- Every marked word of the original eleven-shell, three-deep mother contradicts a funded physical face bill. -/
theorem Measured.eleven_excluded {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=11) : False := by
  obtain ⟨_,m,V,_,ad,_,ear,caps,cuts,sector,_,_,extra,extraJoint,joint,_,⟨u,align⟩,_,cofaces,_,_⟩:=A.elevenOriginal hk
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.select u
  have source:DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk V.start V.action=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.word q:=
    align.trans (congrArg DiskCovering.N30.Lower.B17.Base16.B16.ElevenAngularLanguage.live (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.select_target u))
  rw [source] at ad ear caps cuts extra extraJoint joint cofaces
  have place:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.remaining m q ad sector joint caps ear cuts extra extraJoint
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenChordOracle.clear m (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.target q) cofaces)
  exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenFinalExit.excluded m q place extra

/-- Every actual deep vertex of the eleven-shell mother has between five and eight neighbors. -/
theorem Measured.eleven_deep_degrees {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=11) :
    ∀z∈deepSites M.diagram.center,5≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤8 := by
  obtain ⟨m,V,u,_,_,physical⟩:=Measured.eleven_dispatch M A hk
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.select u
  have h:DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.Open m q:=physical q (DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.select_target u)
  let sites:=fun j:Fin 3=>V.point (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j)
  have inj:Function.Injective sites:=V.point.injective.comp (by decide : Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep)
  have all:Finset.univ.image sites=deepSites M.diagram.center:=by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz;exact V.inside _
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
      have tally:=T.partition;omega
  intro z inside
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (all.symm ▸ inside)
  have eq:DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit.degree m i=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (sites i):=
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T V.point V.point.injective (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) V.originalFaces (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i) (V.inside i)
  rw [←eq]
  exact ⟨Nat.le_of_not_gt (fun bad=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.below_five m i bad q h),
    Nat.le_of_not_gt (fun bad=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenDispatch.beyond_eight m i bad q h)⟩

/-- The upper valence bound at each of the three physical deep vertices. -/
theorem Measured.eleven_deep_le_eight {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=11) :
    ∀z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z≤8 :=
  fun z inside=>(Measured.eleven_deep_degrees M A hk z inside).2

/-- Every mounted two-deep disk survives the original twelve-shell receiver dispatch. -/
theorem Measured.twelve_dispatch {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) :
    ∃(S:Classification.TwoFanJunctions.Spine D (originalBlock M.root)),DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧
    ∃(m:Fin 814)(s:Fin 12)(n:ℕ)(u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U),m∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows ∧
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Closed u ∧
      (∀q:DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m q) := by
  obtain ⟨S,H,m,small,s,n,actual,ad,ear,_,caps,cuts,_,_,extra,extraJoint,joint,_,⟨u,align⟩,_,cofaces,twins,_,_,_⟩:=A.twelveCatalogue hk
  have physical : ∀q:DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m q := by
    intro q eq
    have same:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word q:=by
      unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word
      rw [eq]
    rw [align,same] at ad ear caps cuts extra extraJoint joint cofaces twins
    exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.remaining m q ad small joint caps ear cuts extra extraJoint (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.clear m q cofaces) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.clear m q twins)
  exact ⟨S,H,m,s,n,u,small,actual,align,DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.unclosed m u physical,physical⟩

/-- The physical twelve-shell receiver trace contains a zero or a triple receiver. -/
theorem Measured.twelve_nonbinary {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) :
    ∃(m:Fin 814)(s:Fin 12)(n:ℕ)(u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U),
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u ∧
      ¬DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Binary u ∧ (∀q:DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m q) := by
  obtain ⟨_,_,m,small,s,n,_,ad,ear,_,caps,cuts,_,_,extra,extraJoint,joint,_,⟨u,align⟩,_,cofaces,twins,_,_,_⟩:=A.twelveCatalogue hk
  rw [align] at ad ear caps cuts extra extraJoint joint cofaces twins
  have physical : ∀q:DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Q,DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.liveKey u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.target q → DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m q := by
    intro q eq
    have same:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word q:=by
      unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word
      rw [eq]
    rw [same] at ad ear caps cuts extra extraJoint joint cofaces twins
    exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.remaining m q ad small joint caps ear cuts extra extraJoint (DiskCovering.N30.Lower.B17.Base16.B16.TwelveChordOracle.clear m q cofaces) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.clear m q twins)
  exact ⟨m,s,n,u,align,DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit.unmarked m u extra physical,physical⟩

/-- A real two-deep diagram has a cyclic receiver gap of length zero or three. -/
theorem Measured.twelve_exceptional_digit {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) :
    ∃(s:Fin 12)(n:ℕ)(i:Fin 12),DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n i=0 ∨ DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n i=3 := by
  obtain ⟨_,s,n,u,align,excluded,_⟩:=Measured.twelve_nonbinary M A hk
  obtain ⟨i,hit⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit.exceptional_digit u excluded
  refine ⟨s,n,i,?_⟩
  rw [align]
  exact hit

/-- The actual two-deep chart has no triple gap. For one, two or three zero gaps it has respectively five, six or seven double gaps. -/
theorem Measured.twelve_receiver_shape {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) :
    ∃(s:Fin 12)(n:ℕ),DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit.Shape (DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n) := by
  obtain ⟨m,s,n,u,align,mixed,table⟩:=Measured.twelve_nonbinary M A hk
  exact ⟨s,n,align.symm ▸ DiskCovering.N30.Lower.B17.Base16.B16.TwelveBinaryExit.shape m u mixed table⟩

/-- Every real two-deep mother belongs to a remaining position of the full marked disk table. -/
theorem Measured.twelve_open {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) :
    ∃(S:Classification.TwoFanJunctions.Spine D (originalBlock M.root)),DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S ∧
    ∃(m:Fin 814)(s:Fin 12)(n:ℕ)(u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U),m∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.eightRows ∧
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u) := by
  obtain ⟨S,H,m,s,n,u,small,actual,align,_,go⟩:=Measured.twelve_dispatch M A hk
  exact ⟨S,H,m,s,n,u,small,actual,align,go _ (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.all_targets u)⟩

/-- Every actual open twelve-shell position obeys the two simultaneous cofacial chord constraints. -/
theorem Measured.twelve_cofaces {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hm:M.diagram.m=30) (hb:M.diagram.B=16) (hk:P.size=12) :
    ∃(m:Fin 814)(s:Fin 12)(n:ℕ)(u:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.U),DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers.word M P T hk s n=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.Open m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u) ∧ DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.Clear m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u) := by
  obtain ⟨S,_,m,s,n,u,_,actual,align,paid⟩:=Measured.twelve_open M A hk
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u
  have same:DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live u=DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word q:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.TwelveAngularLanguage.live DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.word
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.all_targets u]
  have original:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverTwinChord.twelve M P T hb hm hk S m s n actual
  rw [align,same] at original
  exact ⟨m,s,n,u,align,paid,DiskCovering.N30.Lower.B17.Base16.B16.TwelveTwinOracle.clear m q original⟩

/-- The full original-case reduction leaves the eleven-shell three-deep and twelve-shell two-deep mothers. -/
theorem remaining_mothers (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃ (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (w:Leg (original M).val→ℝ), Measured M P T w ∧
      ((P.size=11 ∧ (deepSites M.diagram.center).card=3) ∨ (P.size=12 ∧ (deepSites M.diagram.center).card=2)) := by
  obtain ⟨P,T,w,H⟩:=measured M hm hb
  refine ⟨P,T,w,H,?_⟩
  rcases T.mothers with ten|eleven|twelve
  · exact (Measured.ten_excluded M H hm hb ten.1).elim
  · exact Or.inl eleven
  · exact Or.inr twelve

/-- Every real B16 diagram under the strict thirty-site hypothesis reaches a two-deep twelve-shell chart. -/
theorem remaining_twelve (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃(P:Data M.diagram.center (originalBlock M.root))(T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (w:Leg (original M).val→ℝ),
      Measured M P T w ∧ P.size=12 ∧ (deepSites M.diagram.center).card=2 := by
  obtain ⟨P,T,w,A,three|two⟩:=remaining_mothers M hm hb
  · exact (Measured.eleven_excluded M A three.1).elim
  · exact ⟨P,T,w,A,two.1,two.2⟩

/-- The two-deep twelve-shell case has no surviving original disk and receiver placement. -/
theorem Measured.twelve_excluded {P:Data M.diagram.center (originalBlock M.root)} {T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P}
    {w:Leg (original M).val→ℝ} (A:Measured M P T w) (hk:P.size=12) : False := by
  obtain ⟨_,_,m,_,_,u,_,_,_,entry⟩:=Measured.twelve_open M A hk
  exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.excluded m (DiskCovering.N30.Lower.B17.Base16.B16.TwelveDispatch.select u) entry

/-- Every strict thirty-site diagram with sixteen boundary owners leads to an excluded tight mother. -/
theorem strict_impossible (hm:M.diagram.m=30) (hb:M.diagram.B=16) : False := by
  obtain ⟨P,T,w,A,hk,_⟩:=remaining_twelve M hm hb
  exact Measured.twelve_excluded M A hk

end
end DiskCovering.N30.Lower.B17.Base16.B16.MotherReduction
end
