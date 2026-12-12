module

public import DiskCovering.N29.Lower.Classification.Mother
public import DiskCovering.N29.Lower.B15.K11.Exit
public import DiskCovering.N29.Lower.B15.AngularThreeExit
public import DiskCovering.N29.Lower.B16.K10.SectorExit
public import DiskCovering.N29.Lower.B15.K11.RingResidual
public import DiskCovering.N29.Lower.B15.K11.MarkedPatch
public import DiskCovering.N29.Lower.B16.K11.OuterRoute
public import DiskCovering.N29.Lower.B16.K11.PortGate
public import DiskCovering.N29.Lower.B16.Sole.CurveGate
public import DiskCovering.N29.Lower.B16.Sole.FanGate
public import DiskCovering.N29.Lower.B16.Sole.FourSteps
public import DiskCovering.N29.Lower.B15.Four.IndexSeal
public import DiskCovering.N29.Lower.B15.Four.HighAddresses
public import DiskCovering.N29.Lower.B15.Four.MaskDirectory
public import DiskCovering.N29.Lower.B15.Four.EvenEarClock
public import DiskCovering.N29.Lower.B15.K12.PositiveExit
public import DiskCovering.N29.Lower.B15.MarkedStarBudget
public import DiskCovering.N29.Lower.B15.K12.PairAll
public import DiskCovering.N29.Lower.B15.DeepNegativeExit
public import DiskCovering.N29.Lower.B15.K10.Complete
public import DiskCovering.N29.Lower.B15.K12.SharpExit
public import DiskCovering.N29.Lower.B15.JoinedPairEight
public import DiskCovering.N29.Lower.B15.MassExit
public import DiskCovering.N29.Lower.B15.K12.JoinedChords
public import DiskCovering.N29.Lower.B15.SevenCut
public import DiskCovering.N29.Lower.B15.Four.AnnulusFirst
public import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine
public import DiskCovering.N29.Lower.Classification.TenInnerObstruction
public import DiskCovering.N29.Lower.B16.K9
public import DiskCovering.N29.Lower.Classification.SharpShellArea
public import DiskCovering.N29.Lower.B16.SmallEarBranch
public import DiskCovering.N29.Lower.B16.Sole.Tariff
public import DiskCovering.N29.Lower.B16.Leaf.FineBranch
public import DiskCovering.N29.Lower.B16.Ear.QuietSigned
public import DiskCovering.N29.Lower.B16.Ear.Ten334Exit
public import DiskCovering.N29.Lower.B16.Leaf.All
public import DiskCovering.N29.Lower.B16.K9.AnnulusExit
public import DiskCovering.N29.Lower.B16.JointPhysical
public import DiskCovering.N29.Lower.B16.FourCapacity
public import DiskCovering.N29.Lower.B16.FourStar
public import DiskCovering.N29.Lower.B16.RingTenTriple
public import DiskCovering.N29.Lower.B16.RingAdvances
public import DiskCovering.N29.Lower.B16.OuterSample
public import DiskCovering.N29.Lower.B16.OuterTenCatalog
public import DiskCovering.N29.Lower.B16.OuterTenLimits
public import DiskCovering.N29.Lower.B16.RingLongChord
public import DiskCovering.N29.Lower.B16.RingChordFirst
public import DiskCovering.N29.Lower.B16.K10.DiskAngleExit
public import DiskCovering.N29.Lower.B16.K10.PortGate
public import DiskCovering.N29.Lower.B16.Ring97Sparse
public import DiskCovering.N29.Lower.B16.RingHighAfter97
public import DiskCovering.N29.Lower.B16.RingStarFees
public import DiskCovering.N29.Lower.B16.RingLowShape
public import DiskCovering.N29.Lower.B16.WholeAll
public import DiskCovering.N29.Lower.B16.K11.CoreSource
public import DiskCovering.N29.Lower.B16.OuterElevenCatalog
public import DiskCovering.N29.Lower.B16.Block
public import DiskCovering.N29.Lower.B16.K9.Area
public import DiskCovering.N29.Lower.Classification.NinePairExit
public import DiskCovering.N29.Lower.Classification.SmallDeepExit
public import DiskCovering.N29.Lower.Classification.AnnularTwentyEightFull
public import DiskCovering.N29.Lower.B15.AnnularFull
public import DiskCovering.N29.Lower.B15.Profiles
public import DiskCovering.N29.Lower.B15.StripFull
public import DiskCovering.N29.Lower.B15.FanMultiplicity
public import DiskCovering.N29.Lower.B15.Bridge.Area
public import DiskCovering.N29.Lower.B15.FullArea
public import DiskCovering.N29.Lower.B15.Bridge.JointAll
public import DiskCovering.N29.Lower.B15.K10.PlainAll
public import DiskCovering.N29.Lower.B15.DoubleAngle
public import DiskCovering.N29.Lower.B15.AreaExit
public import DiskCovering.N29.Lower.B15.RimPrice
public import DiskCovering.N29.Lower.B18.Full
public import DiskCovering.N29.Lower.B15.Small
public import DiskCovering.N29.Lower.Classification.EightShellExit
public import DiskCovering.N29.Lower.Classification.FewDisks
public import DiskCovering.N29.Lower.Classification.OriginalRimBoundary
public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.N29.Lower.Classification.Unit22FanBranch
public import DiskCovering.N29.Lower.Residual.Mother
public import DiskCovering.N29.Lower.Residual.Bridge.Route
public import DiskCovering.N29.Lower.B17.K10.Original
public import DiskCovering.N29.Lower.Classification.SwitchBranch
public import DiskCovering.N29.Lower.Classification.ReceiverBranch
public import DiskCovering.N29.Lower.Classification.CountWindow

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (cross length)
open scoped BigOperators Classical
noncomputable section

namespace Layers
variable {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

-- The geometric exclusions below are applied to the physical minimum.
-- Their callers establish the full range of possible cardinalities.
theorem fifteen_28 (M : Mother D Q) (hn : n = 28) (hb : (positiveOwners d).card = 15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hsize : 10 ≤ P.size) : False :=
  B15.Classification.FifteenSmall.exclude M.autonomous D.incidences.recurs M.least.covering M.cap.le hn hb (P.size_eq ▸ hsize)

/-- Geometry retained by every original fifteen-owner terminal. -/
structure FifteenDisk (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (v o : Fin P.size→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts P.size) : Prop where
  L : B18.K9.Classification.Eighteen.Chord.NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o
  G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a
  area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v
  turns : B15.Classification.FifteenTurns.Forward a
  credit : Real.pi≤B15.Classification.FifteenTurns.credit (positiveOwners d) d o a
  deepTotal : (∑ f∈onBlock D.labels.1 Q,∑ z∈B15.Classification.FifteenOuter.deep D Q,
      if z∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z else 0)=((B15.Classification.FifteenOuter.deep D Q).card:ℝ)*(2*Real.pi)
  angleBalance : (∑ f∈B15.Classification.FifteenOuter.row D 2,DiskCovering.N29.Lower.Classification.FifteenOuter.innerAngle d f)-
      (∑ f∈B15.Classification.FifteenOuter.row D 1,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f)=2*Real.pi
  singleRows : (B15.Classification.FifteenOuter.row D 1).card=if Q.card=14 then P.size else P.size+2
  outer : B15.Classification.FifteenOuter.Outside D Q
  zeroFaces : D.labels.1.filter (fun f => Disjoint f (positiveOwners d))=onBlock D.labels.1 Q
  noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d
  noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2
  strip : B15.Classification.FifteenStrip.NoThree D hb
  occupancy : Nonempty (B15.Classification.FifteenFan.Original D hb)
  stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v
  supportRoles : P.size=10 → B15.K10.Classification.FifteenTen.Roles o
  conePay : P.size=10 → ∀ y∈positiveOwners d,
    (∑ i∈Finset.univ.filter (fun i => o i=y),(a i).val/2)≤B15.Classification.FifteenTurns.cone d y

/-- The two kinds of outside geometry have different label and area inputs. -/
inductive FifteenDomain (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (v o : Fin P.size→Fin n) : Prop where
  | bridge (shape : B15.Classification.FifteenOuter.Profile D P 13 10 12 14 3)
      (leaf : B15.Bridge.Classification.FifteenStrip.LeafCase D Q hb)
      (cost : (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(41*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100)*r^2)
      (deepDegree : ∀ z∈B15.Classification.FifteenOuter.deep D Q,(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 z).card=6)
      (budgets : B15.Classification.FifteenBridgeArea.Budgets D v)
      (ports : B15.Bridge.Classification.FifteenBridgePort.Charges D P shape.2.1)
      (aligned : B15.Bridge.Classification.FifteenBridgeExterior.Aligned P shape.2.1 v o)
      (vPorts : B15.Bridge.Classification.FifteenBridgeExterior.PaidCycle D shape.2.1 v)
      (supporters : Finset.univ.image P.supporter=Finset.univ.image o)
      (signedArea : ∃ b : Bool,B15.Classification.FifteenBridgeArea.central d v=B15.Bridge.Classification.FifteenBridgeExterior.sign b*
        B15.Bridge.Classification.FifteenBridgeExterior.area10 (fun i => d (B15.Bridge.Classification.FifteenBridgeCore.boundary P shape.2.1 i)))
      (exterior : ∃ Z : B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P shape.2.1,
        Function.Injective (B15.Bridge.Classification.FifteenBridgeExterior.vertices Z) ∧
        Finset.univ.image (B15.Bridge.Classification.FifteenBridgeExterior.vertices Z)=D.labels.1 \ onBlock D.labels.1 Q ∧
        B15.Bridge.Classification.FifteenBridgeExterior.Measurements Z ∧ B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Routed Z ∧ B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Sourced Z ∧
        B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.BoundPrice Z ∧
        B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Joint (fun i => B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i=(-1)) Z)
      (inner : ∃ C : B15.Bridge.Classification.FifteenBridgeCore.Core D Q,B15.Bridge.Classification.FifteenBridgeCore.Drawing C P shape.2.1 ∧
        B15.Bridge.Classification.FifteenBridgeCore.Source.Counts D P (B15.Bridge.Classification.FifteenBridgeCore.label C P shape.2.1) ∧
        ∃ (fr : B15.Bridge.Classification.FifteenBridgeCore.Source.Frame C P shape.2.1) (p : B15.Bridge.Classification.FifteenBridgeCore.Source.Pose),
          Finset.univ.image (B15.Bridge.Classification.FifteenBridgeCore.Source.namedFace p fr.point)=onBlock D.labels.1 Q)
  | full (A : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o) (paid : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
      (shape : B15.Classification.FifteenOuter.Profile D P 14 10 10 16 4 ∨
        B15.Classification.FifteenOuter.Profile D P 14 11 11 15 3 ∨ B15.Classification.FifteenOuter.Profile D P 14 12 12 14 2)

/-- The original fourteen-site block supplies a retained address at ten shell
sites, with all its actual sixteen triangles and four deep prices. -/
theorem fifteen_ten_selected (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) {v o : Fin P.size→Fin n} {a : B18.K9.Classification.Eighteen.Chord.Lifts P.size}
    (C : FifteenDisk D Q hb P v o a) (q14 : Q.card=14) (size : P.size=10) :
    B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Selected D Q (fun i : Fin 10=>v (finCongr size.symm i)):=by
  have sides : (B15.Classification.FifteenOuter.row D 1).card=P.size:=by simpa only [q14,ite_eq_left rfl,ite_true] using C.singleRows
  have area:=B15.Classification.OwnerAnnulus.Fifteen.area M.least hn hb (show 10≤P.size by omega) sides
    (B15.Classification.FifteenOuter.double_rows D hb C.noOOO C.noChord) C.noOOO M.cap.le C.stokes
    (fun eq=>B15.Bridge.Classification.FifteenBridgeArea.support_lower M.least M.window M.cap.le hb C.L C.G eq
      (C.supportRoles eq) (B15.Classification.FifteenTen.positive eq C.turns) (C.conePay eq))
  exact B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.from_disk M.least M.window M.autonomous hn hb q14
    (by linarith only [M.coarse]) M.cap.le P C.L C.G C.turns C.conePay area C.noOOO size

/-- The full fourteen-nonowner block with an eleven-site shell. -/
theorem fifteen_full_closed (M : Mother D Q) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) {v o : Fin P.size→Fin n}
    (A : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o) (paid : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (size : P.size=11)
    (core : Nonempty (B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size))
    (T : B15.Classification.OwnerAnnulus.Fifteen.Frame P.size) (reading : B15.Classification.OwnerAnnulus.Fifteen.Reading A hb T)
    (angular : ∀ B : B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Placement D Q P size,
      B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.cutoff (B15.Classification.OwnerAnnulus.Fifteen.count T 2) ≤
        B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.ceiling B.index)
    (rings : B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.Residual (hb:=hb) A T)
    (outer : B15.Classification.FifteenBridgeArea.whole D ≤ (B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet.full : ℝ) * r^2) : False :=
  B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.eleven_exit P M.least M.autonomous M.coarse M.cap.le
    hb A paid size core T reading angular rings outer

theorem fifteen_29_priced (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (oriented : B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Oriented P) {v o : Fin P.size→Fin n} {a : B18.K9.Classification.Eighteen.Chord.Lifts P.size}
    (common : FifteenDisk D Q hb P v o a) (orbit : FifteenDomain D Q hb P v o) : False := by
  cases orbit with
  | bridge shape leaf cost degree budgets ports aligned vPorts supporters sign exterior core =>
    obtain ⟨Z,_,_,_,_,_,_,realized⟩ := exterior
    exact B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint.no_bridge realized M.least.covering.1 M.cap.le
  | full A paid shape =>
    let : NeZero P.size := ⟨by have := P.size_ge;omega⟩
    obtain ⟨T,binding⟩ := B15.Classification.OwnerAnnulus.Fifteen.read A paid hb common.L M.autonomous.nonowners
      M.least M.cap.le common.strip common.supportRoles
    have q14 : Q.card=14 := by rcases shape with h|h|h <;> exact h.1
    have ten : 10≤P.size := by rcases shape with h|h|h <;> have size := h.2.1 <;> omega
    have sides : (B15.Classification.FifteenOuter.row D 1).card=P.size := by simpa only [q14,ite_eq_left rfl,ite_true] using common.singleRows
    have budget := B15.Classification.OwnerAnnulus.Fifteen.area M.least hn hb ten sides (B15.Classification.FifteenOuter.double_rows D hb common.noOOO common.noChord)
      common.noOOO M.cap.le common.stokes (fun size => B15.Bridge.Classification.FifteenBridgeArea.support_lower M.least M.window M.cap.le hb
        common.L common.G size (common.supportRoles size) (B15.Classification.FifteenTen.positive size common.turns) (common.conePay size))
    have sizes : P.size=10 ∨ P.size=11 ∨ P.size=12 := by
      rcases shape with h|h|h
      · exact Or.inl h.2.1
      · exact Or.inr (Or.inl h.2.1)
      · exact Or.inr (Or.inr h.2.1)
    have placed := B15.Classification.OwnerAnnulus.Fifteen.Paths.original sizes paid binding
    have real : B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T := ⟨by omega,placed⟩
    have twoRoles := B15.Classification.OwnerAnnulus.Fifteen.TwoStep.original M.least
      (cover_radius_pos M.least.covering) binding M.autonomous.nonowners real
    have originalRing := B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.physical_ring
      binding M.least M.cap.le M.autonomous.nonowners paid twoRoles
    have centralPrice := B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.central_price
      P M.autonomous binding M.least M.cap.le hn q14 sizes paid originalRing
    rcases sizes with ten | eleven | twelve
    · have cap := (show B15.Classification.FifteenBridgeArea.whole D ≤
          (B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap : ℝ) * r^2 from by
          simpa only [B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap, Rat.cast_mul, Rat.cast_sub,
            Rat.cast_div, Rat.cast_ofNat] using budget.outer)
      have joined := B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.original real common.L q14
        M.least M.cap.le cap (fifteen_ten_selected M hn hb P common q14)
      have eligible := B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.original
        P M.autonomous M.least M.cap.le hn hb q14 binding paid real ten
      have fans := (binding.ten ten).2.1
      exact B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory.ten_exit
        (joined ten) eligible (by omega) M.least M.cap.le cap q14
    · exact fifteen_full_closed M hb P A paid eleven
        (B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.classified P M.autonomous M.least M.window
          M.cap.le hn hb q14 eleven oriented centralPrice)
        T binding
        (fun B => B15.Classification.OwnerAnnulus.Fifteen.Angular.Three.original
          P M.autonomous M.least M.cap.le hn hb q14 binding paid real eleven B)
        (B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Rings.original binding real M.least M.cap.le)
        (by simpa only [B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Wallet.full, Rat.cast_mul,
          Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using budget.outer)
    · have coarse : (10 : ℝ)/49 ≤ r := by linarith only [M.coarse]
      have upperDegrees := B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.JointHigh.original
        P M.autonomous M.least coarse M.cap.le hn hb q14 common.noOOO
      have lowerDegrees := B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.joint
        P M.autonomous M.least coarse M.cap.le hn hb q14 common.noOOO
      have pair := B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.original
        P M.least M.autonomous M.window coarse M.cap.le hn hb q14 twelve common.noOOO
      have inventory := B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.fan_rows
        P M.autonomous hn hb q14 twelve pair lowerDegrees upperDegrees
      have maxDegrees := B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.Negative.original
        P M.autonomous M.least coarse M.cap.le hn hb q14 common.noOOO
      have allFans := B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.all_fans
        P M.autonomous binding M.least M.cap.le hn q14 (Or.inr (Or.inr twelve)) paid real
      have live := B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive.zero_advance
        M.least M.autonomous coarse M.cap.le hn q14 paid binding common.L twelve
      have narrow := B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.twelve_limits
        P M.autonomous M.least M.cap.le hn hb q14 twelve binding live allFans
      have joinedRange := B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.Eight.remaining
        P M.autonomous M.least M.cap.le hn hb q14 twelve centralPrice inventory maxDegrees narrow.2
      have zeros : B15.Classification.OwnerAnnulus.Fifteen.count T 0=2 := by
        have upper := narrow.1
        have skip : B15.Classification.OwnerAnnulus.Fifteen.count T 0≠1 := fun one =>
          B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Mass.one_exit
            P M.autonomous binding M.least coarse M.cap.le hn q14 twelve paid real one
        omega
      exact B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.Sharp.twelve_exit
        P M.autonomous M.least M.cap.le hn hb q14 twelve inventory joinedRange.1
        (B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Sharp.budget
          P M.autonomous binding M.least M.cap.le hn q14 twelve zeros paid real)

/-- Fifteen owners on the original weak diagram. Every central sector, budget
and exterior carrier below refers to the same simple cycle in Q. -/
theorem fifteen_29_ring (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (oriented : B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Oriented P) (_hk : 10≤P.size ∧ P.size≤13)
    (_hQ : 13≤Q.card ∧ Q.card≤14) (v o : Fin P.size→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts P.size)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a)
    (area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v)
    (turns : B15.Classification.FifteenTurns.Forward a) (credit : Real.pi≤B15.Classification.FifteenTurns.credit (positiveOwners d) d o a)
    (leaf : Q.card=14 ∨ B15.Bridge.Classification.FifteenStrip.LeafCase D Q hb)
    (strip : B15.Classification.FifteenStrip.NoThree D hb)
    (occupancy : Nonempty (B15.Classification.FifteenFan.Original D hb))
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (supportRoles : P.size=10 → B15.K10.Classification.FifteenTen.Roles o)
    (measured : Q.card=14 → ∃ A : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o,Nonempty (DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A))
    (leafLoss : B15.Bridge.Classification.FifteenStrip.LeafCase D Q hb →
      (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(41*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100)*r^2)
    (_limit : (B15.Classification.FifteenOuter.row D 1).card≤12)
    (shapes : B15.Classification.FifteenOuter.Profile D P 13 10 12 14 3 ∨ B15.Classification.FifteenOuter.Profile D P 14 10 10 16 4 ∨
      B15.Classification.FifteenOuter.Profile D P 14 11 11 15 3 ∨ B15.Classification.FifteenOuter.Profile D P 14 12 12 14 2)
    (deepTotal : (∑ f∈onBlock D.labels.1 Q,∑ z∈B15.Classification.FifteenOuter.deep D Q,
      if z∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z else 0)=((B15.Classification.FifteenOuter.deep D Q).card:ℝ)*(2*Real.pi))
    (angleBalance : (∑ f∈B15.Classification.FifteenOuter.row D 2,DiskCovering.N29.Lower.Classification.FifteenOuter.innerAngle d f)-
      (∑ f∈B15.Classification.FifteenOuter.row D 1,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle d f)=2*Real.pi)
    (singleRows : (B15.Classification.FifteenOuter.row D 1).card=if Q.card=14 then P.size else P.size+2)
    (outer : B15.Classification.FifteenOuter.Outside D Q)
    (zeroFaces : D.labels.1.filter (fun f => Disjoint f (positiveOwners d))=onBlock D.labels.1 Q)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (noChord : ∀ e∈diskEdges D.labels.1,e⊆positiveOwners d → e∈rimEdges D.labels.2) : False := by
  have common : FifteenDisk D Q hb P v o a :=
    ⟨L,G,area,turns,credit,deepTotal,angleBalance,singleRows,outer,zeroFaces,noOOO,noChord,strip,occupancy,disk,supportRoles,
      fun ten => B15.Classification.FifteenTen.cone_payment L.2.2.1 (B15.Classification.FifteenTen.positive ten turns) G.1 credit⟩
  apply fifteen_29_priced M hn hb P oriented common
  rcases shapes with bridge|full
  · have q := bridge.1
    have z := leaf.resolve_left (by omega)
    have degree := B15.Classification.FifteenDouble.original M.least M.autonomous M.window M.cap.le hb L G turns outer
      bridge.2.1 bridge.2.2.2.1 (common.supportRoles bridge.2.1) (common.conePay bridge.2.1) disk
    obtain ⟨C⟩ := B15.Bridge.Classification.FifteenBridgeCore.original M.least M.autonomous outer P bridge degree
    have lower := B15.Bridge.Classification.FifteenBridgeArea.support_lower M.least M.window M.cap.le hb L G bridge.2.1
      (common.supportRoles bridge.2.1) (B15.Classification.FifteenTen.positive bridge.2.1 turns) (common.conePay bridge.2.1)
    have budgets := B15.Bridge.Classification.FifteenBridgeArea.original M.least M.cap.le bridge.2.2.2.1 disk lower (leafLoss z)
    have drawing := B15.Bridge.Classification.FifteenBridgeCore.draw M.least M.autonomous outer P bridge C
    obtain ⟨fr,p,faces⟩ := B15.Bridge.Classification.FifteenBridgeCore.Source.original M.autonomous outer P bridge C drawing
    have ports := B15.Bridge.Classification.FifteenBridgePort.complete fr p faces M.least.covering
    obtain ⟨Z,distinct,rimRows⟩ := B15.Bridge.Classification.FifteenBridgeExterior.original M.autonomous hn hb P bridge z (Classical.choice common.occupancy)
    have extRods := B15.Bridge.Classification.FifteenBridgeExterior.measured Z M.autonomous M.least.covering distinct
    have aligned := B15.Bridge.Classification.FifteenBridgeExterior.align M.autonomous P bridge.2.1 L
    have supportRange := B15.Bridge.Classification.FifteenBridgeExterior.support_range aligned
    have supportMany := B15.Bridge.Classification.FifteenBridgeTrace.RunBook.support_many bridge.2.1 (common.supportRoles bridge.2.1) supportRange
    have wordRoute := B15.Bridge.Classification.FifteenBridgeTrace.RunBook.original M.autonomous Z extRods rimRows supportMany
    have sourceRow := B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.original Z wordRoute M.least.covering M.cap.le
    have orientation := B15.Bridge.Classification.FifteenBridgeExterior.measured_area aligned
    have joint := B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.paid_area Z sourceRow ports M.least common.stokes budgets orientation
    have signed := B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain.original joint M.least.covering.1 M.cap.le
    exact .bridge bridge z (leafLoss z) degree budgets ports aligned (B15.Bridge.Classification.FifteenBridgeExterior.measured_ports aligned ports)
      supportRange orientation ⟨Z,distinct,rimRows,extRods,wordRoute,sourceRow,B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.bind Z sourceRow ports,signed⟩ ⟨C,drawing,
      B15.Bridge.Classification.FifteenBridgeCore.Source.counts M.autonomous outer P bridge.2.1 C,fr,p,faces⟩
  · have q : Q.card=14 := by rcases full with s|s|s <;> exact s.1
    obtain ⟨A,⟨paid⟩⟩ := measured q
    exact .full A paid full

theorem fifteen_29 (M : Mother D Q) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (oriented : B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Oriented P) (hk : 10≤P.size ∧ P.size≤13)
    (hQ : 11≤Q.card) : False := by
  obtain ⟨v,o,a,L,G,area,disk,roles,ten,cover⟩ := B15.Classification.FifteenTurns.original_credit_disk M.autonomous M.cap.le (by omega)
    (show (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=P.size from P.size_eq.symm)
  have forward := ten hb.le
  have deep : P.size<Q.card := P.size_eq.symm ▸ M.autonomous.shell_lt
  have thirteen := B15.Classification.FifteenArea.thirteen_sites M.least M.window M.cap.le hb ⟨hk.1,deep⟩ L G area forward cover
  have bound := M.block_budget
  have chords := B15.Classification.FifteenOwner.no_interior_chord D M.least M.cap.le hb
  have outer := B15.Classification.FifteenOuter.outside M.autonomous P hn hb ⟨thirteen,by omega⟩ chords
  have noOOO := fun f (h : f∈D.labels.1) => B15.Classification.FifteenOwner.no_owner_face D M.least M.cap.le hb h
  have count := B15.Classification.FifteenOuter.single_rows M.autonomous P hn hb outer noOOO chords
  have limit := B15.Classification.FifteenOuter.at_most_thirteen B15.Classification.AnnularPrice.fifteen_checked M.least M.autonomous M.coarse M.cap.le hn hb P outer noOOO count
  have twelve := B15.Classification.FifteenOuter.at_most_twelve B15.Classification.AnnularPrice.cluster_checked M.least M.autonomous M.coarse M.cap.le hn hb P outer noOOO count limit
  have strip := B15.Classification.FifteenStrip.no_three (D:=D) B15.Classification.FifteenStrip.matrix_checked M.least M.cap.le hn hb
  obtain ⟨T,_⟩ := D.incidences.recurs.original_orientation M.least
  exact fifteen_29_ring M hn hb P oriented hk ⟨thirteen,by omega⟩ v o a L G area forward cover
    (B15.Bridge.Classification.FifteenStrip.original_leaf M.autonomous hb outer strip chords) strip
    (B15.Classification.FifteenFan.original M.least M.cap.le hb noOOO strip) disk (roles hb)
    (fun q => by
      obtain ⟨X⟩ := DiskCovering.N29.Lower.Classification.OwnerAnnulus.original P rfl L (by omega) (M.all_nonowners (by omega)) noOOO
      exact ⟨X,DiskCovering.N29.Lower.Classification.OwnerAnnulus.evidence M.least T (by omega) X L M.autonomous.nonowners⟩)
    (B15.Classification.FifteenFan.leaf_budget M.least hn hb T) twelve
    (B15.Classification.FifteenOuter.profiles P hk.1 outer count twelve) (B15.Classification.FifteenOuter.deep_total M.autonomous M.least outer)
    (B15.Classification.FifteenOuter.balance M.least hn hb noOOO chords)
    count
    outer (B15.Classification.FifteenOuter.zero_faces M.autonomous outer) noOOO chords

/-- Joint pricing of the outer faces of the simple shell and the same
supporters' original unit-circle footprints. -/
theorem nine_shell_min (M : Mother D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : 16 ≤ (positiveOwners d).card ∧ (positiveOwners d).card ≤ 18) : 9 ≤ P.size := by
  have h := M.least.count_le
  have ht := M.autonomous.ten
  rw [P.size_eq]
  exact (M.autonomous.shell_counts M.cap.le (by omega)).2 hb.2

/-- The remaining B16 nine-shell branch has a three-deep central disk,
one actual bridge leaf, no internal OO edge and no owner-only face. -/
theorem sixteen_nine_bridge_sourced (M : Mother D Q) (_hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (_size : P.size=9)
    (v o : Fin 9→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts 9)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (_G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a)
    (_area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v) (_forward : ∀ i,0≤(a i).val)
    (_distinct : Function.Injective o) (_centralLower : 41412263/2500000 < DiskCovering.N29.Lower.Classification.SharpShell.total d v)
    (T : Orientation D.labels) (_pos : ∀ f,0<tripleArea d (T.val f))
    (_stokes : DiskCovering.N29.Lower.Classification.SharpShell.total d v=∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)
    (_block : B16.Classification.SixteenBlock.Original D P)
    (_winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (_hn : n=29) (_q : Q.card=12) (_nc : Residual.Bridge.Receiver.BridgeLeaf.NoChord D)
    (_noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (x y : Fin n) (_leaf : B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
    (source : B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Sourced D x y v)
    (_core : Nonempty (B16.Classification.SixteenCore.Three D Q)) (runs : Nonempty (B16.Classification.SixteenCore.Runs D Q v)) : False := by
  obtain ⟨T⟩ := runs
  exact B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.no_leaf source T L M.least.covering M.cap.le

theorem sixteen_nine (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=9)
    (v o : Fin 9→Fin n) (a : B18.K9.Classification.Eighteen.Chord.Lifts 9)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
      (positiveOwners d) D.labels.1 v o) (G : B18.K9.Classification.Eighteen.Chord.NineGeometry d v a)
    (inc : B18.Classification.Eighteen.Marked.RingIncidence D.labels.1 Q v)
    (area : B18.K9.Classification.Eighteen.Chord.FaceArea d r Q.card v) (forward : ∀ i,0≤(a i).val)
    (distinct : Function.Injective o) (centralLower : 41412263/2500000 < DiskCovering.N29.Lower.Classification.SharpShell.total d v)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (stokes : DiskCovering.N29.Lower.Classification.SharpShell.total d v=∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)
    (block : B16.Classification.SixteenBlock.Original D P)
    (winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (outer : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Route D Q v o)
    (_ringWord : ∀ X : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o,∃ W : B16.Classification.OwnerAnnulus.Sixteen.Worded X hb,
      B16.Classification.OwnerAnnulus.Sixteen.Window.Inside (B16.Classification.OwnerAnnulus.Sixteen.ports W.frame 0))
    (transport : ∀ X : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o,∀ Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured X,
      ∃ B : B16.Classification.OwnerAnnulus.Sixteen.SourceWord.BoundWord X hb,
        B16.Classification.OwnerAnnulus.Sixteen.SourceWord.Physical B.pose.row (B16.Classification.OwnerAnnulus.Sixteen.SourceWord.z B Y) r ∧
        B16.Classification.SixteenPrice.Remaining B.pose.row)
    (firstJoint : Q.card=13 → ∀ X : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o,DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured X →
      ∀ j,¬ B16.Classification.SixteenJoint.Matches hb X j)
    (three : Q.card=12 → Nonempty (B16.Classification.SixteenCore.Three D Q) ∧ Nonempty (B16.Classification.SixteenCore.Runs D Q v))
    (four : Q.card=13 → (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2 ∧
      (∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2)≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2) : False := by
  have upper : DiskCovering.N29.Lower.Classification.SharpShell.total d v≤15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3 := by
    by_cases q : Q.card=13
    · apply DiskCovering.N29.Lower.Classification.SharpShell.to_physical (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]) M.least.covering.1 M.cap.le
      have h := (four q).1
      linarith only [h]
    · have lo := block.size.1
      have hi := block.size.2
      have faces := P.face_count
      have card : (onBlock D.labels.1 Q).card=13 := by omega
      have h := Finset.sum_le_sum (s:=onBlock D.labels.1 Q) (fun f hf =>
        DiskCovering.N29.Lower.Classification.OriginalArea.absolute_cap T pos M.least M.cap.le (Finset.mem_filter.mp hf).1)
      rw [stokes]
      simp only [Finset.sum_const,card,nsmul_eq_mul,Nat.cast_ofNat] at h
      norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at h ⊢
      linarith only [h]
  have near : B16.Classification.OwnerAnnulus.Sixteen.Cut.Near D hb := fun _ _ e =>
    B16.Classification.OwnerAnnulus.Sixteen.Cut.rim_neighbors M.autonomous M.least M.window M.cap.le P size L G forward distinct upper e
  have nc := B16.Classification.OwnerAnnulus.Sixteen.Cut.no_chord near
  have none := B16.Classification.OwnerAnnulus.Sixteen.Cut.no_owner_face near
  cases outer with
  | outside x away no =>
    obtain ⟨hn,q,y,leaf⟩ := B16.Classification.OwnerAnnulus.Sixteen.Cut.attachment M.autonomous M.least block hb nc x away no
    obtain ⟨source⟩ := B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.original M.autonomous M.least M.cap.le hb P size L inc distinct nc none leaf
    exact sixteen_nine_bridge_sourced M hb P size v o a L G area forward distinct centralLower T pos stokes block winding
      hn q nc none x y leaf source (three q).1 (three q).2
  | ear full face mem all => exact none face mem all
  | annulus full clean X Y =>
    by_cases sample : Q.card=13 ∧ ∃ i,B16.Classification.SixteenJoint.Matches hb X i
    · obtain ⟨nQ,i,tag⟩ := sample
      exact firstJoint nQ X Y i tag
    · obtain ⟨B,phys,which⟩ := transport X Y
      exact B16.K9.Classification.SixteenNinePlain.no_annulus B Y phys which M.least.covering.1 M.cap.le

/-- Every field comes from the same full chordless block and its ordered shell. -/
structure SixteenRing (D : PhysicalDiagram d mark r) (Q : Finset (Fin n))
    (hb : (positiveOwners d).card=16) (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] where
  full : Q=Finset.univ \ positiveOwners d
  count : Q.card=13
  noOwnerFace : ∀ f∈D.labels.1,¬f⊆positiveOwners d
  v : Fin P.size→Fin n
  o : Fin P.size→Fin n
  stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v
  annulus : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o
  paid : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured annulus
  word : B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o
  first : B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.Misses word
  angles : B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.Observed word
  stars : ∀ x∈Q\DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1,(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card≤9

theorem sixteen_one_ear_ten (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (_hn : n=29)
    (_block : B16.Classification.SixteenBlock.Original D P) (_winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (_full : Q=Finset.univ \ positiveOwners d) (_q13 : Q.card=13) (k : P.size=10)
    (i : B16.Classification.SixteenSmallEar.Slot) (one : B16.Classification.SixteenTwoEar.Unique D hb i) (R : B16.Classification.SixteenSingleEar.Compressed D hb i)
    (_tally : (B15.Classification.FifteenOuter.row D 1).card≤11) (core : B16.Ear.Classification.SixteenSingleEar.Ten.Observed D Q hb P i R)
    (ordered : B16.Ear.Classification.SixteenSingleEar.Ten.Census.Ordered core)
    (_row : B16.Ear.Classification.SixteenSingleEar.Ten.Census.Key (decide (B16.Ear.Classification.SixteenSingleEar.Ten.Census.adj core ordered.right ordered.left))
      (fun t=>B16.Ear.Classification.SixteenSingleEar.Ten.Census.moment (B16.Ear.Classification.SixteenSingleEar.Ten.Census.count core) (B16.Ear.Classification.SixteenSingleEar.Ten.Census.pureSSS · t))
      (fun j=>B16.Ear.Classification.SixteenSingleEar.Ten.Census.solos core (B16.Ear.Classification.SixteenSingleEar.Ten.Census.orderedKey ordered j))
      (fun j=>B16.Ear.Classification.SixteenSingleEar.Ten.Census.backed core (B16.Ear.Classification.SixteenSingleEar.Ten.Census.orderedKey ordered j)))
    (_retained : B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.originalRow core ordered∈B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.retainedRows)
    (triangle : B16.Ear.Classification.SixteenSingleEar.Ten.Census.adj core ordered.right ordered.left)
    (physicalRow : B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.originalRow core ordered=B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow)
    (_wallet : B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.Recorded R P)
    (_mixed : ∀ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) → B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.SignedReadings R P T) : False := by
  exact B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore.exclude M.autonomous M.least M.coarse M.cap.le k one core ordered physicalRow triangle

def TenRoute {m : ℕ} (g : Fin m → ℕ) (k : m=10) : Prop :=
  ∃ (x : B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (row : B16.K10.Classification.SixteenRingCore.TenJoint.Row) (f : Bool) (a : Fin 10),
    B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row ∧ row.kind < 4 ∧ ∀ s : Fin row.word.length,
    row.word[s.val] = g (finCongr k.symm (B16.Classification.SixteenRingCore.Outer.oldShell f a (B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position x s.val)))

theorem ten_route {m : ℕ} [NeZero m] (g : Fin m → ℕ) (k : m=10) (priced : B16.Classification.SixteenRingCore.Outer.Book.Ten.Active g k) :
    TenRoute g k := by
  subst m
  exact B16.K10.Classification.SixteenRingCore.TenJoint.Routing.from_active g priced

def TenMeasured {m : ℕ} (_g : Fin m → ℕ) (r : ℝ) (_k : m=10) : Prop :=
  ∃ (x : B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (row : B16.K10.Classification.SixteenRingCore.TenJoint.Row),
    B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x = some row ∧ row.kind < 4 ∧
    (row.kind < 2 → Nonempty (B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Measured row r))

theorem ten_measured {m : ℕ} [NeZero m] {g : Fin m → ℕ} (k : m=10)
    (D : B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (priced : B16.Classification.SixteenRingCore.Outer.Book.Ten.Active g k) :
    TenMeasured g r k := by
  subst m
  exact B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.original D priced

def TenCentral {m : ℕ} [NeZero m] {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}
    (W : B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (k : m=10) : Prop := by
  subst m
  exact ∃ L : B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl, Nonempty (B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.SectorRoute D Q W L)

theorem ten_central {m : ℕ} [NeZero m] {v o : Fin m → Fin n} {hb : (positiveOwners d).card=16}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=10)
    (A : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : Mother D Q) (none : ∀ z∈D.labels.1,¬z⊆positiveOwners d) (count : (onBlock D.labels.1 Q).card≤14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (k : m=10) (priced : B16.Classification.SixteenRingCore.Outer.Book.Ten.Active W.g k)
    (atlas : B16.K10.Classification.SixteenRingCore.TenDisk.Ports.Active D Q W k)
    (low : B16.Classification.SixteenRingCore.LowShape D Q W)
    (five : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 z).card) → B16.Classification.SixteenRingCore.High.After97 D Q W k) : TenCentral (Q:=Q) W k := by
  subst m
  obtain ⟨L,_⟩ := atlas
  exact ⟨L,B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.sector_remaining P sz A Y W M.least L M.coarse M.cap.le M.autonomous none count identity low five priced⟩

def SixteenTenGoal : Prop :=
  ∀ {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (_M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (_hn : n=29) (k : P.size=10)
    (_block : B16.Classification.SixteenBlock.Original D P) (_winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (R : SixteenRing D Q hb P) (_priced : B16.Classification.SixteenRingCore.Outer.Book.Ten.Active R.word.g k) (_route : TenRoute R.word.g k) (_measured : TenMeasured R.word.g r k) (_selection : TenCentral (Q:=Q) R.word k) (_core : B16.Classification.SixteenRingCore.Three D Q)
    (_atlas : B16.K10.Classification.SixteenRingCore.TenDisk.Ports.Active D Q R.word k)
    (_coreArea : ∀ L:B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q R.word k,L.index∉B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax.ids)
    (_sparse97 : B16.Classification.SixteenRingCore.Sparse97.Forbidden D R.word k)
    (_short : B16.Classification.SixteenRingCore.LongChord.Local D R.word k)
    (_chords : ∀ j t,R.v (R.word.perm t)∈DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 (R.v (R.word.perm j)) →
      B16.Classification.SixteenRingCore.ChordWindow.feasibleWith R.word.g j t=true)
    (_runs : ∀ j,R.word.g j≤3)
    (_high : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 z).card) → B16.Classification.SixteenRingCore.High.After97 D Q R.word k)
    (_fees : B16.Classification.SixteenRingCore.StarFees D Q) (_charged : B16.Classification.SixteenRingCore.LowShape D Q R.word), False

theorem sixteen_ten_closed : SixteenTenGoal := by
  intro n d r mark D Q M hb P inst hn k block winding R priced route measured selection core atlas coreArea sparse short chords runs high fees charged
  exact B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes.eliminate_at P k R.annulus R.paid R.word block M.least
    hn M.coarse M.cap.le M.autonomous R.noOwnerFace core.central R.stokes k selection

def SixteenElevenGoal : Prop :=
  ∀ {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (_M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (_hn : n=29) (k : P.size=11)
    (_block : B16.Classification.SixteenBlock.Original D P) (_winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (R : SixteenRing D Q hb P) (_priced : B16.Classification.SixteenRingCore.Outer.Book.Eleven.Active R.word.g k) (_core : B16.Classification.SixteenRingCore.Two D Q) (atlas : B16.K11.Classification.SixteenRingCore.Eleven.Attached D Q R.v k) (_ports : B16.K11.Classification.SixteenRingCore.Eleven.Ports.Physical R.v k d r) (_placed : B16.K11.Classification.SixteenRingCore.Eleven.Annular.OnOriginal R.word k atlas)
    (_fees : B16.Classification.SixteenRingCore.StarFees D Q) (_charged : B16.Classification.SixteenRingCore.LowShape D Q R.word), False

theorem sixteen_eleven_closed : SixteenElevenGoal := by
  intro n d r mark D Q M hb P inst hn k block winding R priced core atlas ports placed fees charged
  exact B16.K11.Classification.SixteenRingCore.Eleven.Annular.eliminate_at R.word k atlas M.least M.cap.le placed

theorem sixteen_ring_twelve_scalar_sweep : B16.Sole.Classification.SixteenSole.Moving.Remaining ∧ B16.Sole.Classification.SixteenSole.FanSweep.Missing :=
  ⟨B16.Sole.Classification.SixteenSole.Moving.bank,B16.Sole.Classification.SixteenSole.FanSweep.Search.all⟩

theorem sixteen_ring_twelve_local_prices (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (_hn : n=29) (_k : P.size=12)
    (_block : B16.Classification.SixteenBlock.Original D P) (_winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (R : SixteenRing D Q hb P)
    {x : Fin n} (C : B16.Sole.Classification.SixteenSole.Circle D Q x) (advances : ∀ j,R.word.g j≤3)
    (z : Fin 248)
    (address : B16.Sole.Classification.SixteenSole.Tariff.«matches» (B16.Sole.Classification.SixteenSole.Tariff.keys.get z).1 R.word x)
    (T : Orientation D.labels) (_pos : ∀ f,0<tripleArea d (T.val f)) :
    B16.Sole.Classification.SixteenSole.Invoice.RemainingMass R.word x ∧
      B16.Sole.Classification.SixteenSole.Invoice.Rest R.word x (B16.Sole.Classification.SixteenSole.Tariff.prices.get (B16.Sole.Classification.SixteenSole.Tariff.keys.get z).2) := by
  obtain ⟨bank,strips⟩:=sixteen_ring_twelve_scalar_sweep
  exact ⟨B16.Sole.Classification.SixteenSole.Invoice.from_curves bank R.word C,
    B16.Sole.Classification.SixteenSole.Invoice.from_uniform bank (B16.Sole.Classification.SixteenSole.PolynomialFan.uniform (B16.Sole.Classification.SixteenSole.FanSweep.below (B16.Sole.Classification.SixteenSole.FanSweep.remaining strips))) R.annulus M.least R.word C z address advances M.coarse M.cap.le⟩

theorem sixteen_ring_twelve_fan_bill (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (hn : n=29) (k : P.size=12)
    (block : B16.Classification.SixteenBlock.Original D P) (winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (R : SixteenRing D Q hb P)
    {x : Fin n} (C : B16.Sole.Classification.SixteenSole.Circle D Q x) (advances : ∀ j,R.word.g j≤3)
    (measure : B16.Sole.Classification.SixteenSole.Tariff.Measures R.word x) (z : Fin 248)
    (address : B16.Sole.Classification.SixteenSole.Tariff.«matches» (B16.Sole.Classification.SixteenSole.Tariff.keys.get z).1 R.word x)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    let key:=B16.Sole.Classification.SixteenSole.Tariff.keys.get z
    (B16.Sole.Classification.SixteenSole.Tariff.factor (B16.Sole.Classification.SixteenSole.Tariff.prices.get key.2):ℝ)*Real.pi-
      (B16.Sole.Classification.SixteenSole.Tariff.cost key.1 (B16.Sole.Classification.SixteenSole.Tariff.prices.get key.2):ℝ)≤B16.Sole.Classification.SixteenSole.Central.net D Q (1/r) T := by
  obtain ⟨cells,fans⟩:=sixteen_ring_twelve_local_prices M hb P hn k block winding R C advances z address T pos
  exact B16.Sole.Classification.SixteenSole.Invoice.lower R.annulus M.autonomous P M.least R.word k k R.count hn C measure z address T
    (B16.Sole.Classification.SixteenSole.Invoice.zeroes R.annulus R.word C z address (B16.Sole.Classification.SixteenSole.Invoice.interior R.word C cells))
    (B16.Sole.Classification.SixteenSole.Invoice.positive R.annulus M.autonomous R.paid M.least R.word C R.noOwnerFace T _ (B16.Sole.Classification.SixteenSole.Invoice.endpoints R.annulus M.least R.word C z address advances fans))

theorem sixteen_ring_twelve (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (hn : n=29) (k : P.size=12)
    (block : B16.Classification.SixteenBlock.Original D P) (winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (R : SixteenRing D Q hb P) (sole : B16.Sole.Classification.SixteenSole.Tariff.Bound D Q hb P.size)
    (advances : ∀ j,R.word.g j≤3) : False := by
  obtain ⟨x,C,_,source⟩:=sole
  obtain ⟨_,⟨z,address⟩,measure,close⟩:=source R.v R.o R.annulus R.paid R.word
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M.least
  exact close z address T pos (sixteen_ring_twelve_fan_bill M hb P hn k block winding R C advances measure z address T pos)

theorem sixteen_ten_to_twelve (M : Mother D Q) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] (hs : 10≤P.size ∧ P.size≤12)
    (_deep : P.size<Q.card) (hn : n=29) (block : B16.Classification.SixteenBlock.Original D P)
    (winding : B16.Classification.SixteenWind.form (switchPoint D.turns)≤0)
    (outer : B16.Leaf.Classification.SixteenLeaf.Surgery.FullBoundary D hb P)
    (stars : ∀ v o : Fin P.size→Fin n,∀ A : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Full D Q v o,DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A →
      ∀ x∈Q\DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1,(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 x).card≤9)
    (sole : P.size=12 → B16.Sole.Classification.SixteenSole.Tariff.Bound D Q hb P.size) : False := by
  cases outer with
  | ear full q13 k i one tally =>
    obtain ⟨R⟩ := B16.Classification.SixteenSingleEar.physical D hb M.least hn.le M.coarse M.cap.le one
    rcases k with ten|eleven
    · obtain ⟨core⟩:=B16.Ear.Classification.SixteenSingleEar.Ten.original M.autonomous M.least M.coarse M.cap.le hn q13 ten block one R
      obtain ⟨ordered⟩:=B16.Ear.Classification.SixteenSingleEar.Ten.Census.ordered core
        (B16.Ear.Classification.SixteenSingleEar.Ten.connected M.autonomous M.least M.coarse M.cap.le one ten core)
      have survives:=B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.original M.autonomous M.least M.coarse M.cap.le ten one core ordered
          (B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.last_five M.autonomous M.least M.coarse M.cap.le ten one (by omega) core ordered)
      exact sixteen_one_ear_ten M hb P hn block winding full q13 ten i one R tally core ordered
        (B16.Ear.Classification.SixteenSingleEar.Ten.Census.physicalKey ten core ordered)
        survives (B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Path.triangle survives)
        (B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.actual M.autonomous M.least M.coarse M.cap.le ten one core ordered survives)
        (B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.identity M.autonomous M.least M.coarse M.cap.le one core)
        (B16.Ear.Classification.SixteenSingleEar.Ten.Quiet.original_signed M.least M.coarse M.cap.le one)
    · exact B16.Ear.Classification.SixteenSingleEar.Eleven.exclude M.autonomous M.least M.coarse M.cap.le hn q13 eleven one R
  | @ring full none counts v o stokes A paid W first angles =>
    let R : SixteenRing D Q hb P := ⟨full,counts.2,none,v,o,stokes,A,paid,W,first,angles,stars v o A paid⟩
    by_cases ten : P.size=10
    · obtain ⟨core⟩:=B16.Classification.SixteenRingCore.three block R.count ten
      have proof:=(B16.Classification.SixteenRingCore.split P rfl R.count hb hn M.least R.full R.annulus).2 (by omega)
      have priced:=B16.Classification.SixteenRingCore.Outer.Book.Ten.physical R.word R.angles ten M.least.covering.1 M.cap.le
      have short:=B16.Classification.SixteenRingCore.LongChord.physical P ten M.autonomous M.least M.window M.cap.le (by have:=R.count;omega) R.annulus R.word ten
      have sparse:=B16.Classification.SixteenRingCore.Sparse97.original M.least M.cap.le R.word ten
      have disk:=B16.K10.Classification.SixteenRingCore.TenDisk.physical P ten R.count M.autonomous block R.annulus R.word ten short R.stars
      have atlas := B16.K10.Classification.SixteenRingCore.TenDisk.Ports.original M.least (B16.K10.Classification.SixteenRingCore.TenDisk.Window.original M.least M.cap.le R.word ten priced (B16.K10.Classification.SixteenRingCore.TenDisk.joint R.word ten disk sparse))
      have low : B16.Classification.SixteenRingCore.LowShape D Q R.word := by
        rcases proof with low|⟨_,all⟩
        · exact B16.Classification.SixteenRingCore.low_shape P rfl (Or.inl ten) block M.least M.autonomous R.annulus R.word R.noOwnerFace low
        · have forced:=B16.Classification.SixteenRingCore.forced P rfl R.annulus M.autonomous R.word R.noOwnerFace all
          exact (B16.Classification.SixteenRingCore.Whole.excludes_all_six P M.autonomous M.least M.cap.le block ten R.count core R.annulus R.word ten all forced).elim
      have five : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(DiskCovering.N29.Lower.Classification.Eighteen.neighbors D.labels.1 z).card) → B16.Classification.SixteenRingCore.High.After97 D Q R.word ten :=
        fun higher=>B16.Classification.SixteenRingCore.High.unpaid97 M.least M.cap.le R.word ten (B16.Classification.SixteenRingCore.High.five P block core M.autonomous ten R.count R.annulus R.word ten higher)
      apply sixteen_ten_closed M hb P hn ten block winding R priced (ten_route R.word.g ten priced) (ten_measured ten R.word.drawing priced)
        (ten_central P ten R.annulus R.paid R.word M R.noOwnerFace core.central.le R.stokes ten priced atlas low five) core atlas
        (B16.K10.Classification.SixteenRingCore.TenDisk.Area.Tax.rejected P ten R.count R.annulus R.paid M.autonomous M.least M.cap.le hn block) sparse short
        (fun _ _ ed=>B16.Classification.SixteenRingCore.ChordWindow.under_chord R.word M.least M.cap.le ed) (B16.Classification.SixteenRingCore.Outer.Book.Ten.physical_run_cap ten priced)
        five
        (B16.Classification.SixteenRingCore.star_fees P block M.least M.autonomous (by rw [core.central];decide)) low
    by_cases eleven : P.size=11
    · obtain ⟨core⟩:=B16.Classification.SixteenRingCore.two M.least M.window M.coarse M.cap.le eleven R.full R.count block R.stars
      have proof:=(B16.Classification.SixteenRingCore.split P rfl R.count hb hn M.least R.full R.annulus).2 (by omega)
      obtain ⟨atlas⟩:=B16.K11.Classification.SixteenRingCore.Eleven.physical D M.autonomous M.least M.window M.cap.le P hb hn eleven R.count block core R.annulus eleven
      have exterior:=B16.Classification.SixteenRingCore.Outer.Book.Eleven.physical R.word R.angles eleven M.least.covering.1 M.cap.le
      have ports:=B16.K11.Classification.SixteenRingCore.Eleven.Ports.measured atlas
      have charged:=B16.Classification.SixteenRingCore.low_shape P rfl (Or.inr (Or.inl eleven)) block M.least M.autonomous R.annulus R.word R.noOwnerFace (proof.resolve_right (by rintro ⟨h,_⟩;omega))
      have located:=B16.K11.Classification.SixteenRingCore.Eleven.Annular.physical R.annulus R.paid M.autonomous R.word M.least M.coarse M.cap.le R.noOwnerFace eleven exterior ports core.central.le R.stokes charged.1 atlas
      exact sixteen_eleven_closed M hb P hn eleven block winding R exterior core atlas ports located (B16.Classification.SixteenRingCore.star_fees P block M.least M.autonomous (by rw [core.central];decide)) charged
    have twelve : P.size=12 := by omega
    exact sixteen_ring_twelve M hb P hn twelve block winding R (sole twelve)
      (B16.Sole.Classification.SixteenSole.Fan.three A M.autonomous M.least M.coarse M.cap.le P twelve counts.2 hn W none)

theorem sixteen (M : Mother D Q) (hb : (positiveOwners d).card = 16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : 9 ≤ P.size ∧ P.size < Q.card) (hn : n = 28 ∨ n = 29) : False := by
  have b := M.block_budget
  have q := M.autonomous.ten
  by_cases h9 : P.size=9
  · obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M.least
    obtain ⟨v,o,a,l,g,ha,forward,hi,inc,stokes⟩ := (B16.Classification.Autonomous.sixteen_nine M.autonomous) M.cap.le (by omega) T hb
      (P.size_eq ▸ h9)
    have big := B16.K9.Classification.SixteenArea.twelve_sites (D:=D) M.least M.window M.cap.le hb l g ha hi
    have shape := B16.Classification.SixteenBlock.original M.autonomous M.least P hb hn ⟨big,by omega⟩ hs.1 hs.2
    have areaLower := DiskCovering.N29.Lower.Classification.SharpShell.nine_area (D:=D) M.least M.window M.cap.le hb l g forward hi
    have total : DiskCovering.N29.Lower.Classification.SharpShell.total d v=∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f := by
      simpa [DiskCovering.N29.Lower.Classification.SharpShell.total,DiskCovering.N29.Lower.Classification.SharpShell.scale,B17Unit22.OrdinaryFoot.q,div_mul_eq_mul_div] using DiskCovering.N29.Lower.Classification.BlockStokes.scaled T pos stokes
    have capacity := fun size => B16.Classification.SixteenCore.original_caps M.least M.autonomous M.window M.cap.le M.least.count_le hb P shape size h9 l g inc T pos stokes
    exact sixteen_nine M hb P h9 v o a l g inc ha forward hi areaLower T pos total shape
      (B16.Classification.SixteenWind.original D hb)
      (DiskCovering.N29.Lower.Classification.OwnerAnnulus.route M.least M.autonomous P h9 (by omega) T l)
      (fun X => by
        obtain ⟨W⟩ := B16.Classification.OwnerAnnulus.Sixteen.physical M.least M.cap.le X hb hi l M.autonomous.nonowners
        exact ⟨W,B16.Classification.OwnerAnnulus.Sixteen.Window.physical M.least M.cap.le W l M.autonomous.nonowners⟩)
      (fun X Y => by
        obtain ⟨W⟩ := B16.Classification.OwnerAnnulus.Sixteen.physical M.least M.cap.le X hb hi l M.autonomous.nonowners
        obtain ⟨B⟩ := B16.Classification.OwnerAnnulus.Sixteen.SourceWord.bind W
          (B16.Classification.OwnerAnnulus.Sixteen.Window.physical M.least M.cap.le W l M.autonomous.nonowners)
        have lower : 0≤B16.Classification.OwnerAnnulus.Sixteen.SourceWord.polygon (d ∘ v) := by
          simp only [B16.Classification.OwnerAnnulus.Sixteen.SourceWord.polygon,Function.comp_apply,←Finset.sum_div]
          simp only [DiskCovering.N29.Lower.Classification.SharpShell.total,DiskCovering.N29.Lower.Classification.SharpShell.scale,
            show ∀ z : Fin 9,finRotate 9 z=z+1 by decide +kernel] at areaLower
          norm_num at areaLower
          linarith only [areaLower]
        have bounds :
            (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))/2≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2 ∧
            (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2 := by
          by_cases size : Q.card=13
          · exact capacity size
          · exact B16.Classification.OwnerAnnulus.Sixteen.SourceWord.twelveCaps P X M.least.covering h9
              (by have := shape.size; omega) hb T pos stokes
        have upper := bounds.1
        simp only [show ∀ z : Fin 9,finRotate 9 z=z+1 by decide +kernel] at upper
        have phys := B16.Classification.OwnerAnnulus.Sixteen.SourceWord.measured B Y (by have := D.incidences.face_count;omega) lower
          (by simpa only [B16.Classification.OwnerAnnulus.Sixteen.SourceWord.polygon,Function.comp_apply,←Finset.sum_div] using upper)
          bounds.2
        exact ⟨B,phys,B16.Classification.SixteenPrice.remaining phys (pow_le_pow_left₀ M.least.covering.1 M.cap.le 2)⟩)
      (fun size X Y j => B16.Classification.SixteenJoint.impossible M.least M.cap.le hb (by have := D.incidences.face_count; omega) X Y
        (capacity size).1 (capacity size).2 (B16.Classification.SixteenWind.original D hb) j)
      (fun size => by
        obtain ⟨T₃⟩ := B16.Classification.SixteenCore.original P shape size h9 (fun _ hz => B16.Classification.FiveLink.six_or_more M.least M.cap.le areaLower T pos total P shape size h9 hz
          (B16.Classification.SixteenStar.five_or_more M.least M.autonomous M.window M.cap.le (by omega) hb P shape h9 size hz)
          (fun deg => B16.Classification.FiveLink.original_patch M.least M.autonomous M.window M.cap.le (by omega) shape l g inc hz deg))
        exact ⟨⟨T₃⟩,B16.Classification.SixteenCore.three_runs M.autonomous P shape size h9 l T₃⟩)
      capacity
  · have big := B16.K10.Classification.SixteenTen.block_lower M.autonomous M.least M.window M.cap.le hb P (by omega) hs.2 (by omega)
    obtain ⟨T,_⟩ := D.incidences.recurs.original_orientation M.least
    let : NeZero P.size := ⟨by omega⟩
    have block := B16.Classification.SixteenBlock.original M.autonomous M.least P hb hn ⟨big,by omega⟩ hs.1 hs.2
    obtain ⟨v,o,L,roles,stokes⟩ := B16.Classification.SixteenRoleBudget.original M.autonomous M.cap.le hb
      (by have := block.size;omega) P.size_eq.symm
    have route := DiskCovering.N29.Lower.Classification.OwnerAnnulus.route M.least M.autonomous P rfl (by omega) T L
    have observed:=B16.Classification.OwnerAnnulus.Sixteen.Wide.classified (hb:=hb) M.least M.autonomous M.coarse M.cap.le hn (by omega) hs.2 block L roles stokes route
    rcases hn with small|full
    · exact B16.Classification.SixteenSmallEar.original_28 M.least small M.coarse M.cap.le observed
    · exact sixteen_ten_to_twelve M hb P (by omega) hs.2 full block (B16.Classification.SixteenWind.original D hb)
        (B16.Leaf.Classification.SixteenLeaf.Surgery.full_boundary M.least M.coarse M.cap.le
          (B16.Leaf.Classification.SixteenLeaf.Surgery.two_ten_boundary M.least M.coarse M.cap.le
          (B16.Leaf.Classification.SixteenLeaf.Surgery.measured_boundary M.least M.autonomous
          (B16.Leaf.Classification.SixteenLeaf.Surgery.cluster_boundary M.least M.autonomous M.cap.le
          (B16.Leaf.Classification.SixteenLeaf.Surgery.short_boundary M.least full.le M.coarse M.cap.le
          (B16.Leaf.Classification.SixteenLeaf.Surgery.at_boundary M.least M.autonomous M.cap.le
          (B16.Classification.SixteenFourLeaf.at_boundary M.least M.autonomous full.le M.coarse M.cap.le
          (B16.Classification.SixteenSingleEar.at_boundary M.least full M.coarse M.cap.le (by omega)
          (B16.Classification.SixteenTwoEar.at_boundary D hb M.least full.le M.coarse M.cap.le M.autonomous
          (B16.Classification.SixteenThreeOwner.at_boundary D hb M.least full.le M.coarse M.cap.le M.autonomous observed))
          (B16.Classification.SixteenSingleEar.original M.least M.autonomous full M.coarse M.cap.le (by omega))))))))))
        (fun _ _ A Y _ deep => B16.Classification.SixteenRingStar.degree A Y M.least M.autonomous M.cap.le hb full deep)
        (fun twelve => B16.Sole.Classification.SixteenSole.Tariff.source (P:=P) M.least M.autonomous M.window M.coarse M.cap.le full twelve <| B16.Sole.Classification.SixteenSole.account D hb P.size (cover_radius_pos M.least.covering)
          (B16.Sole.Classification.SixteenSole.original D M.least M.autonomous M.window M.cap.le block twelve hs.2
            (M.all_nonowners (by have := block.size; omega))))

/- Two original adjacent low disks remain in the nine-shell 28-site case.
The block is the entire complement of the true positive owners. -/

end Layers
end
end DiskCovering.N29.Lower.Classification
