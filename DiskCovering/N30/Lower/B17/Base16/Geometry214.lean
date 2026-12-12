module

public import DiskCovering.N30.Lower.B17.Base16.Geometry035
public import DiskCovering.N30.Lower.B17.Base16.Geometry179
public import DiskCovering.N30.Lower.B17.Base16.Geometry180
public import DiskCovering.N30.Lower.B17.Base16.Geometry212
public import DiskCovering.N30.Lower.B17.Base16.Geometry213
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def chartAt (i : ℕ) : Chart := charts[i]?.getD default

/-- The inherited charge forms must involve only the physical collar slots.
Every Gram column and multiplier is tested on the reconstructed bill list. -/
@[no_expose] def checkRow (row : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) : Bool :=
  let c := chartAt row.shape
  decide (row.shape < charts.size ∧ row.shift = c.wordCode) &&
    ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited c.word).all (fun b => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm b.form) &&
      Eight.TwoSite.checkFor c.bills row)

@[no_expose] def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (keys : List ℕ) : Bool :=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none => false
  | some rows => decide (rows.map Double.Row.shape = keys) && rows.all checkRow

@[no_expose] def acceptsScaled (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (keys : List ℕ) : Bool :=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none => false
  | some rows => decide (rows.map Double.Row.shape = keys) && rows.all checkRow

def Certified (i : ℕ) : Prop :=
  ∃ row : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row, row.shape = i ∧ checkRow row = true

theorem certified_of_accepts {p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload} {keys : List ℕ}
    (ok : accepts p keys = true) {i : ℕ} (hi : i ∈ keys) : Certified i := by
  unfold accepts at ok
  cases h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none => simp only [h] at ok; contradiction
  | some rows =>
    rw [h] at ok
    obtain ⟨eqKeys, allRows⟩ := Bool.and_eq_true_iff.mp ok
    rw [← of_decide_eq_true eqKeys] at hi
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp hi
    exact ⟨r, eq, List.all_eq_true.mp allRows r mem⟩

theorem certified_of_acceptsScaled {p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload} {keys : List ℕ}
    (ok : acceptsScaled p keys = true) {i : ℕ} (hi : i ∈ keys) : Certified i := by
  unfold acceptsScaled at ok
  cases h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none => simp only [h] at ok; contradiction
  | some rows =>
    rw [h] at ok
    obtain ⟨eqKeys, allRows⟩ := Bool.and_eq_true_iff.mp ok
    rw [← of_decide_eq_true eqKeys] at hi
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp hi
    exact ⟨r, eq, List.all_eq_true.mp allRows r mem⟩

theorem certified_checks {i : ℕ} (h : Certified i) :
    ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inherited (chartAt i).word).all (fun b => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm b.form)) = true ∧
      ∃ row : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row, Eight.TwoSite.checkFor (chartAt i).bills row = true := by
  obtain ⟨row, rfl, ok⟩ := h
  unfold checkRow at ok
  obtain ⟨small, gram⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  exact ⟨small, row, gram⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TightMothers
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.MinimumStress Classification.ShortCaps
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.OwnerWindows Classification.MinimumWeights B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain.Strips.Pairs.Chain
open Individual.MinimumPlacement Individual.ReflectedPlacement
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem four_ear (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (h : C.band=.four) :
    ears M.diagram=1 := by
  obtain ⟨j,e,f,R⟩:=LongCells.Double.FourEar.actual M hb hm.le S C h
  have only : layer (Classification.MinimumStress.original M).val (Q (Classification.MinimumStress.original M).val) 0={e} := by
    ext g
    exact ((pure_iff (Classification.MinimumStress.original M).val g).symm.trans (R.faces.sole g)).trans Finset.mem_singleton.symm
  have cnt : ears (Classification.MinimumStress.original M).val=1 := by rw [ears,only,Finset.card_singleton]
  rw [show (Classification.MinimumStress.original M).val=M.diagram from M.trace_initial] at cnt
  exact cnt

structure FourAnchors {w : Leg (Classification.MinimumStress.original M).val→ℝ} (C : MinimumCell M w) : Prop where
  loose : Finset.univ \ loadedPins M w={afterPin M C.first 1,afterPin M C.first 2}
  loads : (loadedPins M w).card=14
  tight : ∀ t,t≠afterPin M C.first 1 → t≠afterPin M C.first 2 →
    ∀ b : Bool,sqDist ((scaled M).q t) ((scaled M).c (site (.inr (t,b))))=1

private theorem four_anchors (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (C : MinimumCell M w) (one : C.inside=1) :
    FourAnchors M C := by
  let G : IsolatedGap M w:=⟨C.first,C.inside,C.room,C.isolatedL,C.isolatedR,C.loadL,C.loadR,C.gap⟩
  let code : Fin (((Classification.MinimumStress.original M).val).B) × Fin (((Classification.MinimumStress.original M).val).B):=(C.first,⟨1,by have room:=C.room;omega⟩)
  have hit : code∈originalRuns M w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,G,rfl,one⟩
  have single : originalRuns M w={code} := by
    ext t
    exact ⟨fun h=>Finset.mem_singleton.mpr (Finset.card_le_one_iff.mp (at_most_one_run M hb hm S A) h hit),
      fun h=>(Finset.mem_singleton.mp h).symm ▸ hit⟩
  have inner : (originalRuns M w).biUnion (runInterior M)={afterPin M C.first 1,afterPin M C.first 2} := by
    rw [single,Finset.singleton_biUnion]
    change (Finset.Ico 1 3).image (afterPin M C.first)=_
    rw [show Finset.Ico 1 3=({1,2}:Finset ℕ) from by decide]
    simp
  have tally:=positive_count M hb S A
  rw [single,Finset.sum_singleton] at tally
  change (loadedPins M w).card+(1+1)=16 at tally
  refine ⟨(unforced_exact M S A).trans inner,by omega,?_⟩
  intro t t1 t2
  exact (Finset.mem_filter.mp (A.outside t (by rw [inner];simp [t1,t2]))).2

private theorem pull_receiver {n : ℕ} {G H : RadialStrictVoronoiCover n radius} (eq : G=H)
    (f : G.Face) (v : Fin H.m) (inc : v∈(eq ▸ f : H.Face).val)
    (inner : ∀ i : Fin H.B,v≠H.boundary.owner i) :
    ∃ u : Fin G.m,(eq ▸ u : Fin H.m)=v ∧ u∈f.val ∧ ∀ i : Fin G.B,u≠G.boundary.owner i := by
  subst H
  exact ⟨v,rfl,inc,inner⟩

def MountedFour {w : Leg (Classification.MinimumStress.original M).val→ℝ} (C : MinimumCell M w)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full) : Prop :=
  ∃ j, ∃ ear, ∃ kernel, ∃ receiver : Fin (((Classification.MinimumStress.original M).val).m),LongCells.Double.FourEar.Realization M C j ear kernel ∧ FourAnchors M C ∧ OneEar.FourChart.OrdinaryRods M ∧
      (M.trace_initial ▸ receiver : Fin M.diagram.m)=P.vertex Z.root ∧
      (∀ (hb : (((Classification.MinimumStress.original M).val).B)=16) (rev : Bool),OneEar.FourChart.Ready M hb C ear kernel receiver rev ∧ OneEar.TriplePrice.MeasuredExit M hb C ear kernel rev) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z=(M.trace_initial ▸ (((Classification.MinimumStress.original M).val).boundary.next) C.first) ∧
      Classification.BoundaryFacePrices.face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z)=(M.trace_initial ▸ ear) ∧
      Classification.EighteenFan.OuterPairs.atom M P T.full Z.root Z.seam=(M.trace_initial ▸ kernel) ∧
      OneEar.Walk.UnitRootRods M kernel

/-- The four-rod branch feeds the same uniquely indexed cut face and
fourteen ordinary SOO ports used by the one-ear price source. -/
theorem four_source (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (C : MinimumCell M w) (h : C.band=.four)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) :
    ∃ Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full,MountedFour M C P T Z := by
  have one:=four_ear M hm hb S C h
  obtain ⟨Z⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.physical M P T.full hm.le hb one
  obtain ⟨j,e,f,R⟩:=LongCells.Double.FourEar.actual M hb hm.le S C h
  have names:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.root_faces M P T.full hb one.le Z (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.transport_faces M.trace_initial R.faces)
  have labels:=(Classification.EighteenFan.OuterPairs.atom_incidence M P T.full Z.root Z.seam).1
  have inc : P.vertex Z.root∈(M.trace_initial ▸ f : M.diagram.Face).val := by
    rw [←names.2.2,labels]
    exact Finset.mem_insert_self _ _
  have inside:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem Z.root)).1
  obtain ⟨u,same,present,inner⟩:=pull_receiver M.trace_initial f (P.vertex Z.root) inc
    (fun i h=>mem_interiorSites.mp inside (h.symm ▸ M.diagram.boundary.owner_boundary i))
  have anchors:=four_anchors M hm hb S A C R.single
  exact ⟨Z,j,e,f,u,R,anchors,OneEar.FourChart.ordinary_rods M (M.trace_initial.symm ▸ hb) S A R anchors.loose,same,
    (fun sz rev=>by
      let chart:=OneEar.FourChart.install M hm hb sz S R u present inner anchors.tight rev
      exact ⟨chart,OneEar.TriplePrice.mounted M sz rev chart⟩),names.1,names.2.1,names.2.2,OneEar.Walk.unit_root M R⟩

private theorem six_rim (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (C : MinimumCell M w) (h : C.band=.six)
    (two : C.inside=2) : ears M.diagram=0 ∧ (shellSites M.diagram.center).card=11 := by
  have plain:=LongCells.SixPlain.no_outer M hm hb S A C h two
  have none : layer (Classification.MinimumStress.original M).val (Q (Classification.MinimumStress.original M).val) 0=∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun f hf=>plain f ((pure_iff (Classification.MinimumStress.original M).val f).mpr hf))
  obtain ⟨R,eleven,_⟩:=only_five M hm hb S A C h two
  have exactSize : (shellSites (((Classification.MinimumStress.original M).val).center)).card=11 := by
    rw [←R.rim.shell_image,Finset.card_image_of_injective _ R.rim.shell.injective,
      Finset.card_univ,Fintype.card_fin,eleven]
  have eq : ears (Classification.MinimumStress.original M).val=0 := by rw [ears,none,Finset.card_empty]
  rw [show (Classification.MinimumStress.original M).val=M.diagram from M.trace_initial] at eq exactSize
  exact ⟨eq,exactSize⟩

/-- The canonical forward/reverse split covers all twelve physically
permitted positions of a nonroot triple, using the same seven faces. -/
theorem four_no_triple (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ} {C : MinimumCell M w}
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full) (physical : MountedFour M C P T Z) : ¬DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Triple M P T.full Z := by
  obtain ⟨_,e,f,_,_,_,rods,_,chart,start,ear,kernel,_⟩:=physical
  rintro ⟨slot,n,_,root,patch,signed⟩
  obtain ⟨k,lo,hi,initial,_⟩:=root
  have sz : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  by_cases forward : k≤9
  · exact DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.forward_impossible M P T.full Z sz rods (chart sz false).2 start ear kernel
      patch signed k lo forward initial
  · exact DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.reverse_impossible M P T.full Z sz rods (chart sz true).2 start ear kernel
      patch signed k (by omega) hi initial

theorem four_registered (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (C : MinimumCell M w) (h : C.band=.four)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) :
    ∃ Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full,MountedFour M C P T Z ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Triple M P T.full Z ∧ DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Subscribed M P T Z := by
  obtain ⟨Z,actual⟩:=four_source M hm hb S A C h P T
  have no:=four_no_triple M hb P T Z actual
  exact ⟨Z,actual,no,(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.physical M P T Z hm.le hb (four_ear M hm hb S C h)).resolve_left no⟩

/-- A one-ear competitor on this minimum trace forces a four-rod cell at
the original seam. The fully tight single-ear branch is excluded. -/
def OneEar (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full) (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop :=
    ∃ C : MinimumCell M w,C.band=.four ∧ MountedFour M C P T Z ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.Triple M P T.full Z ∧ DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Subscribed M P T Z

theorem one_ear (hm : M.diagram.m=30) (hb : M.diagram.B=16) (one : ears M.diagram=1) :
    ∃ (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full), ∃ w,
      DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Anchors M w ∧ OneEar M P T Z w ∧
      DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Subscribed M P T Z ∧ (∀ tight,Nonempty (OneEar.Walk.Reading M P T Z tight)) ∧
      OneEar.Walk.Paid M P T.full Z (M.trace_initial.symm ▸ hb) ∧ OneEar.Walk.Positions M P T.full Z ∧
      (∀ gauge : OneEar.Walk.Reading M P T Z true,OneEar.Whole.Exit M P T Z gauge) := by
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  obtain ⟨w,S,A⟩:=minimum_anchors M hb (M.same_count.symm.le.trans hm.le)
  by_cases empty : originalRuns M w=∅
  · obtain ⟨Z⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.physical M P T.full hm.le hb one
    have no:=OneEar.TightTriple.tight_no_triple M P T.full Z hm hb S A empty one.le
    have paid:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.physical M P T Z hm.le hb one).resolve_left no
    exact (OneEar.Strip.no_tight_ear M P T Z hm hb one.le S A empty paid).elim
  · obtain ⟨d,hd⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨G,_,_⟩:=(Finset.mem_filter.mp hd).2
    obtain ⟨C,_,_⟩:=extract_cell M hb S G
    rcases minimum_price M hb S C with ⟨four,_,_⟩|⟨six,k,_⟩|⟨six,k,_⟩|⟨eight,_,_⟩|⟨eight,_,_⟩
    · obtain ⟨Z,actual,no,paid⟩:=four_registered M hm hb S A C four P T
      have rods : OneEar.FourChart.OrdinaryRods M := by
        obtain ⟨_,_,_,_,_,_,ordinary,_⟩:=actual
        exact ordinary
      exact ⟨P,T,Z,w,S,A,⟨C,four,actual,no,paid⟩,paid,OneEar.Walk.reading M P T Z paid,
        OneEar.Walk.pay M P T.full Z hm (M.trace_initial.symm ▸ hb) one.le rods,OneEar.Walk.positions M P T.full Z hb one.le,
      OneEar.Whole.original M P T Z one.le⟩
    · exact (LongCells.SixOne.impossible M hb hm.le S C six k).elim
    · have zero:=(six_rim M hm hb S A C six k).1
      omega
    · exact (LongCells.Eight.Strip.impossible M hm hb S C eight).elim
    · exact (LongCells.Eight.Strip.impossible M hm hb S C eight).elim

/-- An original sixteen-owner annulus cannot have exactly one ear. The
four-rod alternative uses the true root-edge reflections of its own cut. -/
theorem no_one_ear (hm : M.diagram.m=30) (hb : M.diagram.B=16) : ears M.diagram≠1 := by
  intro one
  obtain ⟨P,T,Z,w,S,A,⟨C,_,actual,_,_⟩,_,read,paid,_,_⟩:=one_ear M hm hb one
  obtain ⟨j,e,f,recv,_,_,_,site,chart,start,ear,kernel,unit⟩:=actual
  let hg : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hb
  obtain ⟨gauge⟩:=read false
  have label : DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.originalFace M (Classification.EighteenFan.OuterPairs.atom M P T.full Z.root Z.seam)=f := by
    have cancel {n : ℕ} {H J : RadialStrictVoronoiCover n radius} (h : H=J) (v : H.Face) :
        (h.symm ▸ (h ▸ v : J.Face) : H.Face)=v:=by subst J;rfl
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.originalFace,kernel];exact cancel M.trace_initial f
  apply OneEar.Four.impossible M P T Z hm hb hg one.le paid (label.symm ▸ unit) gauge
  intro u low interior
  exact OneEar.Four.originalBase M P T Z hg gauge.reflected u low interior (chart hg gauge.reflected).1 site start ear kernel

theorem zero_ears (hm : M.diagram.m=30) (hb : M.diagram.B=16) : ears M.diagram=0 := by
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hm hb
  have small:=T.ears_le_one
  have cut:=no_one_ear M hm hb
  omega

/-- Every remaining long run is the six-rod row on an eleven-shell annulus,
with the original degree-three receiving fan. -/
theorem run_shape (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) {d} (mem : d∈originalRuns M w) :
    d.2.val=2 ∧ ears M.diagram=0 ∧ (shellSites M.diagram.center).card=11 ∧
      ∀ (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center),
        DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P full ∧ ¬DiskCovering.N30.Lower.B17.Base16.B16.SixWord.LowStars M.diagram := by
  obtain ⟨G,_,gs⟩:=(Finset.mem_filter.mp mem).2
  obtain ⟨C,_,cs⟩:=extract_cell M hb S G
  have cum : C.inside=d.2.val := cs.trans gs
  have paid:=minimum_price M hb S C
  rcases paid with ⟨four,one,_⟩|⟨six,one,_⟩|⟨six,two,_⟩|⟨eight,_,_⟩|⟨eight,_,_⟩
  · exact (no_one_ear M hm hb (four_ear M hm hb S C four)).elim
  · exact (LongCells.SixOne.impossible M hb hm.le S C six one).elim
  · obtain ⟨zero,eleven⟩:=six_rim M hm hb S A C six two
    exact ⟨cum.symm.trans two,zero,eleven,fun P full=>
      DiskCovering.N30.Lower.B17.Base16.B16.SixWord.possible_of_six M P full hm hb zero S A C six two⟩
  · exact (LongCells.Eight.Strip.impossible M hm hb S C eight).elim
  · exact (LongCells.Eight.Strip.impossible M hm hb S C eight).elim

private theorem shell_size (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=interiorSites M.diagram.center) :
    P.size=(shellSites M.diagram.center).card := by
  rw [P.size_eq_shell_card,full]
  congr 1
  exact Finset.inter_eq_right.mpr (fun _ h=>(Finset.mem_filter.mp h).1)

theorem tight (hm : M.diagram.m=30) (hb : M.diagram.B=16) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
    (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=interiorSites M.diagram.center) (_zero : ears M.diagram=0)
    (other : P.size≠11 ∨ ¬ DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P full ∨ DiskCovering.N30.Lower.B17.Base16.B16.SixWord.LowStars M.diagram) : originalRuns M w=∅ ∧ (loadedPins M w).card=16 := by
  have empty : originalRuns M w=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨_,_,eleven,physical⟩:=run_shape M hm hb S A hd
    obtain ⟨word,stars⟩:=physical P full
    rcases other with size|miss|low
    · exact size ((shell_size M P full).trans eleven)
    · exact miss word
    · exact stars low
  refine ⟨empty,?_⟩
  simpa only [empty,Finset.sum_empty,add_zero] using positive_count M hb S A

/-- Outside the five exceptional eleven-shell readings, or in the
presence of a deep four-star or two deep five-stars, all sixteen switches are loaded on the actual minimizing trace. Every matched,
physically paid Schur row therefore excludes the measured receiver word,
with either orientation and any original shell chosen as the start. -/
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (zero : ears M.diagram=0) (different : P.size≠11 ∨ ¬ DiskCovering.N30.Lower.B17.Base16.B16.SixWord.Possible M P T.full ∨ DiskCovering.N30.Lower.B17.Base16.B16.SixWord.LowStars M.diagram) :
    (∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Anchors M w ∧ originalRuns M w=∅ ∧ (loadedPins M w).card=16) ∧
    ∀ (a : Fin P.size) (mirror : Bool) d,PhysicalCredit M d →
      let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
      (P.size,Nat.ofDigits 4 (if mirror then v else v.reverse),d)∉DiskCovering.N30.Lower.B16.Individual.originalHeaders := by
  obtain ⟨w,S,A⟩:=minimum_anchors M hb (by rw [←M.same_count,hm])
  obtain ⟨empty,loaded⟩:=tight M hm hb S A P T.full zero different
  exact ⟨⟨w,S,A,empty,loaded⟩,fun a b _ available=>
    physical_dihedral M hm.le hb P T.full zero a b S A empty available⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TightMothers
end
