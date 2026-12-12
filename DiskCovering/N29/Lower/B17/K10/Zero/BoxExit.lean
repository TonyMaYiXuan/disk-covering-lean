module

public import DiskCovering.N29.Lower.B17.K10.Zero.BoxPrice
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurCertified
public import DiskCovering.N29.Lower.B17.K10.PairedCertified
public import DiskCovering.N29.Lower.B17.K10.WholeCertified
public import DiskCovering.N29.Lower.B17.K10.OrderedResponseCertified
public import DiskCovering.N29.Lower.B17.K10.OrderedTreeCertified
meta import DiskCovering.N29.Lower.B17.K10.Zero.BoxPrice
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurCertified
meta import DiskCovering.N29.Lower.B17.K10.PairedCertified
meta import DiskCovering.N29.Lower.B17.K10.WholeCertified
meta import DiskCovering.N29.Lower.B17.K10.OrderedTreeCertified

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
def rootShape : Fin 471:=68
def reference : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Row:=⟨⟨#v[0,2,2,4,6,7,9,11,14,15,17],#v[0,3,4,5,6,8,10,13,14,17,17]⟩,[40512,42181,41045,42379,95115,59376,56802,56901,58960,80883,48751,61930,83270,56594,70365,82523,45042,46093,92930,81367,55288,56190,81765,70328,68959,73978,70558,122757,58112,40682,64084,42797,43380,73181,18387,3255,8854,3535,3610,290,6774,6622,4205,25929,19253,30943,8537,9657,3846,36447,31262,12506,28510,27496,370,38175,68336,68989,5860,4255,302,5181,29916,31548,5245,2960,4758,26828,3728,25640,95593,96909,51359,17178,17759,3254,133769,147713,99965,9298,10122,11821,47513,84443,90230,21506,20939,14599,36570,34429,13736,32056,31027,13184,9598,13201,11962,17578,13384,13114,64316,51364,27554,123579,36332,105563,253,6618,6804,1463,9614,10061,781,7830,7449,101907,73374,66173,42652,31824,38236,729,7433,7284,107543,72511,83279,778,6990,7198,63877,52174,54849,2141,10370,10459,2801,12046,12483,32651,31511,19431,112127,79432,64202,1048,6978,7193,1178,6777,6721],100000,259,[1231,229,-6716,10777,1083,-522,-1202,-440,5455,-8101,6181,4971,7454,-11898,-1088,5960,2919],false⟩
def originalLegIds : List Nat:=[137,145,825,833,1513,1521,2201,2209,2889,2897,3577,3585,4265,4273,4953,4961,5641,5649,6329,6337,7017,7025,7705,7713,8393,8401,9081,9089,9769,9777,10457,10465,11145,11017,43113,43121,42858,43801,43809,43683,44489,44497,44234,45177,45185,45065,45865,45873,45618,46553,46561,46314,47241,47249,47155,47929,47937,47849,48617,48625,48547,49305,49233,49097,49913,49921,49929,50593,50609,50617,51273,51297,51353,51953,52017,52025,52633,52697,52713,53337,53345,53393,54025,54033,54073,54713,54721,54761,55393,55433,55441,56081,56089,56121,56769,56777,56801,57457,57473,57481,31553,31417,31425,32233,32105,32113,32923,32793,32801,33834,33481,33489,34522,34169,34177,34977,34857,34865,35665,35545,35553,36578,36233,36241,37033,36921,36929,37946,37609,37617,38401,38297,38305,39314,38985,38993,39994,39673,39681,40449,40361,40369,41137,41049,41057,42050,41737,41745,42730,42425,42297]
def paidCount : Nat:=7
def insideWord : List Int:=[0,2,2,4,6,8,9,12,14,16,17]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (original word)
open Geometry.Basic (length vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open scoped Classical BigOperators Fin.NatCast
noncomputable section

def digits (code : Nat) := (List.finRange 11).map fun k=>((∑ j∈Finset.range k.val,digit code (j:Central.Classification.SeventeenCentral.Annular.ShellSlot)):Int)
def contains (w : Window) (s : List Int) := (List.finRange 11).all (fun j=>decide (w.lo.get j≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read s j.val ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read s j.val≤w.hi.get j))

theorem input : (rods rootShape reference.box).map identifier=originalLegIds ∧ originalLegIds.length=151 ∧
    (atShape rootShape).any (fun s=>decide (s.family=0 ∧ s.unit=0))=true ∧
    ((exterior 0).filter (fun code=>contains reference.box (digits code))).card=paidCount ∧ 0<paidCount ∧
    contains reference.box insideWord=true ∧ ((exterior 0).filter (fun code=>digits code=insideWord)).Nonempty := by native_decide

/-- The selected published no-ear row runs the same positive checker used for arbitrary no-ear box rows. -/
theorem first_price : valid rootShape reference=true := by native_decide

theorem window_of_hit (w : Window) (s : List Int) (m : contains w s=true) : inside w s :=
  fun k=>of_decide_eq_true (List.all_eq_true.mp m k (List.mem_finRange k))

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {v : Fin m→Point} {marks : Fin m→Rim} {H : PhysicalDiagram v marks r} {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover}
variable {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C)}
theorem first_out (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (empty : origins D hb=∅) (L : CappedMinimum 29 m r v) (cap : r≤(Root.cap:ℝ))
    (key : C.key=rootShape) : contains reference.box (cuts C.cumulative C.pose)=false ∧ cuts C.cumulative C.pose≠insideWord ∧
      ((exterior 0).filter (fun code=>contains reference.box (digits code))).card=paidCount ∧ 0<paidCount := by
  have out : contains reference.box (cuts C.cumulative C.pose)=false:=by
    cases h : contains reference.box (cuts C.cumulative C.pose) with
    | false=>rfl
    | true=>exact False.elim (excludes P empty L cap reference (by rw [key];exact first_price) (window_of_hit _ _ h))
  refine ⟨out,?_,input.2.2.2.1,input.2.2.2.2.1⟩
  intro eq;rw [eq,input.2.2.2.2.2.1] at out;contradiction

/-- The annular walk, its start, the real face set and all original sites survive
any relabelling of the central template that «matches» the very same twelve faces. -/
theorem rechart (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (L : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (q : Central.Classification.SeventeenCentral.Catalog.Pose) («matches» : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key q) :
    ∃ C' : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover,C'.key=C.key ∧ C'.pose=q ∧
      cuts C'.cumulative C'.pose=cuts C.cumulative q := by
  let faces:=Central.Classification.SeventeenCentral.Network.faces C.ears C.labels C.size C.key q
  have original : Finset.univ.image faces=D.labels.1:=by
    calc Finset.univ.image faces=Finset.univ.image (Central.Classification.SeventeenCentral.Network.faces C.ears C.labels C.size C.key C.pose):=by
           simp only [faces,Central.Classification.SeventeenCentral.Network.faces,Central.Classification.SeventeenCentral.Network.selected,Central.Classification.SeventeenCentral.Network.central_image C.labels C.key q «matches»,
             Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees]
         _=D.labels.1:=C.coverFaces
  have sameCount : (Finset.univ.image faces).card=(Finset.univ : Finset (Fin 39)).card:=by
    rw [original,←C.coverFaces,Finset.card_image_of_injective _ C.distinct]
  have inj : Function.Injective faces:=fun i j hit=>Finset.card_image_iff.mp sameCount
    (Finset.mem_univ i) (Finset.mem_univ j) hit
  have real (j : Fin 39) : faces j∈D.labels.1:=original ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨N⟩:=Central.Classification.SeventeenCentral.Network.actual D L C.labels hn faces real
  have eq:=Central.Classification.SeventeenCentral.Annular.mapped C.patch C.size C.labels C.ears C.frame C.bound C.key q
  let base : Central.Classification.SeventeenCentral.Annular.Chart D Q hb cover:=
    { C.toTour.toChart with
      pose:=q, rods:=N, agrees:=«matches», realized:=Central.Classification.SeventeenCentral.Catalog.actual C.labels cover C.key q «matches»,
      coverFaces:=original, distinct:=inj, rodCount:=Central.Classification.SeventeenCentral.Network.count N.ports,
      counted:=Central.Classification.SeventeenCentral.Annular.even C.patch C.size C.labels C.ears C.frame C.bound C.key q full original inj,
      row_real:=eq, exact_rods:=Central.Classification.SeventeenCentral.Network.by_sites N _ eq }
  let tour : Central.Classification.SeventeenCentral.Annular.Tour D Q hb cover:=⟨base,C.path,C.once⟩
  let C' : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover:=
    ⟨tour,C.cumulative,C.endpoints,C.differences,C.segments,C.same_fan,C.same_port,C.real_counts⟩
  exact ⟨C',rfl,rfl,rfl⟩

def orbitWord (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (q : Central.Classification.SeventeenCentral.Catalog.Pose) : Central.Classification.SeventeenCentral.SourceRods.Word:=
  ⟨C.key,false,0,(cuts C.cumulative q).toArray⟩

def SurvivesOrbit (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (q : Central.Classification.SeventeenCentral.Catalog.Pose) : Prop:=
  (∀ item∈Schur.bank,∀ cs,Schur.rows item.1=some cs → ∀ c∈cs,
    C.key=c.key → ¬inside c.data.box (cuts C.cumulative q)) ∧
  (∀ packet∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.bank,∀ word∈packet.words,orbitWord C q≠word.1) ∧
  (∀ b∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree.sheets,∀ c,b.entry=some c → orbitWord C q≠c.word) ∧
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate C.key 0 (cuts C.cumulative q)=false ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.result (orbitWord C q)=false ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named (orbitWord C q)=false

theorem all_poses (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (L : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ))
    (zero : origins D hb=∅) (q : Central.Classification.SeventeenCentral.Catalog.Pose) («matches» : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key q) :
    SurvivesOrbit C q := by
  obtain ⟨V,key,pose,cum⟩:=rechart C L hn full q «matches»
  let b:=backwards V.cumulative.flip V.pose
  obtain ⟨H,_,_,A,_,⟨Z⟩⟩:=zero_network V zero L cap
  have minimum : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by
    cases eq:b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  have word : sheet V=orbitWord C q:=by simp only [sheet,orbitWord,key,cum]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro item h cs rd c mem matchKey
    rw [←cum];exact Schur.exclude Z zero minimum cap c
      (Schur.member_checked (Schur.bank_checked item h) rd mem) (key.trans matchKey)
  · rw [←word];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.unmatched Z minimum cap
  · intro batch _ c rd;rw [←word];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree.rejected Z minimum.covering.1 cap batch c rd
  · rw [←key,←cum];exact DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.survives Z zero cap
  · rw [←word];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_cycle Z.winds minimum.covering.1 cap Z.bounds
  · rw [←word];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_named Z.winds minimum.covering.1 cap Z.bounds

/-- The executable stabilizer acts on the actual shell-to-owner multiplicities,
including the reverse angular order and a possible swap of the two deep labels. -/
theorem from_group (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (L : CappedMinimum 29 n r d)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (cap : r≤(Root.cap:ℝ))
    (zero : origins D hb=∅) (h : Central.Classification.SeventeenCentral.Catalog.Pose) (member : h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group C.key) :
    let q:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h
    (∀ j,width C.cumulative q j=width C.cumulative C.pose (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j)) ∧ SurvivesOrbit C q := by
  let q:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h
  have indices : ∀ (a : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool) (p h : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot),
      ordered a b (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose p h) j=ordered a b p (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j):=by native_decide
  have maps : Central.Classification.SeventeenCentral.Catalog.embedding q=(Central.Classification.SeventeenCentral.Catalog.embedding h).trans (Central.Classification.SeventeenCentral.Catalog.embedding C.pose) := by
    apply Function.Embedding.ext
    intro i
    exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.composition.1 C.pose h i
  have fixed : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h=Central.Classification.SeventeenCentral.Catalog.unpack (Central.Classification.SeventeenCentral.Network.wordAt C.key):=
    of_decide_eq_true (List.mem_filter.mp member).2
  have move : Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) q=
      (Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) h).image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding C.pose)):=by
    simp only [Central.Classification.SeventeenCentral.Catalog.moved, Finset.image_image, maps]
    apply Finset.image_congr
    intro f _
    rw [Function.comp_apply, Finset.map_map]
  have agrees : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key q:=by
    change Central.Classification.SeventeenCentral.Catalog.moved (Central.Classification.SeventeenCentral.Network.wordAt C.key) q=C.labels.faces
    rw [move,fixed];exact C.agrees
  exact ⟨fun j=>congrArg (Central.Classification.SeventeenCentral.Annular.run C.cumulative) (indices _ _ _ h j),all_poses C L hn full cap zero q agrees⟩

structure Original (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends toEightFiltered : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.Filtered D Q hb cover where
  certificates : (origins D hb).card=0 →
    let C:=toEightFiltered.toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    let b:=backwards C.cumulative.flip C.pose
    ∃ H : PhysicalDiagram (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.marks b mark) r,H.labels.1=D.labels.1 ∧ H.labels.2=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2 ∧
      ∃ A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (sheet C),A.label=index C ∧ Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) ∧
        (∀ rec : Row,valid C.key rec=true → ¬inside rec.box (cuts C.cumulative C.pose)) ∧
        (C.key=rootShape → contains reference.box (cuts C.cumulative C.pose)=false ∧ cuts C.cumulative C.pose≠insideWord ∧
          ((exterior 0).filter (fun code=>contains reference.box (digits code))).card=paidCount ∧ 0<paidCount) ∧
        (∀ item∈Schur.bank, ∀ cs, Schur.rows item.1=some cs → ∀ c∈cs,
          C.key=c.key → ¬inside c.data.box (cuts C.cumulative C.pose)) ∧
        (∀ packet∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.bank, ∀ word∈packet.words, sheet C≠word.1) ∧
        (∀ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A, ∀ item∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.bank, ∀ cs, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.rows item.1=some cs →
          ∀ c∈cs, (cuts C.cumulative C.pose).toArray=c.cuts →
          2*(c.allowance:ℝ)*r^2 < DiskCovering.Energy.Schur.Exact.HermitianSchur.eval (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.coord Z.points) c.supports) ∧
        (∀ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A, ∀ c∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.bank, sheet C=c.word →
          DiskCovering.N29.Lower.B17.B17Unit22.energy Z.points c.response≤(DiskCovering.N29.Lower.B17.B17Unit22.pathCharge c.actual:ℝ)*r^2) ∧
        (∀ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A, ∀ i : Fin 17, ∀ k j : Nat,j<6557 →
          let w:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.catalogue j
          let t:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.forward Z.gaps k i
          ((w.lo.t:ℝ)≤t ∧ t≤(w.hi.t:ℝ)) → (w.intercept:ℝ)+(w.site.slope.lo:ℝ)*t≤
            length (vsub (Z.points i.val) (Z.points (i+(k:Fin 17)).val))^2) ∧
        (∀ Z : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A, ∀ batch∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.batches,∀ cell∈batch.rows,
          ∀ net,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.networks[cell.net]?=some net → sheet C=net.word →
            ¬DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.Physical Z.gaps cell) ∧
        ∀ b∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree.sheets, ∀ c, b.entry=some c → sheet C≠c.word

  stabilizer : (origins D hb).card=0 → n=29 → Q=Finset.univ\positiveOwners d →
    let C:=toEightFiltered.toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    (∀ q : Central.Classification.SeventeenCentral.Catalog.Pose,Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key q → SurvivesOrbit C q) ∧
      ∀ h∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.group key,let q:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.compose C.pose h
        (∀ j,width C.cumulative q j=width C.cumulative C.pose (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act h j)) ∧ SurvivesOrbit C q

theorem original_boxes (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Eight.Filtered D Q hb cover)) :
    Nonempty (Original D Q hb cover) := by
  obtain ⟨P⟩:=stock
  refine ⟨⟨P,?_,?_⟩⟩
  swap
  · intro none hn full
    have empty:=Finset.card_eq_zero.mp none
    exact ⟨all_poses _ L hn full cap empty,from_group _ L hn full cap empty⟩
  intro none
  let C:=P.toObserved.toPricedWindows.toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
  let b:=backwards C.cumulative.flip C.pose
  obtain ⟨H,faces,edges,A,ids,⟨Z⟩,_,_,_⟩:=P.no_charge none
  have L' : CappedMinimum 29 n r (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  have empty:=Finset.card_eq_zero.mp none
  refine ⟨H,faces,edges,A,ids,⟨Z⟩,excludes Z empty L' cap,first_out Z empty L' cap,?_,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Paired.unmatched Z L' cap,?_,fun P=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.available P L'.covering.1,fun P i k j mem=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.catalogue_physical P.winds i k j mem,
    fun P batch _ cell h=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Leaf.rejected P L'.covering.1 cap batch cell h,
    fun b _ c h=>DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Ordered.Tree.rejected Z L'.covering.1 cap b c h⟩
  · intro item hit cs read c mem key
    exact Schur.exclude Z empty L' cap c (Schur.member_checked (Schur.bank_checked item hit) read mem) key
  · intro P item hit cs read c mem eq
    apply DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.physical P L' cap c
      (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.member_checked (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.bank_checked hit) read mem)
    simp only [sheet,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Whole.word,eq]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prices
