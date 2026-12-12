module

public import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry219
public import DiskCovering.N30.Lower.B17.Base16.Geometry224
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => LongCells.SixPlain.Strips.Whole.points M R K hb

/-- A two-face fan whose intermediate vertex is the marked rim site has
two certified original witnesses in their exact chord-chart order. -/
theorem chord_faces {j : ℕ} (hk : R.K = 11) (hj : j < 11)
    (s : Fin R.K) (atS : LongCells.SixPlain.Strips.Whole.index R rev j = s) (t : Fan R s) (size : t.length = 3)
    (chord : readSite t rev ⟨1,by omega⟩ = R.shell R.mark) :
    ∃ e₀ e₁ : (((Classification.MinimumStress.original M).val).Face), e₀ ∉ collarSet R ∧ e₁ ∉ collarSet R ∧
      LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Chord.firstFace j) e₀ ∧
      LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Chord.lastFace j) e₁ := by
  let i₀ : Fin (t.length-1) := ⟨0,by omega⟩
  let i₁ : Fin (t.length-1) := ⟨1,by omega⟩
  have ⟨start,finish⟩ := read_endpoints t rev hj hk atS
  have endAt : (⟨2,by omega⟩ : Fin t.length) = ⟨t.length-1,by omega⟩ := Fin.ext (by simp [size])
  have left := read_marks M R s t rev i₀
  have right := read_marks M R s t rev i₁
  change Mark (Classification.MinimumStress.original M).val rev _ (readSite t rev ⟨0,_⟩) (R.shell s) (readSite t rev ⟨1,_⟩) at left
  change Mark (Classification.MinimumStress.original M).val rev _ (readSite t rev ⟨1,_⟩) (R.shell s) (readSite t rev ⟨2,_⟩) at right
  rw [start,chord] at left
  rw [chord,endAt,finish] at right
  have name : V 32 = R.shell R.mark := by
    rw [show 32 = LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.mark_index]
  refine ⟨readFace t rev i₀,readFace t rev i₁,t.face_allowed _,t.face_allowed _,?_,?_⟩
  · change Mark (Classification.MinimumStress.original M).val rev _ (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j))) (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (V 32)
    simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,name,atS] using left
  · change Mark (Classification.MinimumStress.original M).val rev _ (V 32) (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j)))
    simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,name,atS] using right

include K hb in
/-- Excludes all eighteen double-face chord charts using the two true
witnesses, including the three left-root incidences at rim slot two. -/
theorem reject_chord (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (hk : R.K=11) (fill : LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u) {j : ℕ} (hj : j<11)
    (s : Fin R.K) (atS : LongCells.SixPlain.Strips.Whole.index R rev j=s) (t : Fan R s) (size : t.length=3)
    (chord : readSite t rev ⟨1,by omega⟩=R.shell R.mark)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell s)).card=5)
    (i : Fin 125) (match' : Matches (chartAt i.val) W j 5 .chordFirst) : False := by
  obtain ⟨e₀,e₁,in₀,in₁,m₀,m₁⟩ := chord_faces M R hb hk hj s atS t size chord
  obtain ⟨mw,mj,_,mk⟩ := match'
  obtain ⟨raw,bills,patch,count,realL,realR,valid,distinct⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Chord.read i mk
  rw [mw,mj] at raw bills patch count distinct
  rw [mw] at realL realR
  rw [mj] at valid
  let z (u : Site) := if u.val<70 then Z u else if u.val=70 then witness M rev e₀ else witness M rev e₁
  have collar (u : Site) (low : u.val<70) : z u=Z u := ite_eq_left low
  have shell (k : ℕ) (lim : k<11) : z (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) = placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) := by
    have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k < 70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
    rw [collar _ (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)]; exact low),
      LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb k (by omega)]
  have prev := shell (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) (Nat.mod_lt _ (by decide))
  have atJ := shell j hj
  have marked : z (node 32) = placed M rev (V 32) := shell 4 (by decide)
  have next := shell (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) (Nat.mod_lt _ (by decide))
  have cap₀ := cap_bill M m₀ prev atJ marked (show z (node 70) = witness M rev e₀ from rfl)
  have cap₁ := cap_bill M m₁ marked atJ next (show z (node 71) = witness M rev e₁ from rfl)
  have prices := rim_paid M R K hb (M.trace_initial.symm ▸ hn) hk z collar (j:=j) (d:=5)
    (LongCells.SixPlain.Strips.Eleven.Supplement.Chord.innerFaces j) e₀ (by
      intro t ht
      simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Chord.innerFaces,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl <;> simp [LongCells.SixPlain.Strips.Eleven.Supplement.Chord.firstFace,LongCells.SixPlain.Strips.Eleven.Supplement.Chord.lastFace,corners])
    (by intro t ht v hv; rw [hk]; exact List.all_eq_true.mp (List.all_eq_true.mp valid t ht) v hv)
    (by
      intro t ht
      simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Chord.innerFaces,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨e₀,in₀,m₀⟩
      · exact ⟨e₁,in₁,m₁⟩) patch count distinct (atS.symm ▸ degree) (Or.inr rfl)
  apply impossible M R K hb hn hB S A two fill loads i z mw collar
  intro b mem
  rcases List.mem_append.mp mem with rod | area
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp rod
    rw [raw] at seen
    rcases List.mem_append.mp seen with old | extra
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar false realL
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar true realR
    rcases List.mem_append.mp extra with legs₀ | rest
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp legs₀
      simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      change valuation z (formRod (leg (node 70) (node v))) ≤ 8*(optimalRadius M.count)^2
      rw [distance]
      push_cast
      linarith only [cap₀.rods v hit]
    rcases List.mem_append.mp rest with legs₁ | side
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp legs₁
      simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      change valuation z (formRod (leg (node 71) (node v))) ≤ 8*(optimalRadius M.count)^2
      rw [distance]
      push_cast
      linarith only [cap₁.rods v hit]
    by_cases near : j=2
    · subst j
      rw [near] at m₁ atJ next side
      rw [ite_eq_left (rfl : (2:ℕ)=2),List.mem_singleton] at side
      subst r
      obtain ⟨center,extra,_⟩ := LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
      have back := LongCells.SixPlain.Strips.Windows.rotate_mark M (LongCells.SixPlain.Strips.Windows.rotate_mark M m₁)
      change Mark (Classification.MinimumStress.original M).val rev e₁ (V 35) (V 32) (V 42) at back
      rw [extra,center] at back
      have paid : OriginalRod M z rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod 42 32 35 33) :=
        .opposite 42 32 35 33 K.left (mark_directions M K.left.mark).1 back atJ
          (marked.trans (congrArg (placed M rev) center)) (next.trans (congrArg (placed M rev) extra))
          ((collar _ (by decide)).trans rfl)
      exact paid.paid
    · rw [ite_eq_right near] at side
      exact (List.not_mem_nil side).elim
  · obtain ⟨q,seen,rfl⟩ := List.mem_map.mp area
    rw [bills] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact prices.1
    · exact prices.2

/-- At any nonadjacent unmarked shell of degree five, a true two-face fan
cannot pass through the marked site. The price row is selected from the word. -/
theorem no_double_chord (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) {j : ℕ} (hj : j < 11)
    (away : j≠3 ∧ j≠4 ∧ j≠5) (s : Fin H.rim.K) (atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j = s)
    (t : Fan H.rim s) (size : t.length=3) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5) :
    readSite t rev ⟨1,by omega⟩ ≠ H.rim.shell H.rim.mark := by
  have b : (((Classification.MinimumStress.original M).val).B) = 16 := M.trace_initial.symm ▸ hB
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim b s
  rw [← face_count H.rim s t,size,degree] at count
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq H.rim rev (by omega : j<H.rim.K)
  rw [atS] at digit
  have one : (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[j]! = 1 := by omega
  have permitted : Kind.chordFirst ∈ shellKinds (LongCells.SixPlain.Strips.Whole.digits H.rim rev) j 5 := by
    simp [shellKinds,one,away.1,away.2.1,away.2.2]
  obtain defer | ⟨i,found⟩ := shell_row word hj (Or.inr rfl) permitted
  · cases defer.2.1
  obtain ⟨K,_⟩ := H.roots rev
  intro hit
  exact reject_chord M H.rim K b hn hB S A two hk H.filling H.legs hj s atS t size hit degree i found

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open B15.PositiveCells.ShellFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section

private theorem val_neg_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (-1 : Fin m).val = m - 1 := by
  rw [Fin.val_neg, ite_eq_right (Fin.ne_of_val_ne (by show 1 % m ≠ 0 % m; rw [Nat.mod_eq_of_lt hm, Nat.zero_mod]; omega))]
  show m - 1 % m = m - 1
  rw [Nat.mod_eq_of_lt hm]

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m : ℕ} [NeZero m] (hk : P.size=m)

structure Cap (i:Fin m) where
  a : Fin M.diagram.B
  k : ℕ
  C : Cut D a (path D a k)
  widths : 0<k ∧ k≤5
  receivers : k=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk i 4
  first : C.p=vertex M P hk i 0
  last : C.s=vertex M P hk i 3
  inside : insideSites D C={vertex M P hk i 1,vertex M P hk i 2}
  leftOwner : M.diagram.boundary.owner a=P.support ((i+(-1)).cast hk.symm)
  rightOwner : M.diagram.boundary.owner (path D a k)=P.support ((i+3).cast hk.symm)
  core : ∀ f : M.diagram.Face,C.p∈f.val → C.s∈f.val → f.val⊆M.diagram.interiorSites
  leftFlank : M.diagram.Face
  rightFlank : M.diagram.Face
  leftNames : leftFlank.val={M.diagram.boundary.owner a,vertex M P hk i (-1),C.p}
  rightNames : rightFlank.val={M.diagram.boundary.owner (path D a k),C.s,vertex M P hk i 4}
  outsideLeft : leftFlank∉capFaces D C
  outsideRight : rightFlank∉capFaces D C
  different : leftFlank≠rightFlank

/-- Taking the first owner of the first receiver and the last owner of the
fourth includes both endpoint runs and exposes a genuine SSO at each leg. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:Fin m) (chord:DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk i) :
    Nonempty (Cap M P T hk i) := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let q:=fun d : Fin m=>(i+d).cast hk.symm
  let v:=vertex M P hk i
  let count:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full
  let first:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P
  have turn (j : Fin P.size) : path D (first j) (count j)=index M P j := by
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P T.full T.ears_le_one j (width M P T.full j) le_rfl
    dsimp only [first,count,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps]
    simpa only [last_serial] using h.symm
  have next (j : Fin P.size) : first (finRotate P.size j)=index M P j := by
    dsimp only [first,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,previous]
    rw [Equiv.symm_apply_apply]
  have step (d : Fin m) : finRotate P.size (q d)=q (d+1) := by
    apply Fin.ext
    dsimp only [q]
    rw [←add_assoc]
    rcases sz with rfl|rfl|rfl <;> simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have step01 : finRotate P.size (q 0)=q 1 := (step 0).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (0 % m + 1 % m) % m = 1 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have step12 : finRotate P.size (q 1)=q 2 := (step 1).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (1 % m + 1 % m) % m = 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have step23 : finRotate P.size (q 2)=q 3 := (step 2).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (2 % m + 1 % m) % m = 3 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have minus : finRotate P.size (q (-1))=q 0:=by simpa only [neg_add_cancel] using step (-1)
  have step34 : finRotate P.size (q 3)=q 4 := (step 3).trans (congrArg q (Fin.ext (by rw [Fin.val_add]; show (3 % m + 1 % m) % m = 4 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  let a:=first (q 0)
  let k:=count (q 0)+count (q 1)+count (q 2)+count (q 3)
  have aeq : a=index M P (q (-1)):=by change first (q 0)=_;rw [←minus,next]
  have end0 : path D a (count (q 0))=first (q 1):=(turn _).trans (by rw [←step01,next])
  have end1 : path D (first (q 1)) (count (q 1))=first (q 2):=(turn _).trans (by rw [←step12,next])
  have end2 : path D (first (q 2)) (count (q 2))=first (q 3):=(turn _).trans (by rw [←step23,next])
  have endpoint : path D a k=index M P (q 3) := by
    dsimp only [k]
    rw [←path_add M,←path_add M,←path_add M,end0,end1,end2,turn]
  have lsup : M.diagram.boundary.owner a=P.support (q (-1)):=by rw [aeq];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _
  have rsup : M.diagram.boundary.owner (path D a k)=P.support (q 3):=by rw [endpoint];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _
  let L:=P.outsideFace (q (-1))
  let R:=P.outsideFace (q 3)
  have lid : L.val={M.diagram.boundary.owner a,v (-1),v 0} := by
    rw [show L.val=_ from P.outside_vertices (q (-1)),minus,lsup]
    ext t;simp only [v,q,vertex,Separator.SmallSide.site,Finset.mem_insert,Finset.mem_singleton];tauto
  have rid : R.val={M.diagram.boundary.owner (path D a k),v 3,v 4} := by
    rw [show R.val=_ from P.outside_vertices (q 3),step34,rsup]
    ext t;simp only [v,q,vertex,Separator.SmallSide.site,Finset.mem_insert,Finset.mem_singleton];tauto
  have xi (j:Fin m) : v j∈Q D:=(Finset.mem_filter.mp (site_mem M P hk (i+j))).1
  have left:=Classification.ShortCaps.original_pair D (Classification.ShortCaps.nonowner_ne D (xi 0) a).symm (f:=L) (by rw [lid]; simp) (by rw [lid]; simp)
  have right:=Classification.ShortCaps.original_pair D (Classification.ShortCaps.nonowner_ne D (xi 3) (path D a k)) (f:=R) (by rw [rid]; simp) (by rw [rid]; simp)
  let C : Cut D a (path D a k):=⟨⟨v 0,v 3,left,chord,right⟩,xi 0,xi 3⟩
  have core (f : M.diagram.Face) (l : v 0∈f.val) (r : v 3∈f.val) : f.val⊆Q D := by
    by_contra external
    obtain ⟨t,eq⟩ := exposed M P T.full (edgeOfAdjacent chord)
      (Finset.insert_subset_iff.mpr ⟨xi 0,Finset.singleton_subset_iff.mpr (xi 3)⟩)
      f (Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩) external
    exact DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.chord_off M P hk i sz 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) chord t eq
  have positive : 0<k := by
    by_contra! bad
    have eq : path D a k=a := by rw [show k=0 by omega];rfl
    have right' : VoronoiAdjacent M.diagram.center (v 3) (M.diagram.boundary.owner a) := by simpa only [eq] using right
    obtain ⟨f,h⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points chord right' left
    exact out D a (core f (by rw [h];simp [v]) (by rw [h];simp [v]) (by rw [h];simp))
  have eqCount : k=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk i 4 := by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,k,count,q]; rfl
  have width : (3:Fin m).val=3:=by show 3 % m = 3; rcases sz with rfl|rfl|rfl <;> omega
  have bound5 : k≤5:=by
    have row:=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.inclusive M P T hk hm hb i 3 (Or.inr width) chord
    rw [width] at row
    exact eqCount.symm ▸ row
  have bound : k+10≤M.diagram.B:=by omega
  have small:=two_site_capacity D C hm.le (Or.inl hb) (M.diagram.rho_lt.trans radius_lt_upperRadius) positive bound
  let W : ShellSide D:=⟨a,k,C,site_mem M P hk _,site_mem M P hk _,small,deep_free D C small⟩
  have base : W.base=edgeOfAdjacent chord := Subtype.ext (Finset.pair_comm _ _)
  have inside:= (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.sector_of M P hk i sz T.full 3 (by show 2 ≤ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) (by show 2 * (3 % m) ≤ m; rcases sz with rfl|rfl|rfl <;> omega) chord W base).2
  have fit : ({v 1,v 2}:Finset _)⊆insideSites D C := Finset.insert_subset_iff.mpr
    ⟨(inside 1).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show 0 < 1 % m ∧ 1 % m < 3 % m; rcases sz with rfl|rfl|rfl <;> omega⟩),
      Finset.singleton_subset_iff.mpr ((inside 2).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show 0 < 2 % m ∧ 2 % m < 3 % m; rcases sz with rfl|rfl|rfl <;> omega⟩))⟩
  have size : ({v 1,v 2}:Finset _).card=2 := Finset.card_pair ((vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))
  have names := (Finset.eq_of_subset_of_card_le fit (small.trans_eq size.symm)).symm
  have far (j:Fin m) (neq:j≠0 ∧ j≠1 ∧ j≠2 ∧ j≠3) (f:M.diagram.Face) (fj:v j∈f.val) : f∉capFaces D C := by
    intro selected
    have inn:v j∈insideSites D C := Finset.mem_filter.mpr ⟨xi j,(vertex_inj M P hk i).ne neq.1,(vertex_inj M P hk i).ne neq.2.2.2,f,selected,fj⟩
    rw [names,Finset.mem_insert,Finset.mem_singleton] at inn
    exact inn.elim (fun e=>neq.2.1 (vertex_inj M P hk i e)) (fun e=>neq.2.2.1 (vertex_inj M P hk i e))
  have Lmem : v (-1)∈L.val:=lid.symm ▸ by simp
  have Rmem : v 4∈R.val:=rid.symm ▸ by simp
  have lfar:=far (-1) ⟨Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 0 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 1 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 3 % m; rcases sz with rfl|rfl|rfl <;> omega)⟩ L Lmem
  have rfar:=far 4 ⟨Fin.ne_of_val_ne (by show 4 % m ≠ 0 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by show 4 % m ≠ 1 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by show 4 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega),
    Fin.ne_of_val_ne (by show 4 % m ≠ 3 % m; rcases sz with rfl|rfl|rfl <;> omega)⟩ R Rmem
  have distinct : L≠R := by
    intro eq
    rw [eq,rid,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at Lmem
    rcases Lmem with owner|p3|p4
    · exact Classification.ShortCaps.nonowner_ne D (xi _) _ owner
    · exact (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 3 % m; rcases sz with rfl|rfl|rfl <;> omega) : (-1:Fin m)≠3) p3
    · exact (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by rw [val_neg_one (by rcases sz with rfl|rfl|rfl <;> omega)]; show m - 1 ≠ 4 % m; rcases sz with rfl|rfl|rfl <;> omega) : (-1:Fin m)≠4) p4
  exact ⟨⟨a,k,C,⟨positive,bound5⟩,eqCount,rfl,rfl,names,lsup,rsup,core,L,R,lid,rid,lfar,rfar,distinct⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r)

private theorem right_one {a : Fin D.B} {k : ℕ} (C : Cut D a (path D a k)) :
    capChain D C (edgeOfAdjacent C.right)=1 := by
  let e:=edgeOfAdjacent C.right.symm
  have s : C.s∈e.val := by simp [e,edgeOfAdjacent]
  have o : D.boundary.owner (path D a k)∈e.val := by simp [e,edgeOfAdjacent]
  have m : e≠edgeOfAdjacent C.middle.symm := by
    intro eq
    have bad := eq ▸ o
    change D.boundary.owner (path D a k)∈({C.s,C.p}:Finset _) at bad
    rcases Finset.mem_insert.mp bad with s|p
    · exact Classification.ShortCaps.nonowner_ne D C.s_inside _ s.symm
    · exact Classification.ShortCaps.nonowner_ne D C.p_inside _ (Finset.mem_singleton.mp p).symm
  have l : e≠edgeOfAdjacent C.left.symm := by
    intro eq
    have bad := eq ▸ s
    change C.s∈({C.p,D.boundary.owner a}:Finset _) at bad
    rcases Finset.mem_insert.mp bad with p|o
    · exact C.middle.1 p.symm
    · exact Classification.ShortCaps.nonowner_ne D C.s_inside _ (Finset.mem_singleton.mp o)
  have rev : edgeOfAdjacent C.right=e := Subtype.ext (Finset.pair_comm _ _)
  rw [rev]
  simp only [capChain,Pi.add_apply,outer_zero D C.s_inside s,atom,ite_eq_right l,ite_eq_right m,
    show (if e=edgeOfAdjacent C.right.symm then (1:ZMod 2) else 0)=1 from ite_eq_left rfl,zero_add,add_zero]

private theorem quad_adj_facts_10 :
    (6 : Fin 10) ∉ ({0, 1, 2, 3} : Finset (Fin 10)) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), ∀ h ∈ ({0, 1, 2, 3} : Finset (Fin 10)), j = 3 + h → j = 3) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), (3 : Fin 10) + j ≠ 0) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), (3 : Fin 10) + j ≠ 1) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 10)), (3 : Fin 10) + j ≠ 2) := by decide

private theorem quad_adj_facts_11 :
    (6 : Fin 11) ∉ ({0, 1, 2, 3} : Finset (Fin 11)) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 11)), ∀ h ∈ ({0, 1, 2, 3} : Finset (Fin 11)), j = 3 + h → j = 3) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 11)), (3 : Fin 11) + j ≠ 0) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 11)), (3 : Fin 11) + j ≠ 1) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 11)), (3 : Fin 11) + j ≠ 2) := by decide

private theorem quad_adj_facts_12 :
    (6 : Fin 12) ∉ ({0, 1, 2, 3} : Finset (Fin 12)) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 12)), ∀ h ∈ ({0, 1, 2, 3} : Finset (Fin 12)), j = 3 + h → j = 3) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 12)), (3 : Fin 12) + j ≠ 0) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 12)), (3 : Fin 12) + j ≠ 1) ∧
    (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 12)), (3 : Fin 12) + j ≠ 2) := by decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "G" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m : ℕ} [instM : NeZero m] (hk : P.size=m)

structure Mount {i : Fin m} (K : DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc.Canonical M P hk i) (rev : Bool) (L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap G) : Prop where
  region : L.fs G=capFaces G K.C
  rootLeft : K.C.p∈L.root.val
  rootRight : K.C.s∈L.root.val
  legFar : (if rev then K.C.s else K.C.p)∈L.leg.val
  rootOut : L.root∉L.fs G
  legOut : L.leg∉L.fs G

private theorem mount {i : Fin m} (K : DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc.Canonical M P hk i) (hb : M.diagram.B=16) (rev : Bool) :
    ∃ L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap G, Mount M P hk K rev L := by
  have sz:=K.sizes
  let C:=K.C
  have span:=K.small
  let j : Fin 6:=⟨K.k-1,by omega⟩
  have eq : (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.row j).span=K.k := (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params j).1.trans (by dsimp [j];omega)
  have two : 2≤(insideSites G C).card := by
    rw [show insideSites G C=_ from K.inside,Finset.card_pair ((vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega)))]
  have same : edgeOfAdjacent C.middle=edgeOfAdjacent C.middle.symm := Subtype.ext (Finset.pair_comm _ _)
  have one : capChain G C (edgeOfAdjacent C.middle)=1 := by
    rw [same,interior_chain G C _ (Finset.insert_subset_iff.mpr ⟨C.s_inside,Finset.singleton_subset_iff.mpr C.p_inside⟩)]
    exact ite_eq_left rfl
  obtain ⟨root,pf,sf,rf⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.outside G C C.middle C.p_inside one
  have flank : ∃ f : M.diagram.Face, (if rev then C.s else C.p)∈f.val ∧ f∉capFaces G C ∧
      ((M.diagram.boundary.owner K.a∈f.val ∧ C.p∈f.val) ∨ (C.s∈f.val ∧ M.diagram.boundary.owner (path G K.a K.k)∈f.val)) := by
    cases rev
    · obtain ⟨f,p,o,rem⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.outside G C C.left.symm C.p_inside (DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.left_one G C)
      exact ⟨f,p,rem,Or.inl ⟨o,p⟩⟩
    · obtain ⟨f,s,o,rem⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.outside G C C.right C.s_inside (right_one G C)
      exact ⟨f,s,rem,Or.inr ⟨s,o⟩⟩
  obtain ⟨leg,far,lf,legInc⟩ := flank
  have transfer : ∀ (t : ℕ) (e : K.k=t), ∃ A : Cut G K.a (path G K.a t),
      A.p=C.p ∧ A.s=C.s ∧ capFaces G A=capFaces G C ∧ insideSites G A=insideSites G C := by
    intro t e
    subst t
    exact ⟨C,rfl,rfl,rfl,rfl⟩
  obtain ⟨A,ap,as',fs,ins⟩ := transfer _ eq.symm
  have realLeg : (M.diagram.boundary.owner K.a∈leg.val ∧ A.p∈leg.val) ∨
      (A.s∈leg.val ∧ M.diagram.boundary.owner (path G K.a (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.row j).span)∈leg.val) := by
    rwa [ap,as',eq]
  let L : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap G := ⟨K.a,j,A,root,leg,ap.symm ▸ pf,as'.symm ▸ sf,realLeg,ins.symm ▸ two⟩
  exact ⟨L,fs,pf,sf,far,by change root ∉ capFaces G A; rw [fs]; exact rf,by change leg ∉ capFaces G A; rw [fs]; exact lf⟩

private theorem bound {i : Fin m} (K : DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc.Canonical M P hk i) {f : M.diagram.Face}
    (sel : f∈capFaces G K.C) {x : Fin M.diagram.m} (xf : x∈f.val) (xi : x∈M.diagram.interiorSites) :
    ∃ j∈({0,1,2,3}:Finset (Fin m)), vertex M P hk i j=x := by
  by_cases p : x=K.C.p
  · exact ⟨0,by simp,K.start.symm.trans p.symm⟩
  by_cases s : x=K.C.s
  · exact ⟨3,by simp,K.finish.symm.trans s.symm⟩
  have mid : x∈insideSites G K.C := Finset.mem_filter.mpr ⟨xi,p,s,f,sel,xf⟩
  rw [K.inside,Finset.mem_insert,Finset.mem_singleton] at mid
  exact mid.elim (fun e=>⟨1,by simp,e.symm⟩) (fun e=>⟨2,by simp,e.symm⟩)

include T in
/-- Adjacent four-shell windows also contradict the two-cap inequality.
The two flanks are chosen at the far ends, and the canonical SOO arcs
remove the only possible intersection at the shared shell endpoint. -/
theorem impossible (hm : M.diagram.m=30) (hb : M.diagram.B=16) (i : Fin m) (a : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk i)
    (b : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk (i+3)) : False := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  let v := vertex M P hk i
  have inj := vertex_inj M P hk i
  have shift (j : Fin m) : vertex M P hk (i+3) j=v (3+j) :=
    congrArg (Separator.SmallSide.site M P hk) (add_assoc i 3 j)
  obtain ⟨K⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc.canonical M P T hk hm hb i a
  obtain ⟨J⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadOwnerArc.canonical M P T hk hm hb (i+3) b
  obtain ⟨L,A⟩ := mount M P hk K hb false
  obtain ⟨N,B⟩ := mount M P hk J hb true
  have coreL := K.core L.root A.rootLeft A.rootRight
  have coreN := J.core N.root B.rootLeft B.rootRight
  have zero := DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have facts :
      (6 : Fin m) ∉ ({0, 1, 2, 3} : Finset (Fin m)) ∧
      (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin m)), ∀ h ∈ ({0, 1, 2, 3} : Finset (Fin m)), j = 3 + h → j = 3) ∧
      (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin m)), (3 : Fin m) + j ≠ 0) ∧
      (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin m)), (3 : Fin m) + j ≠ 1) ∧
      (∀ j ∈ ({0, 1, 2, 3} : Finset (Fin m)), (3 : Fin m) + j ≠ 2) := by
    rcases sz with rfl|rfl|rfl
    · rw [show instM = (inferInstance : NeZero 10) from rfl]; exact quad_adj_facts_10
    · rw [show instM = (inferInstance : NeZero 11) from rfl]; exact quad_adj_facts_11
    · rw [show instM = (inferInstance : NeZero 12) from rfl]; exact quad_adj_facts_12
  have leftFar : K.C.p=v 0 := K.start
  have rightFar : J.C.s=v 6 := J.finish.trans ((shift 3).trans (congrArg v (Fin.ext (by rw [Fin.val_add]; show (3 % m + 3 % m) % m = 6 % m; rcases sz with rfl|rfl|rfl <;> omega))))
  have lroot : v 0∈L.root.val := leftFar ▸ A.rootLeft
  have rroot : v 6∈N.root.val := rightFar ▸ B.rootRight
  have lleg : v 0∈L.leg.val := leftFar ▸ A.legFar
  have rleg : v 6∈N.leg.val := rightFar ▸ B.legFar
  have inner (j : Fin m) : v j∈M.diagram.interiorSites := (Finset.mem_filter.mp (site_mem M P hk (i+j))).1
  have outRight {f : M.diagram.Face} {u : Fin m} (fu : v u∈f.val) (h : ∀ j∈({0,1,2,3}:Finset (Fin m)),3+j≠u) : f∉N.fs G := by
    intro hf
    obtain ⟨j,hj,e⟩ := bound M P hk J (B.region ▸ hf) fu (inner u)
    exact h j hj (inj ((shift j).symm.trans e))
  have outLeft {f : M.diagram.Face} (fu : v 6∈f.val) : f∉L.fs G := by
    intro hf
    obtain ⟨j,hj,e⟩ := bound M P hk K (A.region ▸ hf) fu (inner 6)
    exact facts.1 ((inj e) ▸ hj)
  have only {f : M.diagram.Face} (hf : f∈L.fs G) (hg : f∈N.fs G) : f.val∩M.diagram.interiorSites⊆{v 3} := by
    intro x hx
    obtain ⟨xf,xi⟩ := Finset.mem_inter.mp hx
    obtain ⟨j,hj,e⟩ := bound M P hk K (A.region ▸ hf) xf xi
    obtain ⟨h,hh,z⟩ := bound M P hk J (B.region ▸ hg) xf xi
    have join : j=3+h := inj (e.trans (z.symm.trans (shift h)))
    have j3 := facts.2.1 j hj h hh join
    exact Finset.mem_singleton.mpr (e.symm.trans (congrArg v j3))
  have dis : Disjoint (L.fs G) (N.fs G) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hi := Finset.card_le_card (only hf hg)
    rw [Finset.card_singleton] at hi
    have single : (f.val∩M.diagram.interiorSites).card=1 := by
      by_contra! no
      have h : f∈layer G (Q G) 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (f.val∩M.diagram.interiorSites).card=0; omega⟩
      exact Finset.notMem_empty _ ((Finset.card_eq_zero.mp zero) ▸ h)
    rcases K.singles f (A.region ▸ hf) single with one|two
    · exact outRight one facts.2.2.2.1 hg
    · exact outRight two facts.2.2.2.2 hg
  have different : L.root≠N.root := by
    intro eq
    have rod := Classification.NineShellEars.face_adjacent G N.root (inj.ne (Fin.ne_of_val_ne (by show 0 % m ≠ 6 % m; rcases sz with rfl|rfl|rfl <;> omega) : (0:Fin m)≠6)) (eq ▸ lroot) rroot
    have forbid {d : Fin m} (lo : 2≤d.val) (hi : 2*d.val≤m) (far : 3<d.val) (j : Fin m)
        (edge : VoronoiAdjacent M.diagram.center (vertex M P hk j 0) (vertex M P hk j d)) : False := by
      obtain ⟨W,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.sector M P hk j T hm hb d lo hi edge
      exact (not_le_of_gt far) H.short
    rcases sz with rfl|rfl|rfl
    · apply forbid (d:=4) (by show 2 ≤ 4 % 10; omega) (by show 2 * (4 % 10) ≤ 10; omega) (by show 3 < 4 % 10; omega) (i+6)
      have start : (i+6)+0=i+6 := add_zero _
      have finish : (i+6)+4=i+0 := by rw [add_assoc, show (6 : Fin 10) + 4 = 0 from Fin.ext (by rw [Fin.val_add]; show (6 % 10 + 4 % 10) % 10 = 0 % 10; omega)]
      change VoronoiAdjacent M.diagram.center (Separator.SmallSide.site M P hk ((i+6)+0))
        (Separator.SmallSide.site M P hk ((i+6)+4))
      rw [start,finish];exact rod.symm
    · apply forbid (d:=5) (by show 2 ≤ 5 % 11; omega) (by show 2 * (5 % 11) ≤ 11; omega) (by show 3 < 5 % 11; omega) (i+6)
      have start : (i+6)+0=i+6 := add_zero _
      have finish : (i+6)+5=i+0 := by rw [add_assoc, show (6 : Fin 11) + 5 = 0 from Fin.ext (by rw [Fin.val_add]; show (6 % 11 + 5 % 11) % 11 = 0 % 11; omega)]
      change VoronoiAdjacent M.diagram.center (Separator.SmallSide.site M P hk ((i+6)+0))
        (Separator.SmallSide.site M P hk ((i+6)+5))
      rw [start,finish];exact rod.symm
    · exact forbid (d:=6) (by show 2 ≤ 6 % 12; omega) (by show 2 * (6 % 12) ≤ 12; omega) (by show 3 < 6 % 12; omega) i rod
  have noRoot (X Y : DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.Cap G) (core : Y.root.val⊆M.diagram.interiorSites) : X.leg≠Y.root := by
    intro e
    rcases X.flank with ⟨o,_⟩|⟨_,o⟩
    · exact out G _ (core (e ▸ o))
    · exact out G _ (core (e ▸ o))
  apply DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget.impossible G L N hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  refine ⟨dis,different,?_,?_⟩
  · intro f hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact fun h=>(Finset.mem_union.mp h).elim A.rootOut (outRight lroot facts.2.2.1)
    · exact fun h=>(Finset.mem_union.mp h).elim (outLeft rroot) B.rootOut
    · exact fun h=>(Finset.mem_union.mp h).elim A.legOut (outRight lleg facts.2.2.1)
    · exact fun h=>(Finset.mem_union.mp h).elim (outLeft rleg) B.legOut
  · intro f hf pair
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf pair
    rcases hf with rfl|rfl
    · exact pair.elim (noRoot L L coreL) (noRoot L N coreN)
    · exact pair.elim (noRoot N L coreL) (noRoot N N coreN)

include T in
/-- Throughout all three sixteen-owner mothers there is at most one genuine
three-shell-step base chord, including caps whose windows touch at a vertex. -/
theorem unique (hm : M.diagram.m=30) (hb : M.diagram.B=16) {i j : Fin m}
    (a : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk i) (b : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk j) : i=j := by
  by_contra ne
  rcases DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.neighbors M P T hk hm hb i j ne a b with eq|eq
  · exact impossible M P T hk hm hb i a (eq ▸ b)
  · exact impossible M P T hk hm hb j b (eq ▸ a)

include T in
/-- All pure shell triangles use two original rim edges, apart from at most
one actual triangle at the base of the unique quadrilateral cap. -/
theorem cap_bound (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P hk).card≤1 ∧ 2*(shellTriangles G).card≤m+1 := by
  have sz : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m := by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have atMost : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.oneSide M P hk).card≤1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    obtain ⟨i,b,a,fa⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.mark M P T hk hm hb f hf
    obtain ⟨j,c,z,fb⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.mark M P T hk hm hb g hg
    have same:=unique M P T hk hm hb (DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.of_faces M P hk sz i fa) (DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.of_faces M P hk sz j fb)
    subst j
    have C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb
    have identical (e : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.footprint M P hk f=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.footprint M P hk g) : f=g := by
      apply Subtype.ext
      rw [←DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.image_eq M P T hk f (Finset.mem_filter.mp hf).1,
        ←DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.image_eq M P T hk g (Finset.mem_filter.mp hg).1,e]
    cases b <;> cases c
    · exact identical (a.trans z.symm)
    · exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.opposite_diagonals M P hk sz C i z a).elim
    · exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.opposite_diagonals M P hk sz C i a z).elim
    · exact identical (a.trans z.symm)
  have total:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.cap_budget M P T hk hm hb
  exact ⟨atMost,by omega⟩

include T in
/-- A tight twelve-shell mother cannot have seven pure shell triangles. -/
theorem at_most_six (hk : P.size=12) (hm : M.diagram.m=30) (hb : M.diagram.B=16) : (shellTriangles G).card≤6 := by
  obtain ⟨S,H⟩ := DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.physical M P T hm hb hk
  by_contra! many
  have top:=H.edge.cap_bound
  obtain ⟨i,h⟩ := DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.seven_pair M P T hk hm hb (by omega)
  exact impossible M P T hk hm hb i ((h i).mpr (Or.inl rfl)) ((h (i+3)).mpr (Or.inr rfl))

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent
end
