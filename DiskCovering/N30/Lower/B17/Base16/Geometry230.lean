module

public import DiskCovering.N30.Lower.B16.K12.ModelData
meta import DiskCovering.N30.Lower.B16.K12.ModelData
public import DiskCovering.N30.Lower.B17.Base16.Geometry228
meta import DiskCovering.N30.Lower.B17.Base16.Geometry228
public import DiskCovering.N30.Lower.B17.Base16.Geometry229
meta import DiskCovering.N30.Lower.B17.Base16.Geometry229
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
noncomputable section

theorem switch_side : ∀ u v : Band,∀ i : I, 1≤u.2.val → u.2.val≤3 →
    1≤v.2.val → v.2.val≤3 → owns u i=true → owns v (i-1)=true →
    owns u (i-1)=false → owns v i=false → u.1=i ∧ v.1+v.2=i := by
  rintro ⟨u1, u2⟩ ⟨v1, v2⟩ i hu1 hu2 hv1 hv2 hui hvi1 hui1 hvi
  simp only [owns, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hui hvi1 hui1 hvi
  have hs : ∀ a b : Fin 11, (a - b).val = (a.val + 11 - b.val) % 11 := fun a b => by
    have := a.isLt; have := b.isLt; simp [Fin.sub_def]; omega
  have ha : ∀ a b : Fin 11, (a + b).val = (a.val + b.val) % 11 := fun a b => rfl
  have h1 : (1 : Fin 11).val = 1 := rfl
  rw [hs, hs, h1] at hui1 hvi1
  rw [hs] at hui hvi
  have := u1.isLt; have := u2.isLt; have := v1.isLt; have := v2.isLt; have := i.isLt
  constructor <;> apply Fin.ext <;> simp only [ha] <;> omega

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)

include T in
theorem unique_owner (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) : ∃!f:↥(mixed M),owns (band M P hk C f) i=true := by
  let B:=bands (active M P hk)
  have each:=(census M P T hk C hm hb).2.1 i
  obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<(B.filter (fun r=>owns r i)).card by rw [each];decide)
  obtain ⟨inB,pay⟩:=Finset.mem_filter.mp hs
  dsimp only [B] at inB
  obtain ⟨f,_,e⟩:=Finset.mem_image.mp ((all_bands M P hk C).symm ▸ inB)
  have fp:owns (band M P hk C f) i=true:=by rw [e]; exact pay
  exact ⟨f,fp,fun g gp=>bi M P hk C (Finset.card_le_one.mp each.le _
    (Finset.mem_filter.mpr ⟨member M P hk C g,gp⟩) _ (Finset.mem_filter.mpr ⟨member M P hk C f,fp⟩))⟩

def paint (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) :=
  (C.row (Classical.choose (unique_owner M P T hk C hm hb i).exists)).deep

theorem read (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) (f:↥(mixed M)) (hit:owns (band M P hk C f) i=true) :
    paint M P T hk C hm hb i=(C.row f).deep := by
  let owner:=unique_owner M P T hk C hm hb i
  have one:=owner.unique (Classical.choose_spec owner.exists) hit
  exact congrArg (fun g:↥(mixed M)=>(C.row g).deep) one

theorem colored (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) : paint M P T hk C hm hb i∈deep :=
  (C.row _).isDeep

theorem at_start (hm:M.diagram.m=30) (hb:M.diagram.B=16) (f:↥(mixed M)) :
    paint M P T hk C hm hb (C.row f).start=(C.row f).deep := by
  apply read M P T hk C hm hb
  change decide (((C.row f).start-(C.row f).start).val<(C.row f).gap.val)=true
  rw [sub_self]
  exact decide_eq_true (show 0<(C.row f).gap.val from (C.row f).width.1)

theorem transition (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I)
    (different:paint M P T hk C hm hb i≠paint M P T hk C hm hb (i-1)) :
    i∈active M P hk ∧ VoronoiAdjacent M.diagram.center (paint M P T hk C hm hb i) (site M P hk i) ∧
      VoronoiAdjacent M.diagram.center (paint M P T hk C hm hb (i-1)) (site M P hk i) := by
  let row:=band M P hk C
  obtain ⟨f,fp⟩:=(unique_owner M P T hk C hm hb i).exists
  obtain ⟨g,gp⟩:=(unique_owner M P T hk C hm hb (i-1)).exists
  have sameF:=read M P T hk C hm hb i f fp
  have sameG:=read M P T hk C hm hb (i-1) g gp
  have ne : f≠g:=fun eq=>different (sameF.trans ((congrArg (fun q:↥(mixed M)=>(C.row q).deep) eq).trans sameG.symm))
  have negative (u v:↥(mixed M)) (uv:u≠v) (j:I) (yes:owns (row v) j=true) : owns (row u) j=false := by
    cases e:owns (row u) j
    · rfl
    · exact (uv ((unique_owner M P T hk C hm hb j).unique e yes)).elim
  obtain ⟨first,last⟩:=switch_side (row f) (row g) i (C.row f).width.1 (C.row f).width.2
    (C.row g).width.1 (C.row g).width.2 fp gp (negative f g ne (i-1) gp) (negative g f ne.symm i fp)
  have spoke (v:↥(mixed M)) (i0:site M P hk i∈v.val.val) : VoronoiAdjacent M.diagram.center (C.row v).deep (site M P hk i) :=
    Classification.NineShellEars.face_adjacent D v.val (fun e=>(Finset.mem_sdiff.mp (C.row v).isDeep).2 (e.symm ▸ site_mem M P hk i))
      (by rw [(C.row v).labels];simp) i0
  change (C.row f).start=i at first
  change (C.row g).start+(C.row g).gap=i at last
  refine ⟨first ▸ (C.row f).from_active,sameF.symm ▸ spoke f ?_,sameG.symm ▸ spoke g ?_⟩
  · rw [(C.row f).labels,←first];simp [vertex]
  · rw [(C.row g).labels,←last];simp [vertex]

/-- A deep site whose four double/deep faces include a face avoiding it
has at least one true single-deep band of its own. -/
theorem onto_of_missing (hm:M.diagram.m=30) (hb:M.diagram.B=16) {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z)
    {d:Fin M.diagram.m} (dd:d∈deep) (missing:∃f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z,d∉f.val) :
    ∃i:I,paint M P T hk C hm hb i=d := by
  obtain ⟨g,hg,dg⟩:=missing
  by_contra! none
  have sub : DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center d⊆(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).erase g := by
    intro f hf
    have df:=(mem_star _ _).mp hf
    have core : f∈faces M.diagram.center Q:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D dd df)⟩
    rw [DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.partition M P T H] at core
    apply Finset.mem_erase.mpr
    refine ⟨fun eq=>dg (eq ▸ df),?_⟩
    rcases Finset.mem_union.mp core with left|ok
    · rcases Finset.mem_union.mp left with sh|mi
      · exact ((Finset.mem_sdiff.mp dd).2 ((Finset.mem_filter.mp sh).2 df)).elim
      · let t:↥(mixed M):=⟨f,mi⟩
        have same : d=(C.row t).deep:=by
          change d∈t.val.val at df
          rw [(C.row t).labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at df
          rcases df with e|e|e
          · exact ((Finset.mem_sdiff.mp dd).2 (e.symm ▸ site_mem M P hk _)).elim
          · exact ((Finset.mem_sdiff.mp dd).2 (e.symm ▸ site_mem M P hk _)).elim
          · exact e
        exact (none (C.row t).start ((at_start M P T hk C hm hb t).trans same.symm)).elim
    · exact ok
  have card:=Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hg,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.four M H,star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dd).1)] at card
  have lo:=(H.degrees d dd).1
  change DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D d≤4-1 at card
  omega

/-- A triangular deep core uses all three different colors on real DSS
bands. The DDD face and its three shell ports use only three of the star
faces at each deep vertex. -/
theorem onto_triangle (hm:M.diagram.m=30) (hb:M.diagram.B=16) {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z)
    (triangle:edgeCount D x y z=3) : ∀d∈deep,∃i:I,paint M P T hk C hm hb i=d := by
  have tri : VoronoiAdjacent M.diagram.center x y ∧ VoronoiAdjacent M.diagram.center x z ∧ VoronoiAdjacent M.diagram.center y z:=by
    unfold edgeCount at triangle
    split_ifs at triangle <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
  have dx : x∈deep:=by rw [H.names];simp
  have dy : y∈deep:=by rw [H.names];simp
  have dz : z∈deep:=by rw [H.names];simp
  intro d dd
  have missing : ∃f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z,d∉f.val := by
    have opposite {a b:Fin M.diagram.m} (da:a∈deep) (db:b∈deep) (ad:VoronoiAdjacent M.diagram.center a b)
        (da':d≠a) (db':d≠b) (put:DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.edgeFaces M a b⊆DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z) :
          ∃f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z,d∉f.val := by
      obtain ⟨sz,real⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.port_count M H da db ad
      rw [ite_eq_left triangle] at sz
      obtain ⟨s,mem⟩:=Finset.card_pos.mp (by omega : 0<(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b).card)
      obtain ⟨f,name,_⟩:=real s mem
      refine ⟨f,put (Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (by rw [name];simp),(mem_star _ _).mpr (by rw [name];simp)⟩),?_⟩
      intro contain
      rw [name,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at contain
      rcases contain with a'|b'|s'
      · exact da' a'
      · exact db' b'
      · exact (Finset.mem_sdiff.mp dd).2 (s'.symm ▸ (by classical exact (Finset.mem_filter.mp mem).1))
    have names : d=x ∨ d=y ∨ d=z:=by simpa only [H.names,Finset.mem_insert,Finset.mem_singleton] using dd
    rcases names with rfl|rfl|rfl
    · exact opposite dy dz tri.2.2 H.distinct.1 H.distinct.2.1 Finset.subset_union_right
    · exact opposite dx dz tri.2.1 H.distinct.1.symm H.distinct.2.2 (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact opposite dx dy tri.1 H.distinct.2.1.symm H.distinct.2.2.symm (Finset.subset_union_left.trans Finset.subset_union_left)
  exact onto_of_missing M P T hk C hm hb H dd missing

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable {j : ℕ} (G : DoubleFan M R (rev:=rev) hb j) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)

include K in
/-- The disjoint shell-chart rod families and both area bounds are paid on
the single coordinate array containing the core and the two shell witnesses. -/
theorem reject_separate (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (hk : R.K=11) (fill : LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u) (hj : j<11)
    (away : j≠3 ∧ j≠4 ∧ j≠5) (miss : G.mid ≠ R.shell R.mark)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (LongCells.SixPlain.Strips.Whole.index R rev j))).card=5)
    (i : Fin 125) (selector : Matches (chartAt i.val) (LongCells.SixPlain.Strips.Whole.digits R rev) j 5 (LongCells.SixPlain.Strips.Eleven.Supplement.Separate.kind (LongCells.SixPlain.Strips.Inside.ear M R T))) : False := by
  let W := LongCells.SixPlain.Strips.Whole.digits R rev
  let ear := LongCells.SixPlain.Strips.Inside.ear M R T
  let Y := LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint ear
  let z := combinedPoints M R K hb G T
  obtain ⟨mw,mj,_,mk⟩ := selector
  obtain ⟨raw,bills,patch,len,realL,realR⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Separate.read i ear mk
  rw [mw,mj] at raw bills patch len
  rw [mw] at realL realR
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  have collar := combined_first M R K hb G T
  have site := combined_shell M R K hb G T
  obtain ⟨mid,wl,wr⟩ := combined_tips M R K hb G T
  have hi : 70 ≤ Y := by dsimp only [Y, ear]; cases LongCells.SixPlain.Strips.Inside.ear M R T <;> simp [LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint]
  obtain ⟨L,leq⟩ := G.relabel M R hb hk hj Y hi z mid site
  have sub : L.selected ⊆ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev j) := by
    rw [leq]
    intro f mem
    rcases Finset.mem_insert.mp mem with l | r
    · exact l ▸ G.left_mem
    · exact (Finset.mem_singleton.mp r) ▸ G.right_mem
  have star := (partition_paid M R K hb hm hk z collar G.left L sub patch
    (by change (LongCells.SixPlain.Strips.Eleven.Supplement.Short.outerFaces W j).length+2=5; rw [show (LongCells.SixPlain.Strips.Eleven.Supplement.Short.outerFaces W j).length = 3 from len]) degree (Or.inr rfl)).2
  have pre := site (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) (by rw [hk]; exact Nat.mod_lt _ (by decide))
  have post := site (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) (by rw [hk]; exact Nat.mod_lt _ (by decide))
  have atJ := site j (by omega)
  have left := cap_bill M G.left_mark pre atJ mid wl
  have right := cap_bill M G.right_mark mid atJ post wr
  obtain ⟨core,coreValue⟩ := core_costs M R K hb G T
  apply impossible M R K hb hn hB S A two fill loads i z mw collar
  intro b hb'
  rcases List.mem_append.mp hb' with rod | bill
  · obtain ⟨r,found,rfl⟩ := List.mem_map.mp rod
    rw [raw] at found
    rcases List.mem_append.mp found with cr | more
    · exact core r cr
    rcases List.mem_append.mp more with old | fresh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar false realL
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar true realR
    rcases List.mem_append.mp fresh with l | r
    · exact cap_edges M left l
    · exact cap_edges M right r
  · obtain ⟨q,found,rfl⟩ := List.mem_map.mp bill
    rw [bills] at found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl
    · let E := Finset.univ \ collarSet R
      let used := cutSet M R hb G T
      obtain ⟨incl,_,limit⟩ := cut_amount M R hb hm hj hk away G miss T
      have split := Finset.sum_sdiff incl (f:=B15.PositiveCells.OriginalRows.originalArea M)
      have added := Finset.sum_union (f:=B15.PositiveCells.OriginalRows.originalArea M) (separate M R hb hj hk away G miss T)
      have fanValue := L.value
      rw [leq] at fanValue
      have actual := (inner_ledger M R hb hm).1
      have wholeForm : valuation z (LongCells.SixPlain.Strips.Whole.shellForm 11)=4*∑s,shellCross M R s := by
        rw [LongCells.SixPlain.Strips.Inside.copy_form collar (by decide +kernel),← hk]
        exact LongCells.SixPlain.Strips.Whole.shell_value M R K hb
      simp only [Fits,LongCells.SixPlain.Strips.Eleven.Supplement.FaceBill.charge,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
      dsimp only [valuation] at wholeForm coreValue fanValue ⊢
      rw [value_append,neg,value_scale,List.flatMap_append,value_append,wholeForm,coreValue,fanValue]
      change (∑f∈E\used,B15.PositiveCells.OriginalRows.originalArea M f)+(∑f∈used,B15.PositiveCells.OriginalRows.originalArea M f)=
        ∑f∈E,B15.PositiveCells.OriginalRows.originalArea M f at split
      change (∑f∈used,B15.PositiveCells.OriginalRows.originalArea M f)=_ at added
      change (∑s,shellCross M R s)/2=∑f∈E,B15.PositiveCells.OriginalRows.originalArea M f at actual
      change (∑f∈E\used,B15.PositiveCells.OriginalRows.originalArea M f)≤_ at limit
      dsimp only [ear] at *
      by_cases h_ear : LongCells.SixPlain.Strips.Inside.ear M R T = true
      · rw [ite_eq_left h_ear] at limit ⊢
        simp only [Rat.cast_mul,Rat.cast_ofNat,Int.cast_neg,Int.cast_one] at limit ⊢
        linarith only [limit,split,added,actual]
      · rw [ite_eq_right h_ear] at limit ⊢
        simp only [Rat.cast_mul,Rat.cast_ofNat,Int.cast_neg,Int.cast_one] at limit ⊢
        linarith only [limit,split,added,actual]
    · exact star

/-- None of the original, unmarked five-stars at a nonadjacent shell
location has a two-face fan. This includes both choices of the core ear. -/
theorem no_nonadjacent_double (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) {j : ℕ} (hj : j<11)
    (away : j≠3 ∧ j≠4 ∧ j≠5) (s : Fin H.rim.K) (atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j=s)
    (t : Fan H.rim s) (size : t.length=3) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5) : False := by
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim b s
  rw [← face_count H.rim s t,size,degree] at count
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq H.rim rev (by omega : j<H.rim.K)
  rw [atS] at digit
  have one : (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[j]! = 1 := by omega
  obtain ⟨G,mid⟩ := doubleFan M H.rim b hk hj s atS t size
  obtain ⟨T⟩ := LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=rev)
  let e := LongCells.SixPlain.Strips.Inside.ear M H.rim T
  have eligible : LongCells.SixPlain.Strips.Eleven.Supplement.Separate.kind e ∈ shellKinds (LongCells.SixPlain.Strips.Whole.digits H.rim rev) j 5 := by
    cases e <;> simp [LongCells.SixPlain.Strips.Eleven.Supplement.Separate.kind,shellKinds,one,away.1,away.2.1,away.2.2]
  obtain defer | ⟨i,found⟩ := shell_row word hj (Or.inr rfl) eligible
  · have ne : LongCells.SixPlain.Strips.Eleven.Supplement.Separate.kind e ≠ Kind.adjacentNonEar := by cases e <;> decide
    exact ne defer.2.1
  have no := no_double_chord M hn hb S A two H hk word hj away s atS t size degree
  obtain ⟨K,_⟩ := H.roots rev
  exact reject_separate M H.rim K b G T hn hb S A two hk H.filling H.legs hj away (mid ▸ no)
    (atS.symm ▸ degree) i found

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenTable
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Separator.SmallSide
open B15.PositiveCells.FourCensus (graphAt)
open scoped BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

structure Table (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:Fin 4 ↪ Fin M.diagram.m) (C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)
    (flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10→Bool) : Prop where
  geometry : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M t v
  core : (faces M.diagram.center (originalBlock M.root)).image Subtype.val=
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.shapeSet M P hk flip∪(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.marked M P hk C))∪
      DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.facesAt M t v
  deepFaces : (DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.facesAt M t v).card=6
  rimFaces : (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk).card+(shellTriangles D).card=10
  ports : ∀ i j,graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) i j=true →
    (DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t i j).card+(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (v i) (v j)).card=2
  spokes : ∀(i:Fin 10)(j:Fin 4),VoronoiAdjacent M.diagram.center (site M P hk i) (v j) →
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.incident M P hk C i (v j)).card+(DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.other M (site M P hk i) (v j)).card=2

include T in
/-- Every entry in the sixteen-face disk is read in the original ten-shell
cycle and the same four deep labels. Shell/deep incidences and common
ports at deep ridges are constrained on this one placement. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(v:Fin 4 ↪ Fin M.diagram.m)(C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)(flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10→Bool),Table M P hk t v C flip := by
  obtain ⟨t,v,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenCore.physical M P T hm hb hk
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.chart M P T hk hm hb
  obtain ⟨six,rim,_⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFaces.counts M P T hk H C
  have starts:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at starts
  obtain ⟨flip,ears⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.shell_ears M P T hk C hm hb (by omega)
  have ridges:=DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.all M H P T
  refine ⟨t,v,C,flip,H,?_,?_,rim,fun i j e=>(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.edge M H ((H.adjacent i j).mpr e)).2,?_⟩
  · rw [DiskCovering.N30.Lower.B17.Base16.B16.TenFaces.partition M P T,Finset.image_union,Finset.image_union,ears,DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.mixed_labels M P hk C,ridges]
  · rw [←ridges,Finset.card_image_of_injective _ Subtype.val_injective,six]
  · intro i j edge
    exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes.role M P T hk C i (H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)) edge

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenTable
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder
open scoped BigOperators
noncomputable section

abbrev Z := Fin 14
def shell (i : I) : Z := Fin.castAdd 2 i

def raw (A X : Finset I) (flip : Band→Bool) : Finset (Finset Z) :=
  (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes X).image (fun t=>({12,13,shell t}:Finset Z)) ∪
    (bands A).image (fun s=>({shell s.1,shell (s.1+s.2),if s.1∈X then 12 else 13}:Finset Z)) ∪
    ((bands A).biUnion (fun s=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.ears s (flip s))).image (Finset.image shell)

def sample (s : I) (length : I) := Finset.univ.filter (fun i : I=>(i-s).val<length.val)

def canonicalFaces : Array Int := DiskCovering.N30.Lower.B16.K12.TwelveModelData.facesPayload.decode.getD #[]
def placements : Array Int := DiskCovering.N30.Lower.B16.K12.TwelveModelData.placementsPayload.decode.getD #[]

def readOriginal (i : Fin 814) : Finset (Finset Z) :=
  Finset.univ.image (fun t : Fin 14=>
    let bits:=canonicalFaces[14*i.val+t.val]?.getD 0
    Finset.univ.filter (fun j : Z=>bits.toNat.testBit j.val))

def original (i : Fin 814) : Finset (Finset Z) := readOriginal i
def modelTable := Array.ofFn readOriginal
def cachedOriginal (i : Fin 814) := modelTable[i.val]'(by simp [modelTable])

@[csimp] theorem original_eq_cached : original=cachedOriginal := by
  funext i
  simp [original,cachedOriginal,modelTable]

def code (A : Finset I) (start length : I) (flip : Bool) : ℕ :=
  let mask:=∑ i∈A,2^(i-start).val
  (placements[(12*mask+length.val)*2+(if flip then 1 else 0)]?.getD 0).toNat

def move (start : I) (n : ℕ) (j : Z) : Z :=
  if h : j.val<12 then
    let i : I:=⟨j.val,h⟩
    let offset : I := ⟨(n/4)%12, Nat.mod_lt _ (by decide)⟩
    shell (start+offset+(if (n/2)%2=1 then -i else i))
  else if n%2=1 then (if j=12 then 13 else 12) else j

def shellMove (g : I) (b : Bool) (i : I) := g+(if b then -i else i)

def slot (s : I) (p : ℕ) (i : I) : I :=
  shellMove (s+⟨(p/4)%12, Nat.mod_lt _ (by decide)⟩) (decide ((p/2)%2=1)) i

theorem move_shell (s : I) (p : ℕ) (i : I) : move s p (shell i)=shell (slot s p i) :=
by
  rw [move,dite_eq_left (show (shell i).val < 12 from i.isLt),
    show (⟨(shell i).val, i.isLt⟩ : I) = i from Fin.ext rfl]
  by_cases h:(p/2)%2=1 <;> simp [slot,shellMove,h]

def widthOf (quad : Bool) : I := if quad then 3 else 2

def shellArc (i : I) (quad : Bool) : List I :=
  (List.range ((widthOf quad).val+1)).map (fun j : ℕ=>i+⟨j%12, Nat.mod_lt _ (by decide)⟩)

def arcRoot (g : I) (b : Bool) (i : I) (quad : Bool) :=
  shellMove g b (if b then i+widthOf quad else i)

theorem moved_arc : ∀(g : I) (b : Bool) (i : I) (quad : Bool),
    let d:=arcRoot g b i quad
    let k:=widthOf quad
    let v:=shellMove g b
    (d=if b then v (i+k) else v i) ∧
    (d+k=if b then v i else v (i+k)) ∧
    (shellArc i quad).map v=(if b then (shellArc d quad).reverse else shellArc d quad) := by
  native_decide

theorem bounded_move_injective : ∀s:I,∀p:Fin 48,Function.Injective (move s p.val) := by
  native_decide

def baseOK (A : Finset I) (B : Finset Band) : Prop :=
  1≤12-A.card ∧ 12-A.card≤6 ∧ B.image Prod.fst=A ∧ (B.filter (fun s=>s.2.val=3)).card≤1

def colorsOK (A X : Finset I) (B : Finset Band) : Prop :=
  X.Nonempty ∧ X≠Finset.univ ∧ (∀ b∈B,∀ t : I, owns b t=true → (t∈X ↔ b.1∈X)) ∧
    (let h:=if 12-A.card=1 then 6 else 5
     h≤(B.filter (fun s=>s.1∈X)).card+2 ∧ h≤(B.filter (fun s=>s.1∉X)).card+2)

instance (A : Finset I) (B : Finset Band) : Decidable (baseOK A B) := by unfold baseOK;infer_instance
instance (A X : Finset I) (B : Finset Band) : Decidable (colorsOK A X B) := by unfold colorsOK;infer_instance

def checkMove (A : Finset I) (s l : I) (b : Bool) : Bool :=
  let u:=code A s l b
  let idx:=(u-1)/48
  if h : idx<814 then decide (0<u ∧ (original ⟨idx,h⟩).image (Finset.image (move s (u-1)))=raw A (sample s l) (fun _=>b))
  else false

def checkDomain (A : Finset I) : Bool :=
  let B:=bands A
  if baseOK A B then (Finset.univ : Finset I).checkAll (fun s=>(Finset.univ : Finset I).checkAll (fun l=>
    if colorsOK A (sample s l) B then checkMove A s l false && checkMove A s l true else true))
  else true

set_option maxRecDepth 1000000 in
theorem complete :
    (Finset.univ : Finset I).powerset.checkAll checkDomain=true := by
  native_decide

/-- Every admitted raw cyclic chart is transported to its actual source row.
The permutation preserves shell order up to dihedral symmetry and permits
only the independent exchange of the two deep roles. -/
theorem «matches» (A : Finset I) (s l : I) (b : Bool) (base : baseOK A (bands A))
    (color : colorsOK A (sample s l) (bands A)) :
    ∃ j : Fin 814, (original j).image (Finset.image (move s (code A s l b-1)))=raw A (sample s l) (fun _=>b) := by
  have chk:=(Finset.checkAll_eq_true _ _).mp complete A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  unfold checkDomain at chk
  rw [ite_eq_left base] at chk
  have both:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp chk s (Finset.mem_univ _)) l (Finset.mem_univ _)
  rw [ite_eq_left color] at both
  have one : checkMove A s l b=true := by cases b <;> first | exact (Bool.and_eq_true_iff.mp both).1 | exact (Bool.and_eq_true_iff.mp both).2
  dsimp only [checkMove] at one
  by_cases h : (code A s l b - 1) / 48 < 814
  · rw [dite_eq_left h] at one
    exact ⟨_,(of_decide_eq_true one).2⟩
  · rw [dite_eq_right h] at one
    contradiction

/-- Exactly 773 compact source disks survive the original nine-star test. -/
def eightRows := (Finset.univ:Finset (Fin 814)).filter fun i=>
    ((original i).filter (fun f=>(12:Z)∈f)).card≤8 ∧ ((original i).filter (fun f=>(13:Z)∈f)).card≤8

theorem eight_count : eightRows.card=773 := by native_decide

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
end
