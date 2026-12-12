module

public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry222
meta import DiskCovering.N30.Lower.B17.Base16.Geometry222
public import DiskCovering.N30.Lower.B17.Base16.Geometry226
meta import DiskCovering.N30.Lower.B17.Base16.Geometry226
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "deep" => deepSites M.diagram.center
local notation "Q" => originalBlock M.root

def edgeFaces (a b:Fin M.diagram.m) := DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center a∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center b
def inside (x y z:Fin M.diagram.m) := (edgeFaces M x y∪edgeFaces M x z)∪edgeFaces M y z

theorem four {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) : (inside M x y z).card=4 := by
  classical
  let A:=edgeFaces M x y
  let B:=edgeFaces M x z
  let C:=edgeFaces M y z
  let U:=(Finset.univ:Finset M.diagram.Face).filter (fun f=>x∈f.val ∧ y∈f.val ∧ z∈f.val)
  have dx : x∈deep:=by rw [H.names];simp
  have dy : y∈deep:=by rw [H.names];simp
  have dz : z∈deep:=by rw [H.names];simp
  have cap {a b:Fin M.diagram.m} (da:a∈deep) (db:b∈deep) (ne:a≠b) :
      (edgeFaces M a b).card=if VoronoiAdjacent M.diagram.center a b then 2 else 0 := by
    by_cases ad:VoronoiAdjacent M.diagram.center a b
    · rw [ite_eq_left ad];exact (H.ridges a da b db ad).1
    · rw [ite_eq_right ad,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      exact ad (Classification.NineShellEars.face_adjacent D f ne ((mem_star f _).mp (Finset.mem_inter.mp hf).1)
        ((mem_star f _).mp (Finset.mem_inter.mp hf).2))
  have AB : A∩B=U := by ext f;simp [A,B,U,edgeFaces,and_left_comm]
  have ABC : (A∪B)∩C=U := by
    ext f
    simp only [A,B,C,edgeFaces,U,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,mem_star]
    tauto
  have fd (f:M.diagram.Face) : f∈U ↔ f.val=deep := by
    constructor
    · intro h
      obtain ⟨a,b,c⟩:=(Finset.mem_filter.mp h).2
      exact (f.eq_three_members H.distinct.1 H.distinct.2.1 H.distinct.2.2 a b c).trans H.names.symm
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm ▸ dx,h.symm ▸ dy,h.symm ▸ dz⟩
  have countU : U.card=if edgeCount D x y z=3 then 1 else 0 := by
    by_cases all:edgeCount D x y z=3
    · obtain ⟨f,eq⟩:=H.filled.mpr all
      have setEq : U={f} := by
        ext g
        rw [fd,Finset.mem_singleton,←eq,Subtype.ext_iff]
      rw [ite_eq_left all,setEq,Finset.card_singleton]
    · rw [ite_eq_right all,Finset.card_eq_zero]
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun f hf=>all (H.filled.mp ⟨f,(fd _).mp hf⟩))
  have budget : A.card+B.card+C.card=2*edgeCount D x y z := by
    change (edgeFaces M x y).card+(edgeFaces M x z).card+(edgeFaces M y z).card=_
    rw [cap dx dy H.distinct.1,cap dx dz H.distinct.2.1,cap dy dz H.distinct.2.2]
    unfold edgeCount
    split_ifs <;> decide
  have a:=Finset.card_union_add_card_inter A B
  have b:=Finset.card_union_add_card_inter (A∪B) C
  rw [AB,countU] at a
  rw [ABC,countU] at b
  change ((A∪B)∪C).card=4
  rcases H.connected with e|e <;> { rw [e] at a b budget; split_ifs at a b <;> omega }

variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
theorem partition {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) :
    (faces M.diagram.center Q)=((shellTriangles D)∪mixed M)∪inside M x y z := by
  classical
  have all {f:M.diagram.Face} {v:Fin M.diagram.m} (dv:v∈deep) (hv:v∈f.val) : f∈faces M.diagram.center Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D dv hv)⟩
  have dx : x∈deep:=by rw [H.names];simp
  have dy : y∈deep:=by rw [H.names];simp
  have dz : z∈deep:=by rw [H.names];simp
  ext f
  constructor
  · intro fcore
    by_cases empty:(f.val∩deep).card=0
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun v hv=>?_⟩
      by_contra outside
      have d: v∈deep:=Finset.mem_sdiff.mpr ⟨T.full ▸ (Finset.mem_filter.mp fcore).2 hv,outside⟩
      exact Finset.notMem_empty v ((Finset.card_eq_zero.mp empty) ▸ Finset.mem_inter.mpr ⟨hv,d⟩)
    by_cases single:(f.val∩deep).card=1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨fcore,single⟩))
    · obtain ⟨a,fa,b,fb,ne⟩:=Finset.one_lt_card.mp (show 1<(f.val∩deep).card by omega)
      obtain ⟨af,ad⟩:=Finset.mem_inter.mp fa
      obtain ⟨bf,bd⟩:=Finset.mem_inter.mp fb
      rw [H.names,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ad bd
      apply Finset.mem_union_right
      simp only [inside,edgeFaces,Finset.mem_union,Finset.mem_inter,mem_star]
      rcases ad with rfl|rfl|rfl <;> rcases bd with rfl|rfl|rfl <;> first | exact (ne rfl).elim | tauto
  · intro h
    rcases Finset.mem_union.mp h with outer|inner
    · rcases Finset.mem_union.mp outer with shells|one
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun v hv=>T.full.symm ▸ (Finset.mem_filter.mp ((Finset.mem_filter.mp shells).2 hv)).1⟩
      · exact (Finset.mem_filter.mp one).1
    · simp only [inside,edgeFaces,Finset.mem_union,Finset.mem_inter,mem_star] at inner
      rcases inner with (xy|xz)|yz
      · exact all dx xy.1
      · exact all dx xz.1
      · exact all dy yz.1

include T in
theorem count (hk:P.size=11) (x y z:Fin M.diagram.m) (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) (C:Chart M P hk) :
    (active M P hk).card+(shellTriangles D).card=11 := by
  classical
  have distinct:=H.distinct
  have names:=H.names
  have deepIn (f:M.diagram.Face) (hf:f∈inside M x y z) : 2≤(f.val∩deep).card := by
    simp only [inside,edgeFaces,Finset.mem_union,Finset.mem_inter,mem_star] at hf
    have m {a:Fin M.diagram.m} (a1:a=x ∨ a=y ∨ a=z) (mem:a∈f.val) : a∈f.val∩deep := by
      apply Finset.mem_inter.mpr
      rcases a1 with rfl|rfl|rfl <;> exact ⟨mem,by rw [names];simp⟩
    apply Finset.one_lt_card.mpr
    rcases hf with (⟨ax,ay⟩|⟨ax,az⟩)|⟨ay,az⟩
    · exact ⟨x,m (Or.inl rfl) ax,y,m (Or.inr (Or.inl rfl)) ay,distinct.1⟩
    · exact ⟨x,m (Or.inl rfl) ax,z,m (Or.inr (Or.inr rfl)) az,distinct.2.1⟩
    · exact ⟨y,m (Or.inr (Or.inl rfl)) ay,z,m (Or.inr (Or.inr rfl)) az,distinct.2.2⟩
  have shallow (f:M.diagram.Face) (hf:f∈shellTriangles D) : (f.val∩deep).card=0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun v h=>(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2
      ((Finset.mem_filter.mp hf).2 (Finset.mem_inter.mp h).1))
  have sep : Disjoint (shellTriangles D) (mixed M) := Finset.disjoint_left.mpr
    (fun f hs hm=>by have one:=(Finset.mem_filter.mp hm).2;have none:=shallow f hs;omega)
  have sep' : Disjoint (shellTriangles D∪mixed M) (inside M x y z) := Finset.disjoint_left.mpr (by
    intro f hs hi
    have two:=deepIn f hi
    rcases Finset.mem_union.mp hs with sh|mi
    · have zero:=shallow f sh;omega
    · have one:=(Finset.mem_filter.mp mi).2;omega)
  have all:=congrArg Finset.card (partition M P T H)
  have eq : faces M.diagram.center Q=layer D (interiorSites M.diagram.center) 3 := by ext f;simp only [faces,core_iff,T.full,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [eq,H.coreCount,Finset.card_union_of_disjoint sep',Finset.card_union_of_disjoint sep,four M H] at all
  have sz:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at sz
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => LongCells.SixPlain.Strips.Whole.digits R rev

include K in
theorem reject_four (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (hk : R.K=11) (fill : LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u) {j : ℕ} (hj : j<11)
    (G : DoubleFan M R (rev:=rev) hb j) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (LongCells.SixPlain.Strips.Whole.index R rev j))).card = 4)
    (i : Fin 125) (match' : Matches (chartAt i.val) W j 4 .plain) (zero : W[j]! = 0) : False := by
  obtain ⟨mw,mj,md,mk⟩ := match'
  obtain ⟨slots,raw,bills,patch,count,realL,realR⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Four.read i mk md (by rw [mw,mj]; exact zero)
  rw [mj] at slots
  rw [mw,mj] at raw bills patch count
  rw [mw] at realL realR
  let z := G.points M R K hb
  have collar := G.first M R K hb
  obtain ⟨L,inside⟩ := G.actual M R K hb hk hj
  have prices := partition_paid M R K hb (M.trace_initial.symm ▸ hn) hk z collar G.left L inside patch
    (by change (LongCells.SixPlain.Strips.Eleven.Supplement.Short.outerFaces W j).length+2=4; omega) degree (Or.inl rfl)
  have pre := G.shell M R K hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) (by rw [hk]; exact Nat.mod_lt _ (by decide))
  have atJ := G.shell M R K hb j (by omega)
  have post := G.shell M R K hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) (by rw [hk]; exact Nat.mod_lt _ (by decide))
  have mid : z (node 70) = placed M rev G.mid := rfl
  have left := cap_bill M G.left_mark pre atJ mid (show z (node 71) = witness M rev G.left from rfl)
  have right := cap_bill M G.right_mark mid atJ post (show z (node 72) = witness M rev G.right from rfl)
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
      change valuation z (formRod (leg (node 71) (node v))) ≤ 8*(optimalRadius M.count)^2
      rw [distance]
      push_cast
      linarith only [left.rods v hit]
    rcases List.mem_append.mp rest with legs₁ | side
    · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp legs₁
      simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
      change valuation z (formRod (leg (node 72) (node v))) ≤ 8*(optimalRadius M.count)^2
      rw [distance]
      push_cast
      linarith only [right.rods v hit]
    rw [List.mem_singleton] at side
    subst r
    obtain ⟨central,l,r⟩ := LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
    rcases slots with rfl | rfl
    · have back := LongCells.SixPlain.Strips.Windows.rotate_mark M G.right_mark
      change Mark (Classification.MinimumStress.original M).val rev G.right (V 35) (V 32) G.mid at back
      rw [l,central] at back
      have paid : OriginalRod M z rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod 70 32 35 33) :=
        .opposite 70 32 35 33 K.left (mark_directions M K.left.mark).1 back mid
          (post.trans (congrArg (placed M rev) central)) (atJ.trans (congrArg (placed M rev) l))
          ((collar _ (by decide)).trans rfl)
      exact paid.paid
    · have back := G.left_mark
      change Mark (Classification.MinimumStress.original M).val rev G.left (V 32) (V 36) G.mid at back
      rw [central,r] at back
      have paid : OriginalRod M z rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod 70 36 32 34) :=
        .opposite 70 36 32 34 K.right (mark_directions M K.right.mark).2 back mid
          (atJ.trans (congrArg (placed M rev) r)) (pre.trans (congrArg (placed M rev) central))
          ((collar _ (by decide)).trans rfl)
      have q := paid.paid
      change valuation z (formRod [(node 70,1),(node 36,-1),(node 32,-1),(node 34,1)]) ≤ _ at q
      change valuation z (formRod [(node 70,1),(node 32,-1),(node 36,-1),(node 34,1)]) ≤ _
      apply le_trans _ q
      dsimp only [valuation]
      rw [formRod,formRod,incidence_value,incidence_value]
      simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear]
      exact le_of_eq (by ring)
  · obtain ⟨q,seen,rfl⟩ := List.mem_map.mp area
    rw [bills] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact prices.1
    · exact prices.2

/-- In each surviving eleven-letter reading every unmarked shell vertex
has original degree at least five. Both possible inner-face counts for a
four-star have been excluded using the same ring and the same six roots. -/
theorem five_floor (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (s : Fin H.rim.K) (off : s ≠ H.rim.mark) :
    5 ≤ (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card := by
  let j := (LongCells.SixPlain.Strips.Whole.tour H.rim rev).symm s
  have atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j.val = s := by
    change LongCells.SixPlain.Strips.Whole.tour H.rim rev ⟨j.val % H.rim.K,_⟩ = s
    rw [show (⟨j.val % H.rim.K,_⟩ : Fin H.rim.K) = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    exact (LongCells.SixPlain.Strips.Whole.tour H.rim rev).apply_symm_apply s
  have away : j.val ≠ 4 := by intro eq; rw [eq,LongCells.SixPlain.Strips.Whole.mark_index] at atS; exact off atS.symm
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim b s
  have floor := interior_degree_at_least_four (((Classification.MinimumStress.original M).val).normalizedCover) (((Classification.MinimumStress.original M).val).prepared.private_points) (H.rim.shell s)
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (H.rim.interior s))
  by_contra! low
  have degree : (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card = 4 := by omega
  have many := at_least_two M hn hb S A two H hk rev word s off (by omega)
  obtain ⟨t⟩ := original M hn hb _ _ H.rim s
  have card := face_count H.rim s t
  have len : t.length=3 := by omega
  have width : (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[j.val]! = 0 := by
    rw [LongCells.SixPlain.Strips.Whole.slot_eq H.rim rev j.isLt,atS]
    omega
  have eligible : Kind.plain ∈ shellKinds (LongCells.SixPlain.Strips.Whole.digits H.rim rev) j.val 4 := by
    simp [shellKinds,width,away]
  obtain defer | ⟨i,found⟩ := shell_row word (by have := j.isLt; omega) (Or.inl rfl) eligible
  · cases defer.2.1
  obtain ⟨G,_⟩ := doubleFan M H.rim b hk (by have := j.isLt; omega) s atS t len
  obtain ⟨K,_⟩ := H.roots rev
  exact reject_four M H.rim K b hn hb S A two hk H.filling H.legs (by have := j.isLt; omega) G
    (by rw [atS]; exact degree) i found width

theorem original_census (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) :
    LongCells.SixPlain.Strips.Eleven.atDegree H.rim 4 = ∅ ∧
    (∀ s : Fin H.rim.K, s≠H.rim.mark → (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5 →
      H.rim.count s ≤ 1) ∧
    5 + (LongCells.SixPlain.Strips.Eleven.atDegree H.rim 5).card = LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) (H.rim.shell H.rim.mark) +
      ∑ u ∈ LongCells.SixPlain.Strips.Eleven.offMark H.rim, (LongCells.SixPlain.Strips.Eleven.valence (D:=(Classification.MinimumStress.original M).val) u - 6) := by
  have all : LongCells.SixPlain.Strips.Eleven.atDegree H.rim 4 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u member
    obtain ⟨off,four⟩ := Finset.mem_filter.mp member
    obtain ⟨different,interior⟩ := Finset.mem_erase.mp off
    change (neighbors (((Classification.MinimumStress.original M).val).center) u).card=4 at four
    by_cases shell : u ∈ shellSites (((Classification.MinimumStress.original M).val).center)
    · rw [← H.rim.shell_image] at shell
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp shell
      have away : s ≠ H.rim.mark := fun eq => different (congrArg H.rim.shell eq)
      have bound := five_floor M hn hb S A two H hk word s away
      omega
    · have deep : u∈deepSites (((Classification.MinimumStress.original M).val).center) := Finset.mem_sdiff.mpr ⟨interior,shell⟩
      obtain ⟨T⟩ := LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=rev)
      exact (LongCells.SixPlain.Strips.Eleven.Deep.original_degree M hn hb S A two H word T deep (by omega)).1 four
  have balance := LongCells.SixPlain.Strips.Eleven.euler_defect_identity H.rim (M.trace_initial.symm ▸ hn) (M.trace_initial.symm ▸ hb) hk
  refine ⟨all,?_,by simpa only [all,Finset.card_empty,Nat.mul_zero,Nat.add_zero] using balance⟩
  intro s off degree
  have inside := at_least_two M hn hb S A two H hk rev word s off (by omega)
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim (M.trace_initial.symm ▸ hb) s
  omega

theorem low_profile (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (C : MinimumCell M w) (h : C.band=.six) (two : C.inside=2) :
    ∃ H : FullReadings M C h, H.rim.K=11 ∧ ∃ dir : Bool,
      LongCells.SixPlain.Strips.Whole.digits H.rim dir ∈ LongCells.SixPlain.Strips.Inside.finalWords ∧ LongCells.SixPlain.Strips.Eleven.atDegree H.rim 4 = ∅ ∧
      ∃ (s : Fin H.rim.K) (t : Fan H.rim s), s≠H.rim.mark ∧ 3≤t.length ∧ t.length≤4 ∧
        t.length-1+H.rim.count s+2 = (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card ∧
        (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5 := by
  obtain ⟨H,hk,dir,word,s,t,off,lo,hi,eq,small⟩ := low M hn hb S A C h two
  have floor := five_floor M hn hb S A two H hk word s off
  exact ⟨H,hk,dir,word,(original_census M hn hb S A two H hk word).1,s,t,off,lo,hi,eq,by omega⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ThreeEdge.Price
open Classification.ShortSeparator
open Classification.ShortCaps (RodPrice)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports (scale)
open scoped BigOperators
noncomputable section

structure Row where
  span : ℕ
  t : ℚ
  tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff
  endpoint : ℚ
  floor : ℚ

def row : Fin 4→Row :=
  ![⟨2,0.57735025497,⟨12.240386984,2.9414124403,0⟩,-4.238829487477056,31.49⟩,
    ⟨3,0.50346492677,⟨12.002082792,2.8479974665,0⟩,-6.707327500869728,31.68⟩,
    ⟨4,0.326614597802,⟨12.481575126,3.0363247834,0⟩,-7.653135725681184,34.335⟩,
    ⟨5,0.171331683096,⟨14.088147978,3.6768431562,0⟩,-4.993151246801952,43.080⟩]

def Row.coeff (r : Row) := (1-3*r.t^2)/(4*r.t*(3-r.t^2))
def Row.rod (r : Row) : RodPrice := ⟨r.span,0,0⟩

def leaf (r : Row) (l u : ℚ) : Bool :=
  let c := r.rod.cosUpper l
  let b := Classification.AngleSupport.lowerRoot c 21 0 c
  let z := 2*b*sine l
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
    scale*(r.tariff.m*u+r.endpoint)≤2*b^2*sine l*cosine u + 2*r.coeff*z^2))

def check (r : Row) : ℕ→ℚ→ℚ→Bool
  | 0,l,u => leaf r l u
  | n+1,l,u => leaf r l u || (check r n l ((l+u)/2) && check r n ((l+u)/2) u)

theorem all_checked (j:Fin 4) : check (row j) 22 0 2=true := by revert j; native_decide

theorem all_ordinary (j:Fin 4) :
    Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=(row j).tariff) 30 true ⟨0,32768,0,32768⟩=true := by
  revert j; native_decide

theorem params (j:Fin 4) : (row j).span=j.val+2 ∧ 0<(row j).t ∧ 0≤(row j).coeff ∧
    0<(row j).tariff.m ∧ (row j).tariff.angle=0 := by fin_cases j <;> simp only [row,Row.coeff] <;> norm_num

private theorem leaf_sound (r : Row) {d x K C : ℝ} (G : Geometry r.rod d x K C) (good : 0≤r.coeff) (rate:0<r.tariff.m)
    {l u : ℚ} (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (ok : leaf r l u=true) :
    (scale:ℝ)*((r.tariff.m:ℝ)*d+(r.endpoint:ℝ))≤C+2*(r.coeff:ℝ)*x^2 := by
  let c:=r.rod.cosUpper l
  let b:=Classification.AngleSupport.lowerRoot c 21 0 c
  let z:=2*b*sine l
  have rr:=lower_radius r.rod G.nonneg l0 dl (du.trans (Rat.cast_le.mpr hi)) G.foot
  have choice : c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
      scale*(r.tariff.m*u+r.endpoint)≤2*b^2*sine l*cosine u+2*r.coeff*z^2) := of_decide_eq_true ok
  obtain ⟨b0,bc,st,floor⟩ := choice.resolve_left rr.1
  have bh:=rr.2 bc st
  have bn : (0:ℝ)≤(b:ℝ) := Rat.cast_nonneg.mpr b0
  have sn : 0≤(sine l:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have cn : 0≤(cosine u:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  obtain ⟨hs,hc⟩ := half_angles l0 hi dl du
  have product := mul_le_mul (mul_le_mul (pow_le_pow_left₀ bn bh 2) hs sn (sq_nonneg G.h))
    hc cn (mul_nonneg (sq_nonneg G.h) (sn.trans hs))
  have chord : (z:ℝ)≤x := by
    dsimp [z];push_cast
    linarith only [G.chord,mul_le_mul bh hs sn G.nonneg]
  have zp : 0≤(z:ℝ) := Rat.cast_nonneg.mpr (by dsimp [z]; exact mul_nonneg (by positivity) (le_max_left _ _))
  have tax:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp chord 2) (Rat.cast_nonneg.mpr good)
  have paid : (scale:ℝ)*((r.tariff.m:ℝ)*(u:ℝ)+(r.endpoint:ℝ))≤
      2*(b:ℝ)^2*(sine l:ℝ)*(cosine u:ℝ)+2*(r.coeff:ℝ)*(z:ℝ)^2 := by exact_mod_cast floor
  have posSlope : 0≤(scale:ℝ)*(r.tariff.m:ℝ) := by exact_mod_cast (show (0:ℚ)≤scale*r.tariff.m from mul_nonneg (by norm_num [scale,upperRadiusQ]) rate.le)
  linarith only [paid,product,tax,G.cross_eq,mul_le_mul_of_nonneg_left du posSlope]

private theorem interval (r : Row) {d x K C : ℝ} (G : Geometry r.rod d x K C) (good : 0≤r.coeff) (rate:0<r.tariff.m)
    (n : ℕ) {l u : ℚ} (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (ok : check r n l u=true) :
    (scale:ℝ)*((r.tariff.m:ℝ)*d+(r.endpoint:ℝ))≤C+2*(r.coeff:ℝ)*x^2 := by
  induction n generalizing l u with
  | zero => exact leaf_sound r G good rate l0 hi dl du ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with hit|split
    · exact leaf_sound r G good rate l0 hi dl du hit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp split
    have lu := Rat.cast_le.mp (dl.trans du)
    by_cases h : d≤(((l+u)/2:ℚ):ℝ)
    · exact ih l0 (by linarith) dl h left
    · exact ih (by linarith) hi (le_of_not_ge h) du right

variable {n:ℕ} {R:ℝ} (D:RadialStrictVoronoiCover n R) (hU:D.rho<upperRadius)

include hU in
theorem endpoint (j:Fin 4) {i:Fin D.B} (P:Chain D i (path D i (row j).span)) :
    let a:=point D i 0
    let b:=point D i (row j).span
    (scale:ℝ)*(((row j).tariff.m:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b+((row j).endpoint:ℝ))≤
      cross a b+2*((row j).coeff:ℝ)*sqDist a b := by
  let r:=row j
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (path D i r.span))
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  have prm:=params j
  have range : 1≤r.span ∧ r.span≤9 := by dsimp only [r];rw [prm.1];omega
  have geom : Geometry r.rod d (length (vsub b a)) K (cross a b) :=
    physical_price D P hU range _ rfl
  have nonneg:= (footprint D P hU range).1
  have upper:=endpoint_angle D P hU
  have limit:=interval r geom prm.2.2.1 prm.2.2.2.1 22 (by norm_num) (by norm_num)
    (by rw [Rat.cast_zero]; change (0:ℝ)≤DiskCovering.Geometry.Basic.SignedAngle.value a b; dsimp only [a,b]; simpa only [point,Classification.ShortSeparator.path,Function.iterate_zero,id_eq] using nonneg)
    (by change d≤(2:ℝ); exact (abs_lt.mp upper).2.le) (all_checked j)
  have chord : (length (vsub b a))^2=sqDist a b := by rw [length_sq];dsimp only [sqNorm,sqDist,vsub];ring
  rw [chord] at limit
  exact limit

include hU in
theorem edge (j:Fin 4) (i:Fin D.B) :
    ((row j).tariff.m:ℝ)*Classification.ShortCaps.edgeTurn D i-((row j).tariff.b:ℝ)≤
      Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
  have h:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true (row j).tariff (by rw [(params j).2.2.2.2])
    (params j).2.2.2.1 (all_ordinary j) (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
  simpa only [(params j).2.2.2.2,Rat.cast_zero,Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using h

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenFaces
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.FourCensus (onFace multiplicity core count triangleNumber edgeNumber graph pair graphAt)
open scoped Classical BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "deep" => deepSites M.diagram.center
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

def inner := (faces M.diagram.center Q).filter fun f=>2≤(f.val∩deep).card

private theorem graph_lookup : ∀ (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (k:Fin 6),
    graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) (pair k).1 (pair k).2=DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t k := by decide

private theorem euler_row : ∀t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind,triangleNumber (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t)+3=edgeNumber (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) := by decide

private theorem mass {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:Fin 4 ↪ Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M t v) (f:M.diagram.Face) :
    multiplicity (onFace D v f)=(f.val∩deep).card := by
  let A:=Finset.univ.filter (fun i=>v i∈f.val)
  have eq:A.image v=f.val∩deep := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    · intro h
      obtain ⟨fa,da⟩:=Finset.mem_inter.mp h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (H.labels.symm ▸ da)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fa⟩,rfl⟩
  rw [←eq,Finset.card_image_of_injective _ v.injective]
  unfold B15.PositiveCells.FourCensus.multiplicity B15.PositiveCells.FourCensus.onFace
  simp only [A,Finset.card_filter,decide_eq_true_eq]

include T in
private theorem core_eq : core D=faces M.diagram.center Q := by
  ext f
  simp only [core,core_iff,faces,T.full,Finset.mem_filter,Finset.mem_univ,true_and]

include T in
private theorem shallow (f:M.diagram.Face) : f∈shellTriangles D ↔ f∈faces M.diagram.center Q ∧ (f.val∩deep).card=0 := by
  constructor
  · intro h
    have shells:=(Finset.mem_filter.mp h).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi=>T.full.symm ▸ (Finset.mem_filter.mp (shells hi)).1⟩,
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro i hi
    obtain ⟨iF,iD⟩:=Finset.mem_inter.mp hi
    exact (Finset.mem_sdiff.mp iD).2 (shells iF)
  · rintro ⟨h,z⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i hi
    by_contra no
    have iD:i∈deep:=Finset.mem_sdiff.mpr ⟨T.full ▸ (Finset.mem_filter.mp h).2 hi,no⟩
    exact Finset.notMem_empty i ((Finset.card_eq_zero.mp z) ▸ Finset.mem_inter.mpr ⟨hi,iD⟩)

include T in
theorem partition :
    faces M.diagram.center Q=(shellTriangles D∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)∪inner M := by
  ext f
  simp only [Finset.mem_union,shallow M P T,DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed,inner,Finset.mem_filter]
  constructor
  · intro h
    by_cases z:(f.val∩deep).card=0
    · exact Or.inl (Or.inl ⟨h,z⟩)
    by_cases one:(f.val∩deep).card=1
    · exact Or.inl (Or.inr ⟨h,one⟩)
    · exact Or.inr ⟨h,by omega⟩
  · rintro ((⟨h,_⟩|⟨h,_⟩)|⟨h,_⟩) <;> exact h

include T hk in
/-- The four original deep vertices occupy exactly six central faces. The
sixteen triangles split as SSS, DSS in bijection with the active shells,
and the DDS or DDD triangles on the actual deep edges. -/
theorem counts {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:Fin 4 ↪ Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M t v) (C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk) :
    (inner M).card=6 ∧ (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk).card+(shellTriangles D).card=10 ∧
    (∑i,(neighbors M.diagram.center (v i)).card)+(shellTriangles D).card=19+edgeNumber (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) := by
  have de (i:Fin 4) : v i∈deep:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have g:graph D v=DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [graph,decide_eq_true_eq,B15.PositiveCells.FourCensus.edges,Finset.mem_filter,Finset.mem_univ,true_and,
      H.adjacent,graph_lookup]
  have E:edgeNumber (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t)=(B15.PositiveCells.FourCensus.edges D v).card:=by
    rw [←g];simp only [edgeNumber,graph,decide_eq_true_eq,←Finset.card_filter];simp
  have tri:=B15.PositiveCells.FourCensus.triangle_count D v de
  rw [g] at tri
  have edges:=euler_row t
  have c0:count D v 0=(shellTriangles D).card:=by
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter,mass M H,shallow M P T,core_eq M P T]
  have c1:count D v 1=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card:=by
    apply congrArg Finset.card
    ext f
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed,Finset.mem_filter,mass M H,core_eq M P T]
  have size:(core D).card=16:=by
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central_size M P T
    rw [DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central,Finset.card_image_of_injective _ (Classification.OriginalMarks.no_duplicate_face M P T.marked.shape)] at h
    rw [core_eq M P T];omega
  have bal:=B15.PositiveCells.FourCensus.balance D v de
  have inc:=B15.PositiveCells.FourCensus.ledger D v de
  rw [size,c0,c1,←tri,←E] at bal
  rw [size,c0,←tri,←E] at inc
  have act:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at act
  have dis:Disjoint (shellTriangles D) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M):=Finset.disjoint_left.mpr (by
    intro f sh mix
    have z:=((shallow M P T f).mp sh).2
    have o:=(Finset.mem_filter.mp mix).2
    omega)
  have dis':Disjoint (shellTriangles D∪DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M) (inner M):=Finset.disjoint_left.mpr (by
    intro f h hi
    have two:=(Finset.mem_filter.mp hi).2
    rcases Finset.mem_union.mp h with sh|mi
    · have z:=((shallow M P T f).mp sh).2;omega
    · have o:=(Finset.mem_filter.mp mi).2;omega)
  have all:=congrArg Finset.card (partition M P T)
  rw [←core_eq M P T,size,Finset.card_union_of_disjoint dis',Finset.card_union_of_disjoint dis] at all
  exact ⟨by omega,by omega,by omega⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenFaces
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped BigOperators
noncomputable section

abbrev I := Fin 12
abbrev Band := I × I

def owns (s : Band) (k : I) : Bool := decide ((k-s.1).val<s.2.val)
def bands (A : Finset I) := (Finset.univ : Finset Band).filter fun s=>
  decide (1≤s.2.val ∧ s.2.val≤3 ∧ s.1∈A ∧ s.1+s.2∈A ∧ ∀ j∈middle s.2,s.1+j∉A)

private theorem criteria (A : Finset I) (s : Band) :
    s∈bands A ↔ 1≤s.2.val ∧ s.2.val≤3 ∧ s.1∈A ∧ s.1+s.2∈A ∧ ∀ j∈middle s.2,s.1+j∉A := by
  simp only [bands,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]

private theorem once {A : Finset I} {u v : Band} (U : u∈bands A) (V : v∈bands A) (s : u.1=v.1) : u=v := by
  obtain ⟨_,_,_,eu,midU⟩:=(criteria A u).mp U
  obtain ⟨_,_,_,ev,midV⟩:=(criteria A v).mp V
  have positive := ((criteria A u).mp U).1
  have positive' := ((criteria A v).mp V).1
  apply Prod.ext s
  apply Fin.ext
  by_contra no
  rcases lt_or_gt_of_ne no with lt|gt
  · exact midV u.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,lt⟩) (s ▸ eu)
  · exact midU v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,gt⟩) (s.symm ▸ ev)

def tile (A : Finset I) : Bool :=
  let B:=bands A
  decide (A.Nonempty → B.image Prod.fst=A →
    (∑ s∈B,s.2.val)=12 ∧
    (∀ i : I,(B.filter (fun s=>owns s i)).card=1) ∧
    (B.filter (fun s=>s.2.val=2)).card+2*(B.filter (fun s=>s.2.val=3)).card+B.card=12)

set_option maxRecDepth 100000 in
private theorem circle : (Finset.univ : Finset I).powerset.checkAll tile =true := by
  native_decide

private theorem tile_order {A : Finset I} (nonempty : A.Nonempty) (hits : (bands A).image Prod.fst=A) :
    (∑ s∈bands A,s.2.val)=12 ∧
      (∀ i : I,((bands A).filter (fun s=>owns s i)).card=1) ∧
      ((bands A).filter (fun s=>s.2.val=2)).card+2*((bands A).filter (fun s=>s.2.val=3)).card+
        (bands A).card=12 :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp circle A (Finset.mem_powerset.mpr (Finset.subset_univ _))) nonempty hits

private theorem switch_side : ∀ u v : Band,∀ i : I, 1≤u.2.val → u.2.val≤3 →
    1≤v.2.val → v.2.val≤3 → owns u i=true → owns v (i-1)=true →
    owns u (i-1)=false → owns v i=false → u.1=i ∧ v.1+v.2=i := by
  rintro ⟨u1, u2⟩ ⟨v1, v2⟩ i hu1 hu2 hv1 hv2 hui hvi1 hui1 hvi
  simp only [owns, decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hui hvi1 hui1 hvi
  have hs : ∀ a b : Fin 12, (a - b).val = (a.val + 12 - b.val) % 12 := fun a b => by
    have := a.isLt; have := b.isLt; simp [Fin.sub_def]; omega
  have ha : ∀ a b : Fin 12, (a + b).val = (a.val + b.val) % 12 := fun a b => rfl
  have h1 : (1 : Fin 12).val = 1 := rfl
  rw [hs, hs, h1] at hui1 hvi1
  rw [hs] at hui hvi
  have := u1.isLt; have := u2.isLt; have := v1.isLt; have := v2.isLt; have := i.isLt
  constructor <;> apply Fin.ext <;> simp only [ha] <;> omega

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)

def band (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) : Band := ((C.row f).start,(C.row f).gap)
def red := Finset.univ.filter (fun i : I=>∃ f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S),(C.row f).deep=S.x ∧ owns (band M P hk S C f) i=true)

theorem member (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) : band M P hk S C f∈bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) :=
  (criteria _ _).mpr ⟨(C.row f).width.1,(C.row f).width.2,(C.row f).from_active,(C.row f).to_active,(C.row f).between⟩

theorem all_bands : Finset.univ.image (band M P hk S C)=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) := by
  apply Finset.Subset.antisymm
  · intro b hit
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hit
    exact member M P hk S C f
  · intro b h
    have atStart:=((criteria _ b).mp h).2.2.1
    rw [←C.starts] at atStart
    obtain ⟨f,_,s⟩:=Finset.mem_image.mp atStart
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,once (member M P hk S C f) h s⟩

theorem bi : Function.Injective (band M P hk S C) := fun _ _ e=>C.distinct (congrArg Prod.fst e)

include T C in
/-- The true DSS triangles partition the twelve raw rim edges. A two-step
gap contributes one original SSS, a three-step gap contributes two, and
at most one three-step gap occurs in the entire central disk. -/
theorem census (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)
    (∑ s∈B,s.2.val)=12 ∧ (∀ i:I,(B.filter (fun s=>owns s i)).card=1) ∧
      (B.filter (fun s=>s.2.val=2)).card+2*(B.filter (fun s=>s.2.val=3)).card=(shellTriangles D).card ∧
      (B.filter (fun s=>s.2.val=3)).card≤1 := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let B:=bands A
  have all:=all_bands M P hk S C
  have hits : B.image Prod.fst=A := by
    change (bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)).image Prod.fst=_
    rw [←all,Finset.image_image];exact C.starts
  have card : B.card=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S).card := by
    rw [show B=Finset.univ.image (band M P hk S C) from all.symm,Finset.card_image_of_injective _ (bi M P hk S C),
      Finset.card_univ,Fintype.card_coe]
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.at_most_six M P T hk hm hb
  have numbers:=C.count
  have nonemptyB : B.Nonempty := Finset.card_pos.mp (by omega)
  have nonemptyA : A.Nonempty := hits ▸ nonemptyB.image Prod.fst
  obtain ⟨widths,cover,sum⟩:=tile_order nonemptyA hits
  refine ⟨widths,cover,by dsimp only [B,A] at sum card; omega,?_⟩
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨uB,ku⟩:=Finset.mem_filter.mp hu
  obtain ⟨vB,kv⟩:=Finset.mem_filter.mp hv
  have chord (s : Band) (h : s∈B) (k : s.2.val=3) : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk s.1 := by
    have h' : s∈bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) := h
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp (all.symm ▸ h')
    have pos:=(C.row f).labels
    have eq : (C.row f).gap=3 := Fin.ext (by rw [show (3 : I).val = 3 from rfl]; exact (congrArg (fun a : Band=>a.2.val) e).trans k)
    have start : (C.row f).start=s.1 := congrArg Prod.fst e
    apply Classification.NineShellEars.face_adjacent D f.val ((vertex_inj M P hk s.1).ne (by decide : (0:I)≠3))
    · rw [pos,start,eq];simp
    · rw [pos,start,eq];simp
  exact once uB vB (DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.unique M P T hk hm hb (chord u uB ku) (chord v vB kv))

include T in
/-- The true deep assignment of the active gaps is a single cyclic interval
in the original twelve-shell order. Every color change is one of the two
actual common deep ports. -/
theorem two_fans (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc (red M P hk S C) ∧
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes (red M P hk S C)).image (site M P hk)⊆{S.z,S.w} := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S
  let B:=bands A
  let color:=red M P hk S C
  let row:=band M P hk S C
  have all:=all_bands M P hk S C
  have each : ∀i : I,(B.filter (fun s=>owns s i)).card=1 := (census M P T hk S C hm hb).2.1
  have owner (i : I) : ∃ f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S),owns (row f) i=true := by
    obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<(B.filter (fun r=>owns r i)).card by rw [each];decide)
    obtain ⟨inB,pay⟩:=Finset.mem_filter.mp hs
    have inB' : s∈bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) := inB
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp (all.symm ▸ inB')
    exact ⟨f,by change owns (band M P hk S C f) i = true; rw [e]; exact pay⟩
  have uniq (i : I) (f g : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) (fx : owns (row f) i=true) (gx : owns (row g) i=true) : f=g :=
    bi M P hk S C (Finset.card_le_one.mp (each i).le _
      (Finset.mem_filter.mpr ⟨member M P hk S C f,fx⟩) _ (Finset.mem_filter.mpr ⟨member M P hk S C g,gx⟩))
  have classifies (i : I) (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) (fp : owns (row f) i=true) : i∈color ↔ (C.row f).deep=S.x := by
    constructor
    · intro good
      obtain ⟨g,d,gp⟩:=(Finset.mem_filter.mp good).2
      exact (uniq i g f gp fp) ▸ d
    · intro d
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,d,fp⟩
  have ports : (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes color).image (site M P hk)⊆{S.z,S.w} := by
    intro x hx
    obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp hx
    have flip:=(Finset.mem_filter.mp h).2
    obtain ⟨f,fp⟩:=owner i
    obtain ⟨g,gp⟩:=owner (i-1)
    have different : f≠g := by
      rintro rfl
      exact flip ((classifies i f fp).trans (classifies (i-1) f gp).symm)
    have negative (u v : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) (uv : u≠v) (t : I) (p : owns (row v) t=true) : owns (row u) t=false := by
      cases e:owns (row u) t
      · rfl
      · exact (uv (uniq t u v e p)).elim
    obtain ⟨first,last⟩:=switch_side (row f) (row g) i (C.row f).width.1 (C.row f).width.2
      (C.row g).width.1 (C.row g).width.2 fp gp (negative f g different (i-1) gp) (negative g f different.symm i fp)
    have spoke (v : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) (p : site M P hk i∈v.val.val) : VoronoiAdjacent M.diagram.center (C.row v).deep (site M P hk i) := by
      have mid : (C.row v).deep∉shellSites M.diagram.center := (C.row v).deep_eq.elim
        (fun e=>e.symm ▸ (deep_not_shell S).1) (fun e=>e.symm ▸ (deep_not_shell S).2)
      exact Classification.NineShellEars.face_adjacent D v.val (fun e=>mid (e.symm ▸ site_mem M P hk i)) (by rw [(C.row v).labels];simp) p
    have a:=spoke f (by
      change (C.row f).start=i at first
      rw [(C.row f).labels,←first];simp [vertex])
    have b:=spoke g (by
      change (C.row g).start+(C.row g).gap=i at last
      rw [(C.row g).labels,←last];simp [vertex])
    have colors : (C.row f).deep≠(C.row g).deep := by
      intro eq
      exact flip ((classifies i f fp).trans (eq.symm ▸ (classifies (i-1) g gp).symm))
    have shared : VoronoiAdjacent M.diagram.center S.x (site M P hk i) ∧ VoronoiAdjacent M.diagram.center S.y (site M P hk i) := by
      rcases (C.row f).deep_eq with l|r <;> rcases (C.row g).deep_eq with l'|r'
      · exact (colors (l.trans l'.symm)).elim
      · exact ⟨l ▸ a,r' ▸ b⟩
      · exact ⟨l' ▸ b,r ▸ a⟩
      · exact (colors (r.trans r'.symm)).elim
    exact Finset.mem_insert.mpr (((common_iff S _).mp shared).imp_right (fun h=>Finset.mem_singleton.mpr h))
  have size:=Finset.card_le_card ports
  have inj : Function.Injective (site M P hk) := fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  rw [Finset.card_image_of_injective _ inj,Finset.card_pair S.zw] at size
  exact ⟨DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc_of_changes color size,ports⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder
end
