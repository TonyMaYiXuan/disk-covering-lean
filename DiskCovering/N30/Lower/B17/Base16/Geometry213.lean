module

public import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry027
meta import DiskCovering.N30.Lower.B17.Base16.Geometry184
public import DiskCovering.N30.Lower.B17.Base16.Geometry211
meta import DiskCovering.N30.Lower.B17.Base16.Geometry211
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram
open scoped BigOperators

private theorem shell_range : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.publicForm (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm 11) = true := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r₀" => optimalRadius M.count

/-- A single coordinate assignment and a duplicate-free list of actual faces.
The marks on their three labels include the orientation in this rim reading. -/
structure RealFaces (z : Site → Point) (rev : Bool) (ts : List Tri) where
  site : ℕ → Fin (((Classification.MinimumStress.original M).val).m)
  face : Tri → (((Classification.MinimumStress.original M).val).Face)
  marks : ∀ t ∈ ts, Mark (Classification.MinimumStress.original M).val rev (face t) (site t.1) (site t.2.1) (site t.2.2)
  points : ∀ t ∈ ts, ∀ v ∈ corners t, z (node v) = placed M rev (site v)
  distinct : (ts.map face).Nodup

variable {M}

def RealFaces.selected {z rev ts} (L : RealFaces M z rev ts) : Finset (((Classification.MinimumStress.original M).val).Face) :=
  (ts.map L.face).toFinset

theorem RealFaces.value {z rev ts} (L : RealFaces M z rev ts) :
    valuation z (ts.flatMap triangle) = 8 * ∑ f ∈ L.selected, B15.PositiveCells.OriginalRows.originalArea M f := by
  have one (t : Tri) (ht : t ∈ ts) :
      valuation z (triangle t) = 8 * B15.PositiveCells.OriginalRows.originalArea M (L.face t) := by
    rcases t with ⟨a,b,c⟩
    have source := source_area M (L.marks _ ht)
    rw [triangle_value, L.points _ ht a (by simp [corners]),
      L.points _ ht b (by simp [corners]), L.points _ ht c (by simp [corners])]
    linarith only [source]
  rw [sum_value, Finset.mul_sum, RealFaces.selected, List.sum_toFinset _ L.distinct, List.map_map]
  exact congrArg List.sum (List.map_congr_left one)

theorem RealFaces.star_paid {z rev ts} (L : RealFaces M z rev ts) (u : Fin (((Classification.MinimumStress.original M).val).m))
    (hi : u ∈ (((Classification.MinimumStress.original M).val).interiorSites)) (complete : L.selected = DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u) {d : ℕ}
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) u).card = d) (small : d = 4 ∨ d = 5) :
    Fits z r₀ (FaceBill.charge ⟨false, ts, if d = 4 then 4 else 5 * triCap - 27/100⟩) := by
  simp only [Fits,FaceBill.charge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  rw [L.value, complete]
  rcases small with rfl | rfl
  · have h := four_limit M u hi degree
    rw [ite_eq_left rfl]
    push_cast
    nlinarith only [h]
  · have h := charged_star M hi degree.le
    rw [(star_card (((Classification.MinimumStress.original M).val).normalizedCover) (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi)).trans degree,
      ite_eq_right (by omega : (neighbors (((Classification.MinimumStress.original M).val).center) u).card ≠ 4)] at h
    rw [ite_eq_right (by decide : ¬(5 : ℕ) = 4)]
    push_cast at h ⊢
    nlinarith only [h]

variable (M)
variable {w : Leg ((Classification.MinimumStress.original M).val) → ℝ} {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)

/-- For every displayed complement, subtract each listed face once from the
true central flux. This also applies to the nontrivial 11- and 13-face
regions of the Euler equality branch. -/
theorem complement_paid {z : Site → Point} {ts : List Tri} (L : RealFaces M z rev ts)
    (hk : R.K = 11) (hn : (((Classification.MinimumStress.original M).val).m) = 30)
    (collar : ∀ u : Site, u.val < 70 → z u = DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb u)
    (inner : L.selected ⊆ Finset.univ \ collarSet R) (rate : ℚ)
    (bound : (∑ e ∈ (Finset.univ \ collarSet R) \ L.selected, B15.PositiveCells.OriginalRows.originalArea M e)
      ≤ (rate : ℝ) * r₀^2) : Fits z r₀ (FaceBill.charge ⟨true, ts, rate⟩) := by
  have copied : valuation z (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm 11) = 4 * ∑ s, shellCross M R s := by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.copy_form collar shell_range, ← hk]
    exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_value M R K hb
  have ledger := (inner_ledger M R hb hn).1
  have split := Finset.sum_sdiff inner (f := B15.PositiveCells.OriginalRows.originalArea M)
  simp only [Fits,FaceBill.charge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
  change value _ (Energy.Graph.Physical.coords z) ≤ _
  rw [value_append, neg, value_scale, Int.cast_neg, Int.cast_one]
  change valuation z (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellForm 11) + -1 * valuation z (ts.flatMap triangle) ≤ _
  rw [L.value, copied]
  nlinarith only [ledger, split, bound]

theorem region_cap (region : Finset (((Classification.MinimumStress.original M).val).Face)) :
    (∑ f ∈ region, B15.PositiveCells.OriginalRows.originalArea M f) ≤
      (region.card : ℝ) * (triCap : ℝ) * r₀^2 := by
  have bound := Finset.sum_le_sum (s := region) (fun f _ =>
    (B15.PositiveCells.OriginalRows.face_upper_precise M f).trans (mul_le_mul_of_nonneg_right
      (by norm_num [B15.Annulus.tri,triCap] : (B15.Annulus.tri : ℝ) ≤ (triCap : ℝ)) (sq_nonneg _)))
  rw [Finset.sum_const, nsmul_eq_mul] at bound
  exact bound.trans_eq (mul_assoc _ _ _).symm

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixWord
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B16.StarFaceGeometry B15.PositiveCells.ShellFan
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips Individual.CyclicPlacement
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def tour (a : Fin P.size) (b : Bool) (j : ℕ) : Fin P.size :=
  ((if b then (finRotate P.size).symm else finRotate P.size)^[j]) a

def read (a : Fin P.size) (b : Bool) : List ℕ :=
  (List.range P.size).map (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full (tour M P a b j))

def HasLow {n : ℕ} (G : RadialStrictVoronoiCover n radius) : Prop :=
  ∃ z∈deepSites G.center,(neighbors G.center z).card≤5

/-- The low nonmarked shell and the three-port root both belong to the
ordered original patch. The census includes all fourteen original nonowners. -/
def ShellCensus : Prop :=
  (∃ i j : Fin P.size,i≠j ∧ DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full i=3 ∧
    (neighbors M.diagram.center (P.vertex j)).card≤5) ∧
  (∑u∈M.diagram.interiorSites,(neighbors M.diagram.center u).card)=83

def Possible : Prop := ShellCensus M P full ∧ ∃ (a : Fin P.size) (rev : Bool),
  read M P full a rev∈LongCells.SixPlain.Strips.Inside.finalWords ∧
  (HasLow D → read M P full a rev∈LongCells.SixPlain.Strips.Inside.finalWords.take 2)

variable {a : Fin M.diagram.B} {x : Fin M.diagram.m} (R : Ring M.diagram a x)

include full in
theorem tip_edge (s : Fin R.K) :
    ∃ i : Fin P.size,P.vertex i=R.shell s ∧ P.vertex (finRotate P.size i)=R.shell (following R s) := by
  let f:=tipFace R s
  have count : (f.val∩originalBlock M.root).card=2 := by rw [full];exact LongCells.SixPlain.Strips.Eleven.flank_count R s
  obtain ⟨i,face⟩:=(two_iff_rim M P full f).mp count
  have either (v : Fin R.K) (inside : R.shell v∈f.val) :
      P.vertex i=R.shell v ∨ P.vertex (finRotate P.size i)=R.shell v := by
    rw [face,P.outside_vertices,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at inside
    have no : R.shell v≠P.support i:=fun e=>(mem_interiorSites.mp (R.interior v)) (by rw [e];exact P.support_outer i)
    rcases inside with eq|eq|eq
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm
    · exact (no eq).elim
  have left:=either s (by change R.shell s∈(tipFace R s).val;rw [tip_tags];simp)
  have right:=either (following R s) (by change R.shell (following R s)∈(tipFace R s).val;rw [tip_tags];simp)
  have ne:=distinct_next R s
  rcases left with l|l <;> rcases right with r|r
  · exact (ne (l.symm.trans r)).elim
  · exact ⟨i,l,r⟩
  · have rev : (R.shell (following R s),R.shell s)∈directedEdges (positiveTriangle f) :=
      (Classical.choose_spec (R.sso s)).2
    rw [←l,←r,face] at rev
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse M.diagram.normalizedCover _ (P.outside_edge i) rev).elim
  · exact (ne (l.symm.trans r)).elim

private theorem count_at (hn : M.diagram.m=30) (hb : M.diagram.B=16) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    (s : Fin R.K) (i : Fin P.size) (hit : P.vertex i=R.shell s) :
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full i=R.count s := by
  have B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn.le (show Classification.B17Profile.Outer.SeventeenProfile.ears D≤1 by omega)
  have eq : exterior M (P.vertex i)=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (R.shell s)∩collarSet R := by
    ext f
    have collar : f∈collarSet R ↔ ¬f.val⊆originalBlock M.root := by
      constructor
      · intro used sub
        have fsub : f.val⊆M.diagram.interiorSites:=by
          change f.val⊆interiorSites M.diagram.center
          rw [←full];exact sub
        have hi : f∈layer D M.diagram.interiorSites 3 := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by rw [Finset.inter_eq_left.mpr fsub,f.card]⟩
        have outside : f∈Finset.univ \ collarSet R := (LongCells.SixPlain.Strips.Eleven.pure_faces R hn hb).symm ▸ hi
        exact (Finset.mem_sdiff.mp outside).2 used
      · intro non
        by_contra notUsed
        exact non (full.symm ▸ LongCells.SixPlain.Strips.Eleven.inner_vertices R hn hb notUsed)
    simp only [exterior,Finset.mem_filter,Finset.mem_univ,true_and,hit,Finset.mem_inter,DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star,collar,and_comm]
  rw [show DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full i=width M P full i from
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P full B zero i _ le_rfl,width_faces M P full,eq,LongCells.SixPlain.Strips.Eleven.exterior_exact,
    LongCells.SixPlain.Strips.Eleven.exterior_count R hb,Nat.add_sub_cancel]

/-- The rim read by the six-rod classifier is an oriented reading of the
same shell. The two readings agree on all site labels and fan lengths. -/
theorem «matches» (hn : M.diagram.m=30) (hb : M.diagram.B=16) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0) (rev : Bool) :
    ∃ start : Fin P.size,read M P full start rev=LongCells.SixPlain.Strips.Whole.digits R rev := by
  choose f left right using tip_edge M P full R
  have successor (s : Fin R.K) : f (following R s)=finRotate P.size (f s) :=
    P.vertex.injective ((left _).trans (right s).symm)
  let atIndex:=fun j=>f (LongCells.SixPlain.Strips.Whole.index R rev j)
  have move (j : ℕ) : atIndex (j+1)=(if rev then (finRotate P.size).symm else finRotate P.size) (atIndex j) := by
    have rel:=LongCells.SixPlain.Strips.Whole.iterates R rev j
    cases rev
    · simp only [Bool.false_eq_true,ite_false] at rel ⊢
      exact (congrArg f rel).trans (successor _)
    · simp only [ite_true] at rel ⊢
      apply (finRotate P.size).injective
      rw [Equiv.apply_symm_apply]
      exact (successor _).symm.trans (congrArg f rel)
  have walk (j : ℕ) : tour M P (atIndex 0) rev j=atIndex j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change ((if rev then (finRotate P.size).symm else finRotate P.size)^[j+1]) (atIndex 0)=_
      rw [Function.iterate_succ_apply']
      dsimp only [tour] at ih
      rw [ih]
      cases rev <;> exact (move j).symm
  have size : R.K=P.size := by
    have h:=congrArg Finset.card R.shell_image
    rw [Finset.card_image_of_injective _ R.shell.injective,Finset.card_univ,Fintype.card_fin] at h
    rw [h,P.size_eq_shell_card,full]
    congr 1
    exact (Finset.inter_eq_right.mpr (fun _ m=>(Finset.mem_filter.mp m).1)).symm
  refine ⟨atIndex 0,List.ext_getElem (by simp [read,LongCells.SixPlain.Strips.Whole.digits,size]) ?_⟩
  intro j hj hk
  have small : j<R.K := by simpa [LongCells.SixPlain.Strips.Whole.digits] using hk
  rw [←getElem!_pos (LongCells.SixPlain.Strips.Whole.digits R rev) j hk,LongCells.SixPlain.Strips.Whole.slot_eq R rev small]
  simp only [read,List.getElem_map,List.getElem_range,walk]
  exact count_at M P full R hn hb zero (LongCells.SixPlain.Strips.Whole.index R rev j) _ (left _)

def LowStars {n : ℕ} (G : RadialStrictVoronoiCover n radius) : Prop :=
  (∃ z∈deepSites G.center,(neighbors G.center z).card=4) ∨
    ∃ y∈deepSites G.center,∃ z∈deepSites G.center,y≠z ∧
      (neighbors G.center y).card=5 ∧ (neighbors G.center z).card=5

def sideKey (w : List ℕ) (m : ℕ) :=
  (List.finRange 33).any (fun i=>decide (LongCells.SixPlain.Strips.Eleven.Deep.key i=(w,m)))

private theorem deep_keys : (LongCells.SixPlain.Strips.Inside.finalWords.drop 2).all (fun w=>sideKey w 5 && sideKey w 6)=true := by
  native_decide

private theorem find_side {w : List ℕ} {m : ℕ} (ok : sideKey w m=true) : ∃ i,LongCells.SixPlain.Strips.Eleven.Deep.key i=(w,m) := by
  obtain ⟨i,_,yes⟩:=List.any_eq_true.mp ok
  exact ⟨i,of_decide_eq_true yes⟩

/-- The five six-rod readings are mounted on the actual shell. Each
remaining reading has no deep four-star and at most one deep five-star. -/
theorem possible_of_six (hm : M.diagram.m=30) (hb : M.diagram.B=16) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    {w : Leg (Classification.MinimumStress.original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (C : MinimumCell M w) (six : C.band=.six) (two : C.inside=2) :
    Possible M P full ∧ ¬LowStars D := by
  obtain ⟨H,_,⟨dir,hit,shell,sides⟩,tally,_⟩:=LongCells.SixPlain.Strips.Eleven.original M hm hb S A C six two
  have physicalShell : ∃ (a : Fin M.diagram.B) (x : Fin M.diagram.m) (R : Ring D a x) (s : Fin R.K),
      s≠R.mark ∧ (neighbors M.diagram.center (R.shell s)).card≤5 := by
    rw [←M.trace_initial]
    obtain ⟨s,off,deg⟩:=shell
    exact ⟨_,_,H.rim,s,off,deg⟩
  obtain ⟨_,_,rim,s,off,deg⟩:=physicalShell
  obtain ⟨i,left,_⟩:=tip_edge M P full rim rim.mark
  obtain ⟨j,right,_⟩:=tip_edge M P full rim s
  have census : ShellCensus M P full := by
    refine ⟨⟨i,j,?_,(count_at M P full rim hm hb zero rim.mark i left).trans rim.center,?_⟩,?_⟩
    · intro eq
      exact off (rim.shell.injective (right.symm.trans ((congrArg P.vertex eq).symm.trans left)))
    · rw [right];exact deg
    · rw [show (↑(Classification.MinimumStress.original M) : RadialStrictVoronoiCover M.count radius)=M.diagram from M.trace_initial] at tally
      exact tally
  have witness : ∃ (a : Fin M.diagram.B) (x : Fin M.diagram.m) (R : Ring D a x)
      (rev : Bool),LongCells.SixPlain.Strips.Whole.digits R rev∈LongCells.SixPlain.Strips.Inside.finalWords ∧
        (HasLow D → LongCells.SixPlain.Strips.Whole.digits R rev∈LongCells.SixPlain.Strips.Inside.finalWords.take 2) := by
    rw [←M.trace_initial]
    refine ⟨_,_,H.rim,dir,hit,?_⟩
    rintro ⟨u,du,low⟩
    by_contra before
    have rest : LongCells.SixPlain.Strips.Whole.digits H.rim dir∈LongCells.SixPlain.Strips.Inside.finalWords.drop 2 := by
      have both:=hit
      rw [←List.take_append_drop 2 LongCells.SixPlain.Strips.Inside.finalWords,List.mem_append] at both
      exact both.resolve_left before
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp deep_keys _ rest)
    obtain ⟨T⟩:=LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=dir)
    obtain ⟨⟨_,sites⟩,_,ly,rz⟩:=(sides T).2.2 u du low
    rcases sites with iy|iz
    · exact ly iy (find_side left)
    · exact rz iz (find_side right)
  obtain ⟨a,x,R,rev,keys,lowKeys⟩:=witness
  obtain ⟨start,word⟩:=«matches» M P full R hm hb zero rev
  refine ⟨⟨census,start,rev,by rw [word];exact keys,by rw [word];exact lowKeys⟩,?_⟩
  rw [←M.trace_initial]
  obtain ⟨T⟩:=LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=dir)
  obtain ⟨_,unique,small⟩:=sides T
  rintro (⟨z,deep,four⟩|⟨y,dy,z,dz,diff,fy,fz⟩)
  · exact (small z deep ((le_of_eq four).trans (by decide))).2.1 four
  · exact diff (unique y dy z dz (le_of_eq fy) (le_of_eq fz))

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixWord
end
