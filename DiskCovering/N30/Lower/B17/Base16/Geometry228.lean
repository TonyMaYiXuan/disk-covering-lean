module

public import DiskCovering.N30.Lower.B17.Base16.Geometry227
meta import DiskCovering.N30.Lower.B17.Base16.Geometry227
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.ThreeEdge.BoundaryBudget
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.BoundaryBudget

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
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb

/-- The two true unmarked fan faces and the one or two core faces at the
marked shell have disjoint face identifiers. Vertices other than the marker
may agree across the two fans. -/
theorem separate {j : ℕ} (hj : j<11) (hk : R.K=11) (away : j≠3 ∧ j≠4 ∧ j≠5)
    (G : DoubleFan M R (rev:=rev) hb j) (miss : G.mid ≠ R.shell R.mark) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    Disjoint ({G.left,G.right} : Finset (((Classification.MinimumStress.original M).val).Face)) (LongCells.SixPlain.Strips.Inside.retained M R T) := by
  have without (k : ℕ) (lim : k < 11) (ne : k ≠ 4) : V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k) ≠ R.shell R.mark := by
    rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name]
    exact fun eq => LongCells.SixPlain.Strips.Whole.off_mark R rev (by omega : k<R.K) ne (R.shell.injective eq)
  have pre : LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j ≠ 4 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.before]; omega
  have post : LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j ≠ 4 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.after]; omega
  have l : V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j)) ≠ R.shell R.mark :=
    without (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j) (by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.before]; exact Nat.mod_lt _ (by decide)) pre
  have c := without _ hj away.2.1
  have r : V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j)) ≠ R.shell R.mark :=
    without (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j) (by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.after]; exact Nat.mod_lt _ (by decide)) post
  have noL : R.shell R.mark ∉ G.left.val := by
    rw [mark_names G.left_mark]
    simp [l.symm,c.symm,miss.symm]
  have noR : R.shell R.mark ∉ G.right.val := by
    rw [mark_names G.right_mark]
    simp [r.symm,c.symm,miss.symm]
  have hasL : R.shell R.mark ∈ T.left.val := by rw [mark_names T.leftMark,LongCells.SixPlain.Strips.Whole.mark_index]; simp
  have hasR : R.shell R.mark ∈ T.right.val := by rw [mark_names T.rightMark,LongCells.SixPlain.Strips.Whole.mark_index]; simp
  apply Finset.disjoint_left.mpr
  intro f member band
  have no : R.shell R.mark ∉ f.val := by
    rcases Finset.mem_insert.mp member with l | r
    · exact l ▸ noL
    · exact (Finset.mem_singleton.mp r) ▸ noR
  rcases Finset.mem_insert.mp band with l | r
  · exact no (l ▸ hasL)
  · exact no ((Finset.mem_singleton.mp r) ▸ hasR)

def cutSet {j : ℕ} (G : DoubleFan M R (rev:=rev) hb j) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :=
  ({G.left,G.right} : Finset (((Classification.MinimumStress.original M).val).Face)) ∪ LongCells.SixPlain.Strips.Inside.retained M R T

/-- Joint central complement for both kinds of the disjoint chart. -/
theorem cut_amount (hn : (((Classification.MinimumStress.original M).val).m)=30) {j : ℕ} (hj : j<11) (hk : R.K=11) (away : j≠3 ∧ j≠4 ∧ j≠5)
    (G : DoubleFan M R (rev:=rev) hb j) (miss : G.mid ≠ R.shell R.mark) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    let E := Finset.univ \ collarSet R
    let selected := cutSet M R hb G T
    selected ⊆ E ∧ selected.card = (if LongCells.SixPlain.Strips.Inside.ear M R T then 3 else 4) ∧
      (∑ f ∈ E \ selected,B15.PositiveCells.OriginalRows.originalArea M f) ≤
        (if LongCells.SixPlain.Strips.Inside.ear M R T then 12 else 11) * (triCap:ℝ) * (optimalRadius M.count)^2 := by
  let E := Finset.univ \ collarSet R
  let used := cutSet M R hb G T
  have incl : used ⊆ E := by
    intro f hf
    rcases Finset.mem_union.mp hf with first | second
    · rcases Finset.mem_insert.mp first with l | r
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,l ▸ (Finset.mem_sdiff.mp G.left_mem).2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_singleton.mp r) ▸ (Finset.mem_sdiff.mp G.right_mem).2⟩
    · rcases Finset.mem_insert.mp second with l | r
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,l ▸ T.left_inner⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_singleton.mp r) ▸ T.right_inner⟩
  have size : used.card = (if LongCells.SixPlain.Strips.Inside.ear M R T then 3 else 4) := by
    dsimp only [used]
    rw [cutSet,Finset.card_union_of_disjoint (separate M R hb hj hk away G miss T),
      Finset.card_pair G.distinct]
    by_cases same : T.left=T.right <;> simp [LongCells.SixPlain.Strips.Inside.ear,LongCells.SixPlain.Strips.Inside.retained,same]
  have total := (diagram_faces (Classification.MinimumStress.original M).val).2
  have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42 := by
    have eq : Fintype.card (((Classification.MinimumStress.original M).val).Face) = (((Classification.MinimumStress.original M).val).faces.card) := Fintype.card_coe _
    omega
  have left : (E\used).card = (if LongCells.SixPlain.Strips.Inside.ear M R T then 12 else 11) := by
    dsimp only [E] at incl ⊢
    rw [Finset.card_sdiff_of_subset incl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,all,collar_size R hb,hk,size]
    cases LongCells.SixPlain.Strips.Inside.ear M R T <;> decide
  refine ⟨incl,size,?_⟩
  have price := region_cap M (E\used)
  rw [left] at price
  dsimp only [E, used] at price
  cases eq : LongCells.SixPlain.Strips.Inside.ear M R T <;> simpa [eq] using price

/-- Original witnesses for all nonadjacent two-face shell cases after the
chord charts have been removed. -/
theorem nonadjacent_source (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) {j : ℕ} (hj : j<11)
    (away : j≠3 ∧ j≠4 ∧ j≠5) (s : Fin H.rim.K) (atS : LongCells.SixPlain.Strips.Whole.index H.rim rev j=s)
    (t : Fan H.rim s) (size : t.length=3) (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5) :
    ∃ G : DoubleFan M H.rim (rev:=rev) (M.trace_initial.symm ▸ hb) j,
      G.mid=readSite t rev ⟨1,by omega⟩ ∧
      ∀ T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev, Disjoint ({G.left,G.right} : Finset (((Classification.MinimumStress.original M).val).Face)) (LongCells.SixPlain.Strips.Inside.retained M H.rim T) := by
  obtain ⟨G,mid⟩ := doubleFan M H.rim (M.trace_initial.symm ▸ hb) hk hj s atS t size
  have no := no_double_chord M hn hb S A two H hk word hj away s atS t size degree
  exact ⟨G,mid,fun T => separate M H.rim (M.trace_initial.symm ▸ hb) hj hk away G (mid ▸ no) T⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open scoped BigOperators
noncomputable section

abbrev I := Fin 11
abbrev Band := I × I
abbrev BandAt (n:ℕ) := Fin n × Fin n

section
variable {n:ℕ} [instN : NeZero n]
local notation "Index" => Fin n
local notation "Arc" => BandAt n

def owns (s : Arc) (k : Index) : Bool := decide ((k-s.1).val<s.2.val)
def bands (A : Finset Index) := (Finset.univ : Finset Arc).filter fun s=>
  decide (1≤s.2.val ∧ s.2.val≤3 ∧ s.1∈A ∧ s.1+s.2∈A ∧ ∀ j∈middle s.2,s.1+j∉A)

def tile (A : Finset Index) : Bool :=
  let B:=bands A
  decide (A.Nonempty → B.image Prod.fst=A →
    (∑ s∈B,s.2.val)=n ∧
    (∀ i : Index,(B.filter (fun s=>owns s i)).card=1) ∧
    (B.filter (fun s=>s.2.val=2)).card+2*(B.filter (fun s=>s.2.val=3)).card+B.card=n)

def triple (i a b c : Index) : Finset Index := {i+a,i+b,i+c}
def ears (s : Arc) (flip : Bool) : Finset (Finset Index) :=
  if s.2=2 then {triple s.1 0 1 2}
  else if s.2=3 then
    if flip then {triple s.1 0 1 3,triple s.1 1 2 3}
    else {triple s.1 0 1 2,triple s.1 0 2 3}
  else ∅
end

set_option maxRecDepth 100000 in
private theorem circle_10 : (Finset.univ : Finset (Fin 10)).powerset.checkAll tile = true := by native_decide
set_option maxRecDepth 100000 in
private theorem circle_11 : (Finset.univ : Finset (Fin 11)).powerset.checkAll tile = true := by native_decide
set_option maxRecDepth 100000 in
private theorem circle_12 : (Finset.univ : Finset (Fin 12)).powerset.checkAll tile = true := by native_decide

private theorem ear_count_10 : ∀ (s : BandAt 10) (b : Bool),
    (ears s b).card=(if s.2.val=2 then 1 else 0)+2*(if s.2.val=3 then 1 else 0) := by decide +kernel
private theorem ear_count_11 : ∀ (s : BandAt 11) (b : Bool),
    (ears s b).card=(if s.2.val=2 then 1 else 0)+2*(if s.2.val=3 then 1 else 0) := by decide +kernel
private theorem ear_count_12 : ∀ (s : BandAt 12) (b : Bool),
    (ears s b).card=(if s.2.val=2 then 1 else 0)+2*(if s.2.val=3 then 1 else 0) := by decide +kernel

private theorem share_10 : ∀ u v : BandAt 10,∀ b c : Bool, ¬Disjoint (ears u b) (ears v c) →
    ∃ i : Fin 10,owns u i=true ∧ owns v i=true := by native_decide
private theorem share_11 : ∀ u v : BandAt 11,∀ b c : Bool, ¬Disjoint (ears u b) (ears v c) →
    ∃ i : Fin 11,owns u i=true ∧ owns v i=true := by native_decide
private theorem share_12 : ∀ u v : BandAt 12,∀ b c : Bool, ¬Disjoint (ears u b) (ears v c) →
    ∃ i : Fin 12,owns u i=true ∧ owns v i=true := by native_decide

section
variable {n:ℕ} [instN : NeZero n]
local notation "Index" => Fin n
local notation "Arc" => BandAt n

omit [NeZero n] in
private theorem criteria (A : Finset Index) (s : Arc) :
    s∈bands A ↔ 1≤s.2.val ∧ s.2.val≤3 ∧ s.1∈A ∧ s.1+s.2∈A ∧ ∀ j∈middle s.2,s.1+j∉A := by
  simp only [bands,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]

omit [NeZero n] in
private theorem once {A : Finset Index} {u v : Arc} (U : u∈bands A) (V : v∈bands A) (s : u.1=v.1) : u=v := by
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

omit [NeZero n] in
theorem circle (sizes:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n) : (Finset.univ : Finset Index).powerset.checkAll tile =true := by
  rcases sizes with rfl|rfl|rfl
  · exact circle_10
  · exact circle_11
  · exact circle_12

omit [NeZero n] in
private theorem tile_order (sizes:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n) {A : Finset Index} (nonempty : A.Nonempty) (hits : (bands A).image Prod.fst=A) :
    (∑ s∈bands A,s.2.val)=n ∧
      (∀ i : Index,((bands A).filter (fun s=>owns s i)).card=1) ∧
      ((bands A).filter (fun s=>s.2.val=2)).card+2*((bands A).filter (fun s=>s.2.val=3)).card+
        (bands A).card=n :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (circle sizes) A (Finset.mem_powerset.mpr (Finset.subset_univ _))) nonempty hits

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=n)
variable (C : DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)

include T hk in
omit [NeZero n] in
theorem sizes : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n := by
  have h:=T.sizes
  unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes
  omega

def band (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)) : Arc := ((C.row f).start,(C.row f).gap)
theorem member (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)) : band M P hk C f∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) :=
  (criteria _ _).mpr ⟨(C.row f).width.1,(C.row f).width.2,(C.row f).from_active,(C.row f).to_active,(C.row f).between⟩

theorem all_bands : Finset.univ.image (band M P hk C)=bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) := by
  apply Finset.Subset.antisymm
  · intro b hit
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hit
    exact member M P hk C f
  · intro b h
    have atStart:=((criteria _ b).mp h).2.2.1
    rw [←C.starts] at atStart
    obtain ⟨f,_,s⟩:=Finset.mem_image.mp atStart
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,once (member M P hk C f) h s⟩

theorem bi : Function.Injective (band M P hk C) := fun _ _ e=>C.distinct (congrArg Prod.fst e)

include T C in
/-- The true DSS triangles partition the raw rim edges. A two-step
gap contributes one original SSS, a three-step gap contributes two, and
at most one three-step gap occurs in the entire central disk. -/
theorem shell_census (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (numbers:(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card+(shellTriangles D).card=n) :
    let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)
    (∑ s∈B,s.2.val)=n ∧ (∀ i:Index,(B.filter (fun s=>owns s i)).card=1) ∧
      (B.filter (fun s=>s.2.val=2)).card+2*(B.filter (fun s=>s.2.val=3)).card=(shellTriangles D).card ∧
      (B.filter (fun s=>s.2.val=3)).card≤1 := by
  let A:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk
  let B:=bands A
  have all:=all_bands M P hk C
  have hits : B.image Prod.fst=A := by
    change (bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image Prod.fst=_
    rw [←all,Finset.image_image];exact C.starts
  have card : B.card=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card := by
    rw [show B=Finset.univ.image (band M P hk C) from all.symm,Finset.card_image_of_injective _ (bi M P hk C),
      Finset.card_univ,Fintype.card_coe]
  have cap:=(DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.cap_bound M P T hk hm hb).2
  have lo:=T.sizes.1
  have nonemptyB : B.Nonempty := Finset.card_pos.mp (by omega)
  have nonemptyA : A.Nonempty := hits ▸ nonemptyB.image Prod.fst
  obtain ⟨widths,cover,sum⟩:=tile_order (sizes M P T hk) nonemptyA hits
  refine ⟨widths,cover,by dsimp only [B, A] at *; omega,?_⟩
  apply Finset.card_le_one.mpr
  intro u hu v hv
  obtain ⟨uB,ku⟩:=Finset.mem_filter.mp hu
  obtain ⟨vB,kv⟩:=Finset.mem_filter.mp hv
  have chord (s : Arc) (h : s∈B) (k : s.2.val=3) : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk s.1 := by
    dsimp only [B, A] at h
    rw [←all] at h
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp h
    have pos:=(C.row f).labels
    have sz:=sizes M P T hk
    have three:(3:Index).val=3:= show 3 % n = 3 from Nat.mod_eq_of_lt (a:=3) (by rcases sz with hn|hn|hn <;> omega)
    have eq : (C.row f).gap=3 := Fin.ext (((congrArg (fun a : Arc=>a.2.val) e).trans k).trans three.symm)
    have start : (C.row f).start=s.1 := congrArg Prod.fst e
    have neq : (0:Index)≠3:=Fin.ne_of_val_ne (by rw [Fin.val_zero, three]; decide)
    apply Classification.NineShellEars.face_adjacent D f.val ((vertex_inj M P hk s.1).ne neq)
    · rw [pos,start,eq];simp
    · rw [pos,start,eq];simp
  exact once uB vB (DiskCovering.N30.Lower.B17.Base16.B16.QuadAdjacent.unique M P T hk hm hb (chord u uB ku) (chord v vB kv))

private theorem ear_count (sizes:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n) (s : Arc) (b : Bool) :
    (ears s b).card=(if s.2.val=2 then 1 else 0)+2*(if s.2.val=3 then 1 else 0) := by
  rcases sizes with rfl|rfl|rfl
  · rw [show instN = (inferInstance : NeZero 10) from rfl]; exact ear_count_10 s b
  · rw [show instN = (inferInstance : NeZero 11) from rfl]; exact ear_count_11 s b
  · rw [show instN = (inferInstance : NeZero 12) from rfl]; exact ear_count_12 s b

theorem share (sizes:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n) : ∀ u v : Arc,∀ b c : Bool, ¬Disjoint (ears u b) (ears v c) →
    ∃ i : Index,owns u i=true ∧ owns v i=true := by
  rcases sizes with rfl|rfl|rfl
  · rw [show instN = (inferInstance : NeZero 10) from rfl]; exact share_10
  · rw [show instN = (inferInstance : NeZero 11) from rfl]; exact share_11
  · rw [show instN = (inferInstance : NeZero 12) from rfl]; exact share_12

def shapeSet (flip : Arc→Bool) :=
  ((bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).biUnion (fun b=>ears b (flip b))).image (Finset.image (site M P hk))

include T in
private theorem ear_faces (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)) :
    ∃ b : Bool,∀ u∈ears (band M P hk C f) b,(u.image (site M P hk))∈voronoiFaces M.diagram.center := by
  have sz:=sizes M P T hk
  have loN:10≤n:=by rcases sz with rfl|rfl|rfl <;> omega
  let R:=C.row f
  let s:=R.start
  let k:=R.gap
  let v:=vertex M P hk s
  have width : 1≤k.val ∧ k.val≤3 := R.width
  have img (a b c : Index) : (triple s a b c).image (site M P hk)={v a,v b,v c} := by
    simp only [triple,Finset.image_insert,Finset.image_singleton,v,vertex]
  have shape (low : 2≤k.val) := (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb hk s k low (by omega)
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.real M P hk R)).2
  change ∃ b : Bool,∀ u∈ears (s,k) b, _
  by_cases two : k=2
  · have two' : k.val=2 := (congrArg Fin.val two).trans (by show 2 % n = 2; rcases sz with rfl|rfl|rfl <;> omega)
    rcases shape (by omega) with ⟨_,q⟩|⟨false',_⟩
    · refine ⟨false,?_⟩
      intro u hu
      simp only [ears,two,↓reduceIte,Finset.mem_singleton] at hu
      rw [hu,img];exact q
    · omega
  by_cases three : k=3
  · have three' : k.val=3 := (congrArg Fin.val three).trans (by show 3 % n = 3; rcases sz with rfl|rfl|rfl <;> omega)
    rcases shape (by omega) with ⟨false',_⟩|⟨_,disj⟩
    · omega
    · rcases disj with ⟨l,r⟩|⟨l,r⟩
      · refine ⟨false,?_⟩
        intro u hu
        simp only [ears,ite_eq_right two,ite_eq_left three,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · rw [img];exact l
        · rw [img];exact r
      · refine ⟨true,?_⟩
        intro u hu
        simp only [ears,ite_eq_right two,ite_eq_left three,ite_true,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · rw [img];exact l
        · rw [img];exact r
  · refine ⟨false,?_⟩
    intro u hu
    simp only [ears,ite_eq_right two,ite_eq_right three,Finset.notMem_empty] at hu

include T C in
/-- The cap word reproduces every physical SSS triangle and only those
triangles. Every triangulation choice on a three-step band comes from its
actual chord and original Voronoi faces. -/
theorem shell_ears (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (numbers:(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card+(shellTriangles D).card=n) :
    ∃ flip : Arc→Bool,(shellTriangles D).image Subtype.val=shapeSet M P hk flip := by
  let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)
  let move:=site M P hk
  let role:=band M P hk C
  have all : Finset.univ.image role=B := ElevenShell.all_bands M P hk C
  have witnesses (b : Arc) : ∃ flip : Bool,b∈B → ∀ u∈ears b flip,u.image move∈voronoiFaces M.diagram.center := by
    by_cases h : b∈B
    · obtain ⟨f,_,e⟩:=Finset.mem_image.mp (all.symm ▸ h)
      obtain ⟨value,valid⟩:=ear_faces M P T hk C hm hb f
      exact ⟨value,fun _=>e ▸ valid⟩
    · exact ⟨false,fun mem=>(h mem).elim⟩
  choose flip sound using witnesses
  let allE:=B.biUnion (fun s=>ears s (flip s))
  have census:=ElevenShell.shell_census M P T hk C hm hb numbers
  obtain ⟨_,one,sum,_⟩:=census
  have dis : ∀ s∈B,∀ t∈B,s≠t → Disjoint (ears s (flip s)) (ears t (flip t)) := by
    intro s hs t ht st
    by_contra overlap
    obtain ⟨i,l,r⟩:=share (sizes M P T hk) s t (flip s) (flip t) overlap
    exact st (Finset.card_le_one.mp (one i).le _ (Finset.mem_filter.mpr ⟨hs,l⟩) _ (Finset.mem_filter.mpr ⟨ht,r⟩))
  have count : allE.card=(shellTriangles D).card := by
    rw [show allE=B.biUnion (fun s=>ears s (flip s)) from rfl,Finset.card_biUnion (fun s hs t ht ne=>dis s hs t ht ne)]
    simp only [ear_count (sizes M P T hk),Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter]
    exact sum
  have inj : Function.Injective move := fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have sub : allE.image (Finset.image move)⊆(shellTriangles D).image Subtype.val := by
    intro t ht
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨s,hs,h⟩:=Finset.mem_biUnion.mp hu
    let f : M.diagram.Face:=⟨u.image move,sound s hs u h⟩
    have shell : f∈shellTriangles D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro x hx
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
      exact site_mem M P hk j
    exact Finset.mem_image.mpr ⟨f,shell,rfl⟩
  refine ⟨flip,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ (Finset.image_injective inj),count]

/-- A color labels each physical band by the actual incident deep vertex. -/
def color (b:Arc) : Fin M.diagram.m := if h:∃f:↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M),band M P hk C f=b then (C.row (Classical.choose h)).deep else M.root.val

theorem color_at (f:↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M)) : color M P hk C (band M P hk C f)=(C.row f).deep := by
  have h : ∃g:↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M),band M P hk C g=band M P hk C f:=⟨f,rfl⟩
  rw [color,dite_eq_left h]
  rw [bi M P hk C (Classical.choose_spec h)]

def marked (b:Arc) : Finset (Fin M.diagram.m) := {site M P hk b.1,site M P hk (b.1+b.2),color M P hk C b}

theorem mixed_labels : (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).image Subtype.val=(bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image (marked M P hk C) := by
  rw [←all_bands M P hk C,Finset.image_image]
  ext v
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
    let t:↥(DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M):=⟨f,hf⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
    change marked M P hk C (band M P hk C t)=f.val
    rw [marked,color_at]; dsimp only [band]
    simpa only [Separator.SmallSide.vertex,add_zero] using (C.row t).labels.symm
  · intro h
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨t.val,t.prop,?_⟩
    change t.val.val=marked M P hk C (band M P hk C t)
    rw [marked,color_at]; dsimp only [band]
    simpa only [Separator.SmallSide.vertex,add_zero] using (C.row t).labels

end

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable (C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk)

include T C in
private theorem eleven_count (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.mixed M).card+(shellTriangles D).card=11 := by
  obtain ⟨x,y,z,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.physical M P T hm hb hk
  have counts:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.count M P T hk x y z H C
  have starts:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at starts
  omega

include T C in
theorem census (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)
    (∑ s∈B,s.2.val)=11 ∧ (∀ i:I,(B.filter (fun s=>owns s i)).card=1) ∧
      (B.filter (fun s=>s.2.val=2)).card+2*(B.filter (fun s=>s.2.val=3)).card=(shellTriangles D).card ∧
      (B.filter (fun s=>s.2.val=3)).card≤1 :=
  shell_census M P T hk C hm hb (eleven_count M P T hk C hm hb)

include T C in
theorem all_ears (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃flip:Band→Bool,(shellTriangles D).image Subtype.val=shapeSet M P hk flip :=
  shell_ears M P T hk C hm hb (eleven_count M P T hk C hm hb)

include T in
theorem table (hm:M.diagram.m=30) (hb:M.diagram.B=16) {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) :
    ∃flip:Band→Bool,(faces M.diagram.center Q).image Subtype.val=
      (shapeSet M P hk flip∪(bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).image (marked M P hk C))∪
        (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val := by
  obtain ⟨flip,ears⟩:=all_ears M P T hk C hm hb
  exact ⟨flip,by rw [DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.partition M P T H,Finset.image_union,Finset.image_union,ears,mixed_labels M P hk C]⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator
open Classification.ShortCaps (steps steps_card path_step edgeTurn edgeCross faceFlux arcCross arcTurn path_injOn)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff
open DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports (scale)
open scoped BigOperators
noncomputable section

variable {n:ℕ} {R:ℝ} (D:RadialStrictVoronoiCover n R) (hU:D.rho<upperRadius)

include hU in
private theorem pay (i:Fin 4) (j:Fin D.B) :
    let t:=(row i).tariff
    (2*upperRadius^2*(t.m:ℝ))*edgeTurn D j≤edgeCross D j-faceFlux D (face D j)+2*upperRadius^2*(t.b:ℝ) := by
  let t:=(row i).tariff
  let f:=face D j
  obtain ⟨z,hz,ha,hb,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (directed D j)
  have one : (f.val∩{z}).card=1:=by rw [Finset.inter_singleton_of_mem hz,Finset.card_singleton]
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have cf:=one_face D 0 U hU.le (Q:={z}) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩)
  rw [zero_mul,add_zero,chord_of_pair D one ab ha hb (by simpa using az) (by simpa using bz) upperRadius] at cf
  have price:=edge D hU i j
  change area f upperRadius≤chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j) at cf
  change (t.m:ℝ)*edgeTurn D j-(t.b:ℝ)≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j) at price
  have sum : (t.m:ℝ)*edgeTurn D j-(t.b:ℝ)+area f upperRadius≤edgeCross D j/(2*upperRadius^2):=by linarith only [price,cf]
  have paid:=(le_div_iff₀ (by positivity : 0<2*upperRadius^2)).mp sum
  have physical : faceFlux D f=(2*upperRadius^2)*area f upperRadius:=by
    rw [show faceFlux D f=_ from Classification.OwnerAreaBudget.face_flux_eq D f]
    unfold area
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',U.ne']
  change _≤edgeCross D j-faceFlux D f+_
  rw [physical]
  linarith only [paid]

def residual {a:Fin D.B} {k:ℕ} (C:Cut D a (path D a k)) := outsideFaces D C \
  Finset.univ.image (fun j:Fin (D.B-k)=>face D (path D a (k+j.val)))

def rod (x y:Fin D.m) := sqDist (D.center x) (D.center y)/upperRadius^2

def cost {a:Fin D.B} {k:ℕ} (P:Cut D a (path D a k)) (t:ℚ) :=
  (∑f∈residual D P,area f upperRadius)+
    (rod D (D.boundary.owner a) P.p+rod D P.p P.s+rod D P.s (D.boundary.owner (path D a k)))/(4*(t:ℝ))

include hU in
/-- Three physical rods and all remaining original nonsingletons carry the
stated floor after deleting this cap and its ordinary boundary-edge faces. -/
theorem lower (hb:D.B=16) (i:Fin 4) {a:Fin D.B} {k:ℕ} (P:Cut D a (path D a k))
    (width:k=(row i).span) (inj:Function.Injective (face D)) : ((row i).floor:ℝ)≤cost D P (row i).t := by
  let l:=D.B-k
  have range:2≤k ∧ k≤5:=by rw [width,(params i).1];omega
  have ht:k+l=D.B:=by dsimp only [l];omega
  have hpos:0<k:=by omega
  have hk:k<D.B:=by omega
  have hshort:k≤9:=by omega
  let ix:=fun j : Fin l=>path D a (k+j.val)
  let F:=fun j : Fin l=>face D (ix j)
  let A:=Finset.univ.image F
  let V:=outsideFaces D P
  have off (j : Fin l) : ix j∉steps D a k:=by
    intro mem; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp mem
    have v0:=Finset.mem_range.mp hv
    have j0:=j.isLt
    have same:=path_injOn D a (k:=D.B) le_rfl (Finset.mem_range.mpr (by omega : v<D.B))
      (Finset.mem_range.mpr (by omega : k+j.val<D.B)) eq
    omega
  have injection : Function.Injective F:=by
    intro i j eq
    have iv:=i.isLt
    have jv:=j.isLt
    have same:=path_injOn D a (k:=D.B) le_rfl (Finset.mem_range.mpr (by omega : k+i.val<D.B))
      (Finset.mem_range.mpr (by omega : k+j.val<D.B)) (inj eq)
    exact Fin.ext (by omega)
  have sub : A⊆V:=by
    intro f hf; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    exact outside_edge_face D P hk.le (off j)

  have turn : (∑ j,edgeTurn D (ix j))=arcTurn D a k l:=by
    dsimp only [ix]; rw [Fin.sum_univ_eq_sum_range (fun j=>edgeTurn D (path D a (k+j))) l]
    simp only [arcTurn,edgeTurn,point,path_step]
  have arcEq : (∑ j,edgeCross D (ix j))=arcCross D a k l:=by
    dsimp only [ix]; rw [Fin.sum_univ_eq_sum_range (fun j=>edgeCross D (path D a (k+j))) l]
    simp only [arcCross,edgeCross,point,path_step]
  have outer:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay D hU i (ix j))
  rw [←Finset.mul_sum,turn,remaining_turn D ht hshort P.toChain hU,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,arcEq] at outer
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at outer
  have flow:=outside_flux D ht hpos hk P
  have partition:=Finset.sum_sdiff sub (f:=faceFlux D)
  change (∑f∈V\A,faceFlux D f)+(∑f∈Finset.univ.image F,faceFlux D f)=∑f∈V,faceFlux D f at partition
  rw [Finset.sum_image injection.injOn] at partition
  let u:=upperRadius
  have up:0<u:=by norm_num [u,upperRadius,upperRadiusQ]
  have scaleEq:(scale:ℝ)=2*u^2:=by dsimp [scale,u,upperRadius];push_cast;rfl
  let r:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row i
  have ep:(scale:ℝ)*((r.tariff.m:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D a 0) (point D a k)+(r.endpoint:ℝ))≤
      cross (point D a 0) (point D a k)+2*(r.coeff:ℝ)*sqDist (point D a 0) (point D a k):=by
    subst k; exact endpoint D hU i P.toChain
  rw [scaleEq] at ep
  have pos:0<(r.t:ℝ):=Rat.cast_pos.mpr (params i).2.1
  have smallQ : r.t^2<3:=by fin_cases i <;> norm_num [r,DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row]
  have small:(r.t:ℝ)^2<3:=by simpa only [Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr smallQ
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chain_abs (point D a 0) (D.center P.p) (D.center P.s) (point D a k) pos small
  have coeff:(r.coeff:ℝ)=DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chordPrice (r.t:ℝ):=by unfold QuadFourTariff.Row.coeff DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chordPrice;push_cast;rfl
  rw [←coeff] at cap
  have neg:=neg_le_abs (cutArea (point D a 0) (D.center P.p) (D.center P.s) (point D a k))
  unfold cutArea at cap neg
  let t:=r.tariff
  have numbers : ∀j:Fin 4,(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).floor=(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).tariff.m*(2*3.141592)-
      ((16-(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).span:ℕ):ℚ)*(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).tariff.b+(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).endpoint := by
    intro j; fin_cases j <;> norm_num [DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row]
  have num : (r.floor:ℝ)=(t.m:ℝ)*(2*3.141592)-(l:ℝ)*(t.b:ℝ)+(r.endpoint:ℝ) := by
    dsimp only [l,r,t];rw [hb,width]
    have hnum := congrArg (Rat.cast (K:=ℝ)) (numbers i)
    push_cast at hnum
    exact hnum
  have πlo:=mul_le_mul_of_nonneg_left (show 2*(3.141592:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (Rat.cast_nonneg.mpr (params i).2.2.2.1.le)
  have price2:2*u^2*(r.floor:ℝ)≤2*u^2*((t.m:ℝ)*(2*Real.pi)-(l:ℝ)*(t.b:ℝ)+(r.endpoint:ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [num,πlo]) (by positivity)
  have mass (f:D.Face) : faceFlux D f=2*u^2*area f u:=by
    rw [show faceFlux D f=_ from Classification.OwnerAreaBudget.face_flux_eq D f]
    unfold area
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',up.ne']
  have bill:(∑f∈V\A,faceFlux D f)=2*u^2*∑f∈V\A,area f u := by simp only [mass,Finset.mul_sum]
  let raw:=sqDist (point D a 0) (D.center P.p)+sqDist (D.center P.p) (D.center P.s)+sqDist (D.center P.s) (point D a k)
  have fin:2*u^2*(r.floor:ℝ)≤2*u^2*(∑f∈V\A,area f u)+2*(raw/(4*(r.t:ℝ))) := by
    dsimp only [t,r,u,raw] at *
    linarith only [ep,cap,neg,price2,partition,bill,outer,flow]
  apply (mul_le_mul_iff_right₀ (show 0<2*u^2 by positivity)).mp
  refine fin.trans_eq ?_
  have u_ne : upperRadius ≠ 0 := by dsimp only [u] at up; exact up.ne'
  dsimp only [cost,rod,residual,V,A,F,ix,l,raw,point,u,r]
  simp only [Classification.ShortSeparator.path,Function.iterate_zero,id_eq]
  field_simp [u_ne,pos.ne']

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenRidges
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.FourCensus (graphAt)
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "deep" => deepSites M.diagram.center
variable {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:Fin 4 ↪ Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M t v)

def shared (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (i j:Fin 4) := Finset.univ.filter (fun l=>graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) i l && graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) j l)
def slots (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) := (Finset.univ:Finset (Fin 4×Fin 4)).filter fun e=>e.1<e.2 ∧ graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) e.1 e.2=true

def tips (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:Fin 4 ↪ Fin M.diagram.m) (i j:Fin 4) :=
  (shared t i j).image v ∪ DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (v i) (v j)
def on (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:Fin 4 ↪ Fin M.diagram.m) (i j:Fin 4) :=
  (tips M t v i j).image fun x=>({v i,v j,x}:Finset (Fin M.diagram.m))
def facesAt (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:Fin 4 ↪ Fin M.diagram.m) :=
  (slots t).biUnion (fun e=>on M t v e.1 e.2)

include H in
theorem edge {i j:Fin 4} (edge:VoronoiAdjacent M.diagram.center (v i) (v j)) :
    (DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v i)∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v j)).image Subtype.val=on M t v i j ∧
    (shared t i j).card+(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (v i) (v j)).card=2 := by
  classical
  let R:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v i)∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v j)
  let name:=(fun x:Fin M.diagram.m=>({v i,v j,x}:Finset _))
  have d (l:Fin 4) : v l∈deep:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have valid {x:Fin M.diagram.m} (hx:x∈tips M t v i j) :
      VoronoiAdjacent M.diagram.center (v i) x ∧ VoronoiAdjacent M.diagram.center (v j) x := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp h
      have g:=Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hl).2
      exact ⟨(H.adjacent i l).mpr g.1,(H.adjacent j l).mpr g.2⟩
    · exact (Finset.mem_filter.mp h).2
  have same:R.image Subtype.val=on M t v i j := by
    ext f
    constructor
    · intro h
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hi,hj⟩:=Finset.mem_inter.mp hg
      have fi:=(mem_star _ _).mp hi
      have fj:=(mem_star _ _).mp hj
      obtain ⟨s,fs,si,sj⟩:=face_exists_third_label g (v i) (v j)
      have ei:=Classification.NineShellEars.face_adjacent D g si.symm fi fs
      have ej:=Classification.NineShellEars.face_adjacent D g sj.symm fj fs
      refine Finset.mem_image.mpr ⟨s,?_,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members (f:=g) edge.1 si.symm sj.symm fi fj fs).symm⟩
      by_cases hit:s∈deep
      · obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp (H.labels.symm ▸ hit)
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr ⟨(H.adjacent i l).mp ei,(H.adjacent j l).mp ej⟩⟩))
      · have inCore:=(core_iff D g).mp (at_deep D (d i) fi) fs
        have sh:s∈shellSites M.diagram.center:=by
          by_contra ns
          exact hit (Finset.mem_sdiff.mpr ⟨inCore,ns⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨sh,ei,ej⟩)
    · intro h
      obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨ei,ej⟩:=valid hs
      obtain ⟨g,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points edge ej ei.symm
      exact Finset.mem_image.mpr ⟨g,Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (by rw [eq];simp),
        (mem_star _ _).mpr (by rw [eq];simp)⟩,eq⟩
  have distinct:Set.InjOn name (tips M t v i j:Set (Fin M.diagram.m)):=by
    intro a ha b _ eq
    obtain ⟨ai,aj⟩:=valid ha
    have hit:a∈name b:=eq ▸ (by simp [name] : a∈name a)
    simpa only [name,Finset.mem_insert,Finset.mem_singleton,show a≠v i from ai.1.symm,show a≠v j from aj.1.symm,false_or] using hit
  have dis:Disjoint ((shared t i j).image v) (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (v i) (v j)):=Finset.disjoint_left.mpr (by
    intro a ha sh
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ha
    exact (Finset.mem_sdiff.mp (d k)).2 (Finset.mem_filter.mp sh).1)
  have count:=congrArg Finset.card same
  change (R.image Subtype.val).card=((tips M t v i j).image name).card at count
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injOn distinct,
    tips,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ v.injective] at count
  have rid:R=Finset.univ.filter (fun f:M.diagram.Face=>v i∈f.val ∧ v j∈f.val):=by ext f;simp [R]
  rw [rid,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp (d i)).1) edge] at count
  exact ⟨same,count.symm⟩

variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include H T in
/-- Across the four-deep ridge graph the listed DDD and DDS triangles
exhaust the original faces with two or more deep vertices. Each shell
tip in the six-face table is the common neighbour of its own named edge. -/
theorem all : (DiskCovering.N30.Lower.B17.Base16.B16.TenFaces.inner M).image Subtype.val=facesAt M t v := by
  ext u
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨a,ha,b,hb,ne⟩:=Finset.one_lt_card.mp (Finset.mem_filter.mp hf).2
    obtain ⟨fa,da⟩:=Finset.mem_inter.mp ha
    obtain ⟨fb,db⟩:=Finset.mem_inter.mp hb
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (H.labels.symm ▸ da)
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (H.labels.symm ▸ db)
    have add {s q:Fin 4} (lt:s<q) (sa:v s∈f.val) (qb:v q∈f.val) : f.val∈facesAt M t v := by
      have ad:=Classification.NineShellEars.face_adjacent D f (v.injective.ne (ne_of_lt lt)) sa qb
      refine Finset.mem_biUnion.mpr ⟨(s,q),Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,(H.adjacent s q).mp ad⟩,?_⟩
      rw [←(edge M H ad).1]
      exact Finset.mem_image.mpr ⟨f,Finset.mem_inter.mpr ⟨(mem_star _ _).mpr sa,(mem_star _ _).mpr qb⟩,rfl⟩
    rcases lt_or_gt_of_ne (fun e=>ne (congrArg v e)) with lt|gt
    · exact add lt fa fb
    · exact add gt fb fa
  · intro h
    obtain ⟨⟨i,j⟩,e,hu⟩:=Finset.mem_biUnion.mp h
    obtain ⟨lt,adj⟩:=(Finset.mem_filter.mp e).2
    have ad:=(H.adjacent i j).mpr adj
    rw [←(edge M H ad).1] at hu
    obtain ⟨f,hr,rfl⟩:=Finset.mem_image.mp hu
    have fi:=(mem_star _ _).mp (Finset.mem_inter.mp hr).1
    have fj:=(mem_star _ _).mp (Finset.mem_inter.mp hr).2
    have d (l:Fin 4) : v l∈deep:=H.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D (d i) fi)⟩,Finset.one_lt_card.mpr
        ⟨v i,Finset.mem_inter.mpr ⟨fi,d i⟩,v j,Finset.mem_inter.mpr ⟨fj,d j⟩,ad.1⟩⟩,rfl⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenRidges
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder
open scoped Classical BigOperators
noncomputable section

def triple (i a b c : I) : Finset I := {i+a,i+b,i+c}
def ears (s : Band) (flip : Bool) : Finset (Finset I) :=
  if s.2=2 then {triple s.1 0 1 2}
  else if s.2=3 then
    if flip then {triple s.1 0 1 3,triple s.1 1 2 3}
    else {triple s.1 0 1 2,triple s.1 0 2 3}
  else ∅

private theorem ear_count (s : Band) (b : Bool) :
    (ears s b).card=(if s.2.val=2 then 1 else 0)+2*(if s.2.val=3 then 1 else 0) := by
  revert s b; decide +kernel

private theorem share : ∀ u v : Band,∀ b c : Bool, ¬Disjoint (ears u b) (ears v c) →
    ∃ i : I,owns u i=true ∧ owns v i=true := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)

def shapeSet (flip : Band→Bool) :=
  ((bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)).biUnion (fun b=>ears b (flip b))).image (Finset.image (site M P hk))

include T in
private theorem ear_faces (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) :
    ∃ b : Bool,∀ u∈ears (band M P hk S C f) b,(u.image (site M P hk))∈voronoiFaces M.diagram.center := by
  let R:=C.row f
  let s:=R.start
  let k:=R.gap
  let v:=vertex M P hk s
  have width : 1≤k.val ∧ k.val≤3 := R.width
  have img (a b c : I) : (triple s a b c).image (site M P hk)={v a,v b,v c} := by
    simp only [triple,Finset.image_insert,Finset.image_singleton,v,vertex]
  have shape (low : 2≤k.val) := (DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb hk s k low (by omega)
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.real M P hk S R)).2
  change ∃ b : Bool,∀ u∈ears (s,k) b, _
  by_cases two : k=2
  · have two' : k.val=2 := congrArg Fin.val two
    rcases shape (by omega) with ⟨_,q⟩|⟨false',_⟩
    · refine ⟨false,?_⟩
      intro u hu
      simp only [ears,two,↓reduceIte,Finset.mem_singleton] at hu
      rw [hu,img];exact q
    · omega
  by_cases three : k=3
  · have three' : k.val=3 := congrArg Fin.val three
    rcases shape (by omega) with ⟨false',_⟩|⟨_,disj⟩
    · omega
    · rcases disj with ⟨l,r⟩|⟨l,r⟩
      · refine ⟨false,?_⟩
        intro u hu
        simp only [ears,ite_eq_right two,ite_eq_left three,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · rw [img];exact l
        · rw [img];exact r
      · refine ⟨true,?_⟩
        intro u hu
        simp only [ears,ite_eq_right two,ite_eq_left three,ite_true,Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl|rfl
        · rw [img];exact l
        · rw [img];exact r
  · refine ⟨false,?_⟩
    intro u hu
    simp only [ears,ite_eq_right two,ite_eq_right three,Finset.notMem_empty] at hu

include T C in
/-- The cap word reproduces every physical SSS triangle and only those
triangles. Every triangulation choice on a three-step band comes from its
actual chord and original Voronoi faces. -/
theorem all_ears (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∃ flip : Band→Bool,(shellTriangles D).image Subtype.val=shapeSet M P hk S flip := by
  let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)
  let move:=site M P hk
  let role:=band M P hk S C
  have all : Finset.univ.image role=B := DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.all_bands M P hk S C
  have witnesses (b : Band) : ∃ flip : Bool,b∈B → ∀ u∈ears b flip,u.image move∈voronoiFaces M.diagram.center := by
    by_cases h : b∈B
    · obtain ⟨f,_,e⟩:=Finset.mem_image.mp (all.symm ▸ h)
      obtain ⟨value,valid⟩:=ear_faces M P T hk S C hm hb f
      exact ⟨value,fun _=>e ▸ valid⟩
    · exact ⟨false,fun mem=>(h mem).elim⟩
  choose flip sound using witnesses
  let allE:=B.biUnion (fun s=>ears s (flip s))
  have census:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.census M P T hk S C hm hb
  obtain ⟨_,one,sum,_⟩:=census
  have dis : ∀ s∈B,∀ t∈B,s≠t → Disjoint (ears s (flip s)) (ears t (flip t)) := by
    intro s hs t ht st
    by_contra overlap
    obtain ⟨i,l,r⟩:=share s t (flip s) (flip t) overlap
    exact st (Finset.card_le_one.mp (one i).le _ (Finset.mem_filter.mpr ⟨hs,l⟩) _ (Finset.mem_filter.mpr ⟨ht,r⟩))
  have count : allE.card=(shellTriangles D).card := by
    rw [show allE=B.biUnion (fun s=>ears s (flip s)) from rfl,Finset.card_biUnion (fun s hs t ht ne=>dis s hs t ht ne)]
    simp only [ear_count,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter]
    exact sum
  have inj : Function.Injective move := fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have sub : allE.image (Finset.image move)⊆(shellTriangles D).image Subtype.val := by
    intro t ht
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨s,hs,h⟩:=Finset.mem_biUnion.mp hu
    let f : M.diagram.Face:=⟨u.image move,sound s hs u h⟩
    have shell : f∈shellTriangles D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro x hx
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
      exact site_mem M P hk j
    exact Finset.mem_image.mpr ⟨f,shell,rfl⟩
  refine ⟨flip,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ (Finset.image_injective inj),count]

def dss (red : Finset I) (s : Band) : Finset (Fin M.diagram.m) :=
  {site M P hk s.1,site M P hk (s.1+s.2),if s.1∈red then S.x else S.y}

def table (A red : Finset I) (flip : Band→Bool) : Finset (Finset (Fin M.diagram.m)) :=
  {({S.x,S.y,S.z}:Finset _),({S.x,S.y,S.w}:Finset _)} ∪
    (bands A).image (dss M P hk S red) ∪
    ((bands A).biUnion (fun s=>ears s (flip s))).image (Finset.image (site M P hk))

include T in
theorem start_color (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∀ f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S),(C.row f).start∈red M P hk S C ↔ (C.row f).deep=S.x := by
  let role:=band M P hk S C
  have cover:=(census M P T hk S C hm hb).2.1
  have lo (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) : owns (role f) (C.row f).start=true := by
    change decide (((C.row f).start-(C.row f).start).val<(C.row f).gap.val)=true
    rw [sub_self]
    apply decide_eq_true
    have positive := (C.row f).width.1
    change 0<(C.row f).gap.val
    omega
  intro f
  constructor
  · intro inside
    obtain ⟨g,c,paid⟩:=(Finset.mem_filter.mp inside).2
    have atStart:=cover (C.row f).start
    have rg := Finset.card_le_one.mp atStart.le (role f)
      (Finset.mem_filter.mpr ⟨DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.member M P hk S C f,lo f⟩)
      (role g) (Finset.mem_filter.mpr ⟨DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.member M P hk S C g,paid⟩)
    exact (C.distinct (congrArg Prod.fst rg)).symm ▸ c
  · intro x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f,x,lo f⟩

include T in
private theorem dss_image (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S).image Subtype.val=
      (bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)).image (dss M P hk S (red M P hk S C)) := by
  let role:=band M P hk S C
  let colors:=red M P hk S C
  have full:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.all_bands M P hk S C
  have color:=start_color M P T hk S C hm hb
  have names (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) : dss M P hk S colors (role f)=f.val.val := by
    have chosen : (if (C.row f).start∈colors then S.x else S.y)=(C.row f).deep := by
      rcases (C.row f).deep_eq with x|y
      · rw [ite_eq_left ((color f).mpr x),x]
      · rw [ite_eq_right (fun h=>S.xy (((color f).mp h).symm.trans y)),y]
    rw [(C.row f).labels]
    simp only [dss,role,band,vertex,add_zero,chosen]
  ext u
  constructor
  · intro hu
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hu
    let t : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S):=⟨f,hf⟩
    exact Finset.mem_image.mpr ⟨role t,DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.member M P hk S C t,names t⟩
  · intro hu
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨f,_,e⟩:=Finset.mem_image.mp (full.symm ▸ hs)
    exact Finset.mem_image.mpr ⟨f.val,f.prop,e ▸ (names f).symm⟩

include T in
/-- Reconstruct all fourteen original face sets on the physical labels from
the active shell, one cyclic deep fan and the cap diagonals. Both DDS ports
and both deep vertices belong to the same physical spine as the DSS readings. -/
theorem physical_table (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ∃ flip : Band→Bool,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q=
      table M P hk S (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S) (red M P hk S C) flip ∧
      DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.arc (red M P hk S C) := by
  obtain ⟨flip,cap⟩:=all_ears M P T hk S C hm hb
  let H:=faces M.diagram.center Q
  let E:=insert S.leftFace (insert S.rightFace (shellTriangles D))
  have corners : ({S.leftFace,S.rightFace}:Finset M.diagram.Face).image Subtype.val=
      {({S.x,S.y,S.z}:Finset _),({S.x,S.y,S.w}:Finset _)} := by simp [S.left_labels,S.right_labels]
  have deep : S.x∈deepSites M.diagram.center := by rw [S.deep];simp
  have inner {f : M.diagram.Face} (x : S.x∈f.val) : f∈H := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D deep x)⟩
  have sub : E⊆H := by
    apply Finset.insert_subset (inner (by rw [S.left_labels];simp))
    apply Finset.insert_subset (inner (by rw [S.right_labels];simp))
    intro f h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸
      (((Finset.mem_filter.mp h).2).trans (fun _ z=>(Finset.mem_filter.mp z).1))⟩
  have family : H=({S.leftFace,S.rightFace}∪DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)∪shellTriangles D := by
    ext f
    change f∈H ↔ f∈({S.leftFace,S.rightFace}∪(H \ E))∪shellTriangles D
    simp only [E,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_sdiff]
    have f1:=sub (show S.leftFace∈E by simp [E])
    have f2:=sub (show S.rightFace∈E by simp [E])
    have all : f∈shellTriangles D → f∈H:=fun h=>sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    by_cases h1 : f=S.leftFace <;> by_cases h2 : f=S.rightFace <;> by_cases h3 : f∈shellTriangles D <;> simp_all
  have original : H.image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
    ext t
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨f.prop,(Finset.mem_filter.mp hf).2⟩
    · intro h
      obtain ⟨face,core⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨t,face⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,core⟩,rfl⟩
  refine ⟨flip,?_,(two_fans M P T hk S C hm hb).1⟩
  rw [←original,family,Finset.image_union,Finset.image_union,corners,cap,dss_image M P T hk S C hm hb] ; rfl

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces
end
