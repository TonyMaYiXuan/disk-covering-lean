module

public import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry233
public import DiskCovering.N30.Lower.B17.Base16.Geometry235
meta import DiskCovering.N30.Lower.B17.Base16.Geometry235
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep move)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual (Model)
open scoped Classical
noncomputable section

theorem perm_inj (n:ℕ) : Function.Injective (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm n) := by
  let p:Fin 6:=⟨n%6,Nat.mod_lt _ (by decide)⟩
  have valid : ∀a:Fin 6,∀i j:Fin 3,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm a.val i=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm a.val j → i=j:=by decide
  have same (i:Fin 3) : DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm p.val i=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm n i:=by simp only [p,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm,Nat.mod_mod]
  exact fun i j eq=>valid p i j ((same i).trans (eq.trans (same j).symm))

def slot (s:I) (n:ℕ) (i:I) : I := s+⟨(n/12)%11, Nat.mod_lt _ (by decide)⟩+(if (n/6)%2=1 then -i else i)

theorem shell_move (s:I) (n:ℕ) (i:I) : move s n (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (slot s n i):=dite_eq_left i.isLt

theorem deep_move (s:I) (n:ℕ) (j:Fin 3) : move s n (deep j)=deep (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.perm n j) := by
  fin_cases j <;> rfl

theorem move_inj (s:I) (n:ℕ) : Function.Injective (move s n) := by
  have tags : ∀j:Z,(∃i:I,j=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i) ∨ ∃d:Fin 3,j=deep d:=by decide
  have si:Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell:=fun _ _ eq=>Fin.ext (by simpa only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell,Fin.val_castAdd] using congrArg Fin.val eq)
  have di:∀d k:Fin 3,deep d=deep k → d=k:=by decide
  have sep : ∀i:I,∀j:Fin 3,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i≠deep j:=by decide
  intro i j eq
  rcases tags i with ⟨a,rfl⟩|⟨d,rfl⟩ <;> rcases tags j with ⟨b,rfl⟩|⟨c,rfl⟩
  · rw [shell_move,shell_move] at eq
    apply congrArg DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell
    have h:=si eq
    unfold slot at h
    split at h
    · exact neg_inj.mp (add_left_cancel h)
    · exact add_left_cancel h
  · rw [shell_move,deep_move] at eq;exact (sep _ _ eq).elim
  · rw [deep_move,shell_move] at eq;exact (sep _ _ eq.symm).elim
  · rw [deep_move,deep_move] at eq;exact congrArg deep (perm_inj n (di _ _ eq))

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deeps" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16)
local notation "rim" => site M P hk
local notation "A" => active M P hk

/-- The full template has an injective placement in the genuine graph,
its signed rim order, all three deep sites, and all fifteen original faces. -/
structure Placement (k:Model) where
  point : Z ↪ Fin M.diagram.m
  start : I
  action : ℕ
  rim_order : ∀j:I,point (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell j)=rim (slot start action j)
  inside : ∀i:Fin 3,point (deep i)∈deeps
  originalFaces : k.faces.image (Finset.image point)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q

private theorem mount (order:Fin 3 ↪ Fin M.diagram.m) (inside:∀j:Fin 3,order j∈deeps) (k:Model) (s:I) (n:ℕ) (Y:Finset (Finset Z))
    (source:k.faces.image (Finset.image (move s n))=Y)
    (actual:Y.image (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.vertex M P hk order))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) :
    ∃k:Model,Nonempty (Placement M P hk k) := by
  let V:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.vertex M P hk order
  let u:Z ↪ Fin M.diagram.m:=⟨fun j=>V (move s n j),(DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.injective M P hk order inside).comp (move_inj s n)⟩
  refine ⟨k,⟨u,s,n,?_,?_,?_⟩⟩
  · intro i;change V (move s n (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i))=_
    rw [shell_move];exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.shell_vertex M P hk order _
  · intro i;change DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.vertex M P hk order (move s n (deep i))∈deeps
    rw [deep_move,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.deep_vertex];exact inside _
  · change k.faces.image (Finset.image (fun j=>V (move s n j)))=_
    rw [←actual,←source]
    ext f
    simp only [Finset.mem_image,Finset.image_image,Function.comp_def,V]

include T C hm hb in
/-- Every actual eleven-shell fifteen-face core has a labelled model, including
the degree-four configurations outside the original 2297-row catalogue. -/
theorem physical : ∃k:Model,Nonempty (Placement M P hk k) := by
  obtain ⟨x,y,z,H⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.physical M P T hm hb hk
  let B:=bands A
  have hits:B.image Prod.fst=A := by
    change (bands A).image Prod.fst=_
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.all_bands M P hk C,Finset.image_image];exact C.starts
  have base:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A:=⟨hits,(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.census M P T hk C hm hb).2.2.2⟩
  rcases H.connected with path|triangle
  · obtain ⟨G⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.frame M P T hk C hm hb H path
    obtain ⟨b,actual⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.assemble M P T hk C G.ident H hm hb _ G.colors _ (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement.middle M P T hk C hm hb G H)
    let Y:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.raw A G.start G.left G.cut G.right b
    let V:=fun j:Fin 3=>(Y.filter (fun f=>deep j∈f)).card
    have inside:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathPlacement.in_deep M P T hk C hm hb G
    have degree (j:Fin 3) : V j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (G.ident j):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.tally M P T hk G.ident inside Y actual j
    have low : V 1=4 → V 0≠4 ∧ V 2≠4 := by
      intro mid
      have bad {i:Fin 3} (edge:VoronoiAdjacent M.diagram.center (G.ident 1) (G.ident i)) (h:V i=4) : False :=
        Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (inside 1)).1 (Finset.mem_sdiff.mp (inside i)).1
          ((degree 1).symm.trans mid) ((degree i).symm.trans h) edge
      exact ⟨bad G.shape.ab.symm,bad G.shape.bc⟩
    obtain ⟨p,q,r,s⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame.active_ends M P T hk C hm hb G
    obtain ⟨k,n,source⟩:=ElevenResidual.Path.«matches» A G.start G.left G.cut G.right b base
      ⟨p,q,r,s,G.widths,(fun j=>by change 4≤V j ∧ V j≤9;rw [degree j];exact H.degrees _ (inside j)),low⟩
    exact mount M P hk G.ident inside k G.start n Y source actual
  · obtain ⟨G⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.frame M P T hk C hm hb H triangle
    obtain ⟨b,actual⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.labels M P T hk C hm hb G H triangle
    let Y:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.raw A G.start G.cut G.stop b
    let V:=fun j:Fin 3=>(Y.filter (fun f=>deep j∈f)).card
    have inside:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb G
    have degree (j:Fin 3) : V j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (G.order j):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.tally M P T hk G.order inside Y actual j
    have low:((Finset.univ:Finset (Fin 3)).filter (fun j=>V j=4)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (inside i)).1 (Finset.mem_sdiff.mp (inside j)).1
        ((degree i).symm.trans (Finset.mem_filter.mp hi).2) ((degree j).symm.trans (Finset.mem_filter.mp hj).2)
        (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement.adjacent M P T hk C hm hb G H triangle ne)
    obtain ⟨p,q,r⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.active_cuts M P T hk C hm hb G
    obtain ⟨k,n,source⟩:=ElevenResidual.Triangle.«matches» A G.start G.cut G.stop b base
      ⟨p,q,r,G.size.1,G.size.2,(fun j=>by change 4≤V j ∧ V j≤9;rw [degree j];exact H.degrees _ (inside j)),low⟩
    exact mount M P hk G.order inside k G.start n Y source actual

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) (L : TripleFan M R (rev:=rev) hb 3) (U : TripleFan M R (rev:=rev) hb 5)
variable (mid : (((Classification.MinimumStress.original M).val).Face))
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb

def faceAt (i : Fin 7) : (((Classification.MinimumStress.original M).val).Face) := (seven M R hb T L U mid).get ⟨i.val,i.isLt⟩
local notation "face" => faceAt M R hb T L U mid

def eulerPoints (plus touch : Bool) (v : Site) : Point :=
  if v.val<70 then LongCells.SixPlain.Strips.Whole.points M R K hb v else if v.val=70 then placed M rev T.y else
  if v.val=71 then placed M rev T.z else if v.val=72 then witness M rev T.left else
  if v.val=73 then witness M rev T.right else if v.val=LongCells.SixPlain.Strips.Eleven.Supplement.Equality.leftTip plus touch then placed M rev (L.sites 1) else
  if v.val=LongCells.SixPlain.Strips.Eleven.Supplement.Equality.rightTip plus touch then placed M rev (U.sites 2) else
  witness M rev (face ⟨(v.val-(if touch then 73 else 74))%7,Nat.mod_lt _ (by decide)⟩)

def touch (plus : Bool) := if plus then decide (L.sites 1 = T.z) else decide (U.sites 2=T.y)
abbrev deepSide (plus : Bool) := if plus then T.z else T.y

theorem euler_legs (plus t : Bool) (mode : t=touch M R hb T L U plus)
    (core : Mark (Classification.MinimumStress.original M).val rev mid T.y (R.shell R.mark) T.z) :
    ∀ i : Fin 7, CapBill M (z:=eulerPoints M R K hb T L U mid plus t) (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.witnessNode t i) (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.tri plus t i) (face i) := by
  have size := R.size
  have shell (a : ℕ) (room : a<R.K) : eulerPoints M R K hb T L U mid plus t (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a)) = placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a)) := by
    have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a<70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
    have same : eulerPoints M R K hb T L U mid plus t (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a))=LongCells.SixPlain.Strips.Whole.points M R K hb (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a)) :=
      ite_eq_left (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a%96<70; rw [Nat.mod_eq_of_lt (by omega)];exact low)
    rw [same,LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb a room]
  have a := shell 2 (by omega)
  have l := shell 3 (by omega)
  have m := shell 4 (by omega)
  have r := shell 5 (by omega)
  have b := shell 6 (by omega)
  have yc : eulerPoints M R K hb T L U mid plus t (node 70)=placed M rev T.y := rfl
  have zc : eulerPoints M R K hb T L U mid plus t (node 71)=placed M rev T.z := rfl
  have ps : eulerPoints M R K hb T L U mid plus t (node (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.leftTip plus t))=placed M rev (L.sites 1) := by
    cases plus <;> cases t
    · rfl
    · rfl
    · rfl
    · have eq : L.sites 1=T.z := of_decide_eq_true mode.symm
      exact congrArg (placed M rev) eq.symm
  have qs : eulerPoints M R K hb T L U mid plus t (node (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.rightTip plus t))=placed M rev (U.sites 2) := by
    cases plus <;> cases t
    · rfl
    · have eq : U.sites 2=T.y := of_decide_eq_true mode.symm
      exact congrArg (placed M rev) eq.symm
    · rfl
    · rfl
  have coords (i : Fin 7) : eulerPoints M R K hb T L U mid plus t (node (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.witnessNode t i))=witness M rev (face i) := by
    fin_cases i <;> cases plus <;> cases t <;> rfl
  have shellID (k : ℕ) : V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)=R.shell (LongCells.SixPlain.Strips.Whole.index R rev k) := LongCells.SixPlain.Strips.Whole.shell_name M R hb k
  have ml := T.leftMark
  have mr := T.rightMark
  rw [← shellID 3,← shellID 4] at ml
  rw [← shellID 4,← shellID 5] at mr
  have leftID := (left_triple M R hb L T).2
  have rightID := (right_triple M R hb U T).2
  have c : V 32 = R.shell R.mark := (shellID 4).trans (congrArg R.shell (LongCells.SixPlain.Strips.Whole.mark_index R rev))
  intro i
  fin_cases i
  · exact cap_bill M ml l m yc (coords 0)
  · exact cap_bill M mr m r zc (coords 1)
  · have mark := L.marks 0
    change Mark (Classification.MinimumStress.original M).val rev (L.faces 0) (L.sites 0) (V 35) (L.sites 1) at mark
    rw [L.start] at mark
    exact cap_bill M mark a l ps (coords 2)
  · have mark := L.marks 1
    change Mark (Classification.MinimumStress.original M).val rev (L.faces 1) (L.sites 1) (V 35) (L.sites 2) at mark
    rw [leftID] at mark
    exact cap_bill M mark ps l yc (coords 3)
  · have mark := U.marks 1
    change Mark (Classification.MinimumStress.original M).val rev (U.faces 1) (U.sites 1) (V 36) (U.sites 2) at mark
    rw [rightID] at mark
    exact cap_bill M mark zc r qs (coords 4)
  · have mark := U.marks 2
    change Mark (Classification.MinimumStress.original M).val rev (U.faces 2) (U.sites 2) (V 36) (U.sites 3) at mark
    rw [U.stop] at mark
    exact cap_bill M mark qs r b (coords 5)
  · exact cap_bill M core yc (m.trans (congrArg (placed M rev) c)) zc (coords 6)

theorem valuation_of_caps {points : Site→Point} (tris : Fin 7→Tri) (nodes : Fin 7→ℕ)
    (caps : ∀ i, CapBill M (z:=points) (nodes i) (tris i) (face i))
    (injective : Function.Injective face) (ids : List (Fin 7)) (good : ids.Nodup) :
    valuation points ((ids.map tris).flatMap triangle) =
      8 * ∑ f ∈ (ids.map face).toFinset,B15.PositiveCells.OriginalRows.originalArea M f := by
  have one (i : Fin 7) : valuation points (triangle (tris i))=8*B15.PositiveCells.OriginalRows.originalArea M (face i) := by
    exact (triangle_value points (tris i).1 (tris i).2.1 (tris i).2.2).trans (caps i).area
  rw [sum_value,Finset.mul_sum,List.sum_toFinset _ (good.map injective),List.map_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i _ => one i))

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (Form code around ends)
open B15.PositiveCells.FourCensus (graphAt)
open scoped Classical BigOperators
abbrev I := Fin 10
abbrev J := Fin 4
abbrev Label := DiskCovering.N30.Lower.B17.Base16.B16.TenForm.Label

def degree (F:Form) (d:J) := ((code F).filter (fun f=>Sum.inr d∈f)).card
def fours (F:Form) := Finset.univ.filter (fun i:J=>degree F i=4)

structure Profile (F:Form) : Prop where
  origin : F.base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind
  labels : Function.Bijective F.rename
  shape : ∀i j,graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask F.kind) (F.rename i) (F.rename j)=graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask F.kind) i j
  standard : F.rename=id
  active : (bands F.active).image Prod.fst=F.active
  quads : ((bands F.active).filter (fun u=>u.2.val=3)).card≤1
  span : (∑i:I,(F.hops i).val)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind
  cold : ∀i∉F.active,F.hops i=0
  ports : ∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots F.kind,(ends F e).card=2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared F.kind e.1 e.2).card
  count : (code F).card=16
  triangle : ∀f∈code F,f.card=3
  degrees : ∀j:J,4≤degree F j ∧ degree F j≤9
  few : (fours F).card≤2
  separate : ∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots F.kind,e.1∈fours F → e.2∉fours F

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

def point (v:J ↪ Fin M.diagram.m) : Label→Fin M.diagram.m:=Sum.elim (site M P hk) v

theorem injective (v:J ↪ Fin M.diagram.m) (names:Finset.univ.image v=deepSites M.diagram.center) : Function.Injective (point M P hk v) := by
  have apart (s:I) (j:J) : site M P hk s≠v j := by
    have d:v j∈deepSites M.diagram.center:=names ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact fun eq=>(Finset.mem_sdiff.mp d).2 (eq ▸ site_mem M P hk s)
  rintro (s|j) (u|k) eq
  · exact congrArg Sum.inl (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq)))
  · exact (apart s k eq).elim
  · exact (apart u j eq.symm).elim
  · exact congrArg Sum.inr (v.injective eq)

include T in
/-- The entire original disk, both deep and shell labels, has the finite
contour profile and the exact multiplicity of every real deep star. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) : ∃(F:Form)(v:J ↪ Fin M.diagram.m),
    Profile F ∧ F.active=DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Physical M F.kind v ∧
    (code F).image (Finset.image (point M P hk v))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q ∧
    ∀j,degree F j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j) := by
  obtain ⟨F,v,C,A,group,G,total,cold,ports,_,_,actual⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenForm.physical M P T hk hm hb
  have represent:(faces M.diagram.center Q).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
    ext f
    constructor
    · rintro h;obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨g.prop,(Finset.mem_filter.mp hg).2⟩
    · rintro h;obtain ⟨real,inQ⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨f,real⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inQ⟩,rfl⟩
  have labelled:(code F).image (Finset.image (point M P hk v))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual.symm.trans represent
  have inj:=injective M P hk v G.labels
  have isDeep (j:J) : v j∈deepSites M.diagram.center:=G.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have deg (j:J) : degree F j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j):=
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T (point M P hk v) inj (code F) labelled (Sum.inr j) (isDeep j)
  have allTri (f:Finset Label) (hf:f∈code F) : f.card=3:=by
    obtain ⟨real,_⟩:=Finset.mem_filter.mp (labelled ▸ Finset.mem_image_of_mem _ hf)
    have sz:=M.diagram.face_card (⟨f.image (point M P hk v),real⟩:M.diagram.Face)
    simpa only [Finset.card_image_of_injective _ inj] using sz
  have count: (code F).card=16:=by
    have h:=congrArg Finset.card actual
    change (Finset.image Subtype.val (faces M.diagram.center Q)).card=((code F).image (Finset.image (point M P hk v))).card at h
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injective _ (Finset.image_injective inj)] at h
    have n:=DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central_size M P T
    rw [DiskCovering.N30.Lower.B17.Base16.B16.MotherFaces.central,Finset.card_image_of_injective _ (Classification.OriginalMarks.no_duplicate_face M P T.marked.shape)] at n
    omega
  have starts:(bands F.active).image Prod.fst=F.active := by
    rw [A,←all_bands M P hk C,Finset.image_image];exact C.starts
  have rim:=(DiskCovering.N30.Lower.B17.Base16.B16.TenFaces.counts M P T hk G C).2.1
  have amount:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at amount
  have cap:=(shell_census M P T hk C hm hb (by omega)).2.2.2
  have two:(fours F).card≤2:=by
    have sub:(fours F).image v⊆(deepSites M.diagram.center).filter (fun d=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D d=4):=by
      intro d h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨isDeep _,(deg j).symm.trans (Finset.mem_filter.mp hj).2⟩
    have n:=(Finset.card_le_card sub).trans (DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.deep_fours M P T hm hb)
    rwa [Finset.card_image_of_injective _ v.injective] at n
  refine ⟨F,v,⟨group.1,group.2.1,group.2.2.1,group.2.2.2,starts,A.symm ▸ cap,total,A.symm ▸ cold,ports,count,allTri,?_,two,?_⟩,A,G,labelled,deg⟩
  · intro j;rw [deg];exact G.degree j
  · intro e he a b
    have g:=(Finset.mem_filter.mp he).2.2
    exact Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (isDeep e.1)).1 (Finset.mem_sdiff.mp (isDeep e.2)).1
      ((deg e.1).symm.trans (Finset.mem_filter.mp a).2) ((deg e.2).symm.trans (Finset.mem_filter.mp b).2)
      ((G.adjacent _ _).mpr g)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry
end
