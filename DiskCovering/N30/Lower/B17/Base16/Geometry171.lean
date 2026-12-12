module

public import DiskCovering.N30.Lower.B17.Base16.Geometry170
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (cross sqDist_pos vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Wheel.WheelTriangleGeometry
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ} {rev : Bool}
local notation "r₀" => optimalRadius M.count
local notation "site₀" => placed M rev
local notation "center₀" => witness M rev

private theorem exchange (x y : Point) : sqDist x y=sqDist y x:=by dsimp [sqDist];ring

theorem face_tie (e : (((Classification.MinimumStress.original M).val).Face)) {u v : Fin (((Classification.MinimumStress.original M).val).m)} (hu : u∈e.val) (hv : v∈e.val) :
    sqDist (site₀ u) (center₀ e)=sqDist (site₀ v) (center₀ e):=by
  have eq:=le_antisymm (tip_nearest M (.inl ⟨e,⟨u,hu⟩⟩) v) (tip_nearest M (.inl ⟨e,⟨v,hv⟩⟩) u)
  change sqDist ((scaled M).w e) ((scaled M).c u)=sqDist ((scaled M).w e) ((scaled M).c v) at eq
  simp only [placed,witness,reflect_dist]
  rw [←world_site M u,←world_site M v,←world_tip M e,exchange (world M ((scaled M).c u)),exchange (world M ((scaled M).c v))]
  change sqDist (vsmul r₀ ((scaled M).w e)) (vsmul r₀ ((scaled M).c u))=sqDist (vsmul r₀ ((scaled M).w e)) (vsmul r₀ ((scaled M).c v))
  rw [sqDist_scale,sqDist_scale,eq]

def MirrorEdges {a b d : Fin (((Classification.MinimumStress.original M).val).m)} (Q : Root M rev a b d) : Prop:=∀{u v y : Fin (((Classification.MinimumStress.original M).val).m)} {g : (((Classification.MinimumStress.original M).val).Face)},
  (if rev then (v,u) else (u,v))∈directedEdges (positiveTriangle Q.face) → Mark (Classification.MinimumStress.original M).val rev g v u y →
    sqDist (site₀ y) (SixRing.Bank.other (site₀ u) (site₀ v) (center₀ Q.face))≤r₀^2

theorem mirror_edges {a b d : Fin (((Classification.MinimumStress.original M).val).m)} (Q : Root M rev a b d) : MirrorEdges M Q:=by
  intro u v y g edge back
  have members : u∈Q.face.val ∧ v∈Q.face.val:=by
    cases rev
    · obtain ⟨_,_,hu,hv,_⟩:=directed_edge_owners (((Classification.MinimumStress.original M).val).normalizedCover) Q.face edge;exact ⟨hu,hv⟩
    · obtain ⟨_,_,hv,hu,_⟩:=directed_edge_owners (((Classification.MinimumStress.original M).val).normalizedCover) Q.face edge;exact ⟨hu,hv⟩
  have tags:=mark_names back
  have gu : u∈g.val:=by rw [tags];simp
  have gv : v∈g.val:=by rw [tags];simp
  have pay (j : Fin (((Classification.MinimumStress.original M).val).m)) (h : j∈Q.face.val) : sqDist (site₀ j) (center₀ Q.face)=r₀^2:=(exchange _ _).trans (Q.exactLeg ⟨j,h⟩)
  have div (a b c : Point) : orient b a c=orient a c b:=by dsimp [orient,vsub,cross];ring
  have turn (a b c : Point) : orient a c b= -orient a b c:=by dsimp [orient,vsub,cross];ring
  have pos:=positive M back
  have apart : site₀ v≠site₀ u:=by
    intro eq
    rw [eq] at pos
    have flat (a b : Point) : orient a a b=0:=by dsimp [orient,cross,vsub];ring
    rw [flat] at pos
    exact (lt_irrefl _ pos)
  have sign:=Q.inside u v edge
  exact DiskCovering.N30.Lower.B15.four_point_cap (sqDist_pos apart) (pay u members.1) (pay v members.2)
    (face_tie M (rev:=rev) g gu gv) (face_tie M (rev:=rev) g gu back.third)
    ((exchange _ _).trans_le (cap_leg M rev g gu)) (by rw [div] at pos;exact pos.le)
    (by rw [turn];exact neg_nonpos.mpr sign)

def MirroredWords (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃H : FullReadings M C h,(∀(dir : Bool) (i : Fin 1322),Whole.digits H.rim dir≠Whole.key i) ∧
    ∀dir : Bool,∃K : SixPacket M H.packet false dir,RootLinks M H.rim K ∧ MirrorEdges M K.left ∧ MirrorEdges M K.right

theorem mirrored_words (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    MirroredWords M w:=by
  intro C h two
  obtain ⟨H,words⟩:=Whole.forbidden_words M hn hB S A C h two
  refine ⟨H,words,?_⟩
  intro dir
  obtain ⟨K,tags⟩:=H.roots dir
  exact ⟨K,tags,mirror_edges M K.left,mirror_edges M K.right⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights B15.PositiveCells
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

structure Payment (z : Site→Point) (p : Terms) : Prop where
  legs : ∀ v∈p.legs,valuation z (formRod v)≤8*(optimalRadius M.count)^2
  turns : ∀ f∈p.faces,0≤LongCells.Double.LocalLedger.turn z f
  original : ∀ f∈p.faces,∃ g : (((original M).val).Face),4*LongCells.Double.LocalLedger.turn z f=8*B15.PositiveCells.OriginalRows.originalArea M g

theorem empty (z : Site→Point) : Payment M z ⟨[],[]⟩ := by
  constructor <;> simp

theorem append {x y : Terms} {z : Site→Point} (a : Payment M z x) (b : Payment M z y) :
    Payment M z (concat x y) := by
  refine ⟨fun v h=>?_,fun f h=>?_,fun f h=>?_⟩
  · rcases List.mem_append.mp h with l|r
    · exact a.legs v l
    · exact b.legs v r
  · rcases List.mem_append.mp h with l|r
    · exact a.turns f l
    · exact b.turns f r
  · rcases List.mem_append.mp h with l|r
    · exact a.original f l
    · exact b.original f r

theorem flatten (ps : List Terms) {z : Site→Point} (each : ∀ p∈ps,Payment M z p) :
    Payment M z ⟨ps.flatMap Terms.legs,ps.flatMap Terms.faces⟩ := by
  refine ⟨fun v h=>?_,fun f h=>?_,fun f h=>?_⟩
  · obtain ⟨p,m,inLeg⟩:=List.mem_flatMap.mp h
    exact (each p m).legs _ inLeg
  · obtain ⟨p,m,inFace⟩:=List.mem_flatMap.mp h
    exact (each p m).turns _ inFace
  · obtain ⟨p,m,inFace⟩:=List.mem_flatMap.mp h
    exact (each p m).original _ inFace

theorem sooPayment {z : Site→Point} {sh k : ℕ} {f : (((original M).val).Face)} (bill : SooBill M z sh k f) : Payment M z (soo sh k) := by
  constructor
  · intro v h
    obtain rfl:=List.mem_singleton.mp h
    rw [formRod];dsimp only [valuation];rw [incidence_value]
    have amount:=mul_le_mul_of_nonneg_left bill.mirrored (by norm_num : 0≤(8:ℝ))
    convert amount using 1
    simp only [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,sqDist,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.inward,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,Int.cast_neg]
    ring
  · intro t h
    obtain rfl:=List.mem_singleton.mp h
    exact bill.positive.le
  · intro t h
    obtain rfl:=List.mem_singleton.mp h
    exact ⟨f,bill.area⟩

theorem ssoPayment {z : Site→Point} {w : ℕ} {t : Tri} {f : (((original M).val).Face)} (bill : RimBill M z w t f) : Payment M z (sso w t) := by
  refine ⟨fun _ h=>DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rod_le bill.legs h,?_,?_⟩
  · intro v h
    obtain rfl:=List.mem_singleton.mp h
    exact bill.positive.le
  · intro v h
    obtain rfl:=List.mem_singleton.mp h
    exact ⟨f,bill.area⟩

theorem weakPins (hb : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point) (p : ℕ×Vec) (h : p∈pinRods) :
    valuation (circleChart M hb a rev y) (formRod p.2)≤8*(optimalRadius M.count)^2 := by
  let z:=circleChart M hb a rev y
  have unit (j : Fin 16) : sqNorm (z (pin j.val))=1 := by
    simpa only [z,on_pin] using (original_ring M hb a rev j).1
  have weak (j : Fin 16) : sqDist (z (pin j.val)) (z (own j.val))≤(optimalRadius M.count)^2 ∧
      sqDist (z (pin (j+1).val)) (z (own j.val))≤(optimalRadius M.count)^2 := by
    simpa only [z,on_pin,on_owner] using And.intro (original_ring M hb a rev j).2.1 (original_ring M hb a rev j).2.2.1
  have paid:=boundary_bills z (optimalRadius M.count) unit weak _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
  simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,zero_add,mul_one] at paid
  exact paid

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
