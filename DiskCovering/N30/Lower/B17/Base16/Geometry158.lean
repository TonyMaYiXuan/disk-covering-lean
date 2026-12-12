module

public import DiskCovering.N30.Lower.B17.Base16.Geometry157
meta import DiskCovering.N30.Lower.B17.Base16.Geometry157
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (Classification.MinimumStress.original M).val.B=16)
variable {R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle} {s : Fin R.K} {i : Fin 5}
variable (V : Five R s (actualStart rev i))
local notation "Z" => points M K hb (R:=R) (s:=s)

private theorem low_faces : baseFaces.all (fun t=>confined (triangle t))=true:=by native_decide

theorem ten_faces (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (two : C.inside=2)
    (ten : (Double.PairedTen.five (Classification.MinimumStress.original M).val P f g∪(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.faces R V).toFinset).card=10) :
    Fits Z (optimalRadius M.count) (cut (baseFaces++faces (4+i.val))):=by
  obtain ⟨B,_⟩:=nucleus M K hb hB S two
  have keep_base : baseFaces.map (fun t=>valuation Z (triangle t))=
      baseFaces.map (fun t=>valuation (z M K hb) (triangle t)):=by
    apply List.map_congr_left
    intro t ht
    exact transport (keep M K hb (R:=R) (s:=s)) (List.all_eq_true.mp low_faces t ht)
  let cost (e : (((Classification.MinimumStress.original M).val).Face)):=8*B15.PositiveCells.OriginalRows.originalArea M e
  let bill (t : Tri):=valuation Z (triangle t)
  obtain ⟨l,u⟩:=wings M K hb V
  have left_bill : bill (fixedOwner (4+i.val),40,41)=cost (leftName (R:=R) (s:=s) (rev:=rev)):=
    (triangle_value Z _ _ _).trans l.area
  have right_bill : bill (40,fixedOwner ((4+i.val)+3),42)=cost (rightName (R:=R) (s:=s) (rev:=rev)):=
    (triangle_value Z _ _ _).trans u.area
  have entry (j : Fin 3) : bill (fixedOwner ((4+i.val)+j.val),fixedOwner ((4+i.val)+j.val+1),40)=cost (front M V j):=
    front_area M K hb V j
  have e0 := entry 0
  have e1 := entry 1
  have e2 := entry 2
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at e0 e1 e2
  have second : ((faces (4+i.val)).map bill).sum=((faceWord M V).map cost).sum:=by
    change bill (fixedOwner ((4+i.val)+0),fixedOwner ((4+i.val)+0+1),40)+(bill (fixedOwner ((4+i.val)+1),fixedOwner ((4+i.val)+1+1),40)+
      (bill (fixedOwner ((4+i.val)+2),fixedOwner ((4+i.val)+2+1),40)+(bill (fixedOwner (4+i.val),40,41)+(bill (40,fixedOwner ((4+i.val)+3),42)+0))))=_
    rw [e0,e1,e2,left_bill,right_bill]
    rfl
  have unique : ((labels M K)++faceWord M V).toFinset.card=10:=by
    rw [List.toFinset_append,label_set M K,face_nodes M V];exact ten
  apply (residual_on M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M K (R:=R) (s:=s))
    hn (baseFaces++faces (4+i.val)) (labels M K++faceWord M V) unique unique ?_).1
  change ((baseFaces++faces (4+i.val)).map bill).sum=_
  simp only [List.map_append,List.sum_append]
  have head : (baseFaces.map bill).sum=((labels M K).map cost).sum:=by
    change (baseFaces.map (fun t=>valuation Z (triangle t))).sum=_
    rw [keep_base];exact base_value M K hb B
  exact congrArg₂ (·+·) head second

include V in
theorem extra_rods (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) {v : Vec} (has : v∈more (4+i.val)) : valuation Z (formRod v)≤8*(optimalRadius M.count)^2:=by
  rcases List.mem_append.mp has with fronts|wings'
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp fronts
    exact front_rod M K hb V S A hB hn two ⟨j,List.mem_range.mp hj⟩
  have capRows {x t e} (h : CapBill M (z:=Z) x t e) (mem : v∈faceRods x t) : valuation Z (formRod v)≤8*(optimalRadius M.count)^2:=by
    obtain ⟨b,hit,rfl⟩:=List.mem_map.mp mem
    rw [distVec,distance];exact mul_le_mul_of_nonneg_left (h.rods b hit) (by norm_num)
  rcases List.mem_append.mp wings' with l|u
  · exact capRows (wings M K hb V).1 l
  · exact capRows (wings M K hb V).2 u

include K hb in
theorem disallow (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (ten : (Double.PairedTen.five (Classification.MinimumStress.original M).val P f g∪(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.faces R V).toFinset).card=10) : False:=by
  have general:=any_tail M K hb hB hn S A two fill Z (keep M K hb)
  apply rejected i Z (r:=optimalRadius M.count) (by linarith only [M.above_fifth]) (radius_bound M).le ?_
    (chart_floor M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (tail M K (R:=R) (s:=s)))
  intro a ha
  rcases List.mem_append.mp ha with earlier|lastRow
  · rcases List.mem_append.mp earlier with part|common
    · rcases List.mem_append.mp part with rods|pins
      · obtain ⟨v,hit,rfl⟩:=List.mem_map.mp rods
        rcases List.mem_append.mp hit with original|farRod
        · exact general _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,original,rfl⟩)))
        · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
          simpa using extra_rods M K hb V hn hB S A two farRod
      · exact general _ (List.mem_append_left _ (List.mem_append_right _ pins))
    · exact general _ (List.mem_append_right _ common)
  · have e : a=cut (baseFaces++faces (4+i.val)):=List.mem_singleton.mp lastRow
    exact e.symm ▸ ten_faces M K hb V hn hB S two ten

def NearFans (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (_F : Double.PairedTen.Six M C h B f g) (R : Ring (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) B.middle),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧ ∀s : Fin R.K,s≠R.mark → R.count s=3 →
      R.base s=path (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) 3 ∨
      R.base s=path (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) 13

theorem near (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    NearFans M w:=by
  intro C h two
  obtain ⟨B,f,g,F,R,fill,stars⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.far M hn hB S A C h two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  refine ⟨B,f,g,F,R,fill,?_⟩
  intro s diff three
  obtain ⟨k,lo,hi,at_k,endpoints⟩:=stars s diff three
  by_cases l : k=3
  · exact Or.inl (l ▸ at_k)
  by_cases r' : k=13
  · exact Or.inr (r' ▸ at_k)
  obtain ⟨V,_,ten,_⟩:=(endpoints.resolve_left l).resolve_left r'
  obtain ⟨rev,i,eq⟩:=position (n:=k) (by omega) (by omega)
  subst k
  obtain ⟨K⟩:=six_packet M hb F two false rev fill
  exact (disallow M K hb V hn hB S A two fill ten).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Each of the three directed sides of the actual four-rod kernel may
conjugate its unit witness to the third site of the opposite original face. -/
def UnitRootRods (f : (((original M).val).Face)) : Prop :=
  ∀ (a b : Fin (((original M).val).m)), (a,b)∈directedEdges (positiveTriangle f) →
    ∀ (g : (((original M).val).Face)) (v : Fin (((original M).val).m)), (b,a)∈directedEdges (positiveTriangle g) →
    v∈g.val → v≠a → v≠b → ∀ rev : Bool,
      DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (placed M rev v) (placed M rev a) (placed M rev b) (witness M rev f)

theorem unit_neighbor {f g : (((original M).val).Face)} (unit : UnitRootRods M f) (other : f≠g)
    {a b v : Fin (((original M).val).m)} (ab : a≠b) (va : v≠a) (vb : v≠b)
    (fa : a∈f.val) (fb : b∈f.val) (ga : a∈g.val) (gb : b∈g.val) (gv : v∈g.val) (rev : Bool) :
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (placed M rev v) (placed M rev a) (placed M rev b) (witness M rev f) := by
  have either (e : (((original M).val).Face)) (ha : a∈e.val) (hb : b∈e.val) :=
    (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph (((original M).val).center)) (positiveTriangle e)
      (positiveTriangle_valid (((original M).val).normalizedCover) e) a b).mpr ⟨ab,by simpa only [positiveTriangle_vertices] using ha,by simpa only [positiveTriangle_vertices] using hb⟩
  rcases either f fa fb with forward|reverse
  · rcases either g ga gb with clash|back
    · exact (other (directed_edge_unique (((original M).val).normalizedCover) f g _ forward clash)).elim
    · exact unit a b forward g v back gv va vb rev
  · rcases either g ga gb with back|clash
    · simpa only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror,add_comm] using unit b a reverse g v back gv vb va rev
    · exact (other (directed_edge_unique (((original M).val).normalizedCover) f g _ reverse clash)).elim

theorem unit_root {w : Leg (original M).val→ℝ} {C : MinimumCell M w} {j : Fin (2*C.pairs+1)} {e f : (((original M).val).Face)}
    (F : LongCells.Double.FourEar.Realization M C j e f) : UnitRootRods M f := by
  have K:=F.kernelSide
  intro a b edge g v back mem xa xb rev
  obtain ⟨_,_,fa,fb,ab,_,_,_⟩:=directed_edge_owners (((original M).val).normalizedCover) f edge
  obtain ⟨_,_,gb,ga,_,_,_,_⟩:=directed_edge_owners (((original M).val).normalizedCover) g back
  have units (x : Classification.LocalBalance.Vertex f) : sqDist ((scaled M).w f) ((scaled M).c x.val)=1 := K.witness ▸ K.radii x
  have side : 0≤orient ((scaled M).c a) ((scaled M).c b) ((scaled M).w f) := K.witness ▸ K.support edge
  have h:=reflected_unit M f units g ab xa xb fa fb ga gb mem side back
  dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror,placed,witness]
  rw [←reflect_mirror,reflect_dist]
  exact h

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
end
